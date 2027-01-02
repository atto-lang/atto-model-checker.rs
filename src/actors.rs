//! Every schedule of a small actor model.
//!
//! The rules match `formal/verification/lean/actors/AttoActors/Machine.lean` in
//! atto-spec, with one addition: mailboxes have a size here, so
//! a send is admitted or refused by what is really queued and reserved.
//! Tasks, cleanup, start hooks and the limit of restarts are not in that proof.
//! They follow the runtime of the compiled programs.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

mod read;
mod run;
use read::parse;
use run::{eval, Label, Mail, Reads, State};

const DEFAULT_STATES: usize = 200_000;
const MAX_STATES: usize = 2_000_000;

#[derive(Clone, Copy, Debug)]
enum Place {
    Local(usize),
    /// The actor and its list.
    State(usize, usize),
}

#[derive(Clone, Debug)]
enum Expr {
    Number(i64),
    State(usize, usize),
    Local(usize),
    Size(Place),
    At(Place, Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
}

/// A piece of a printed text.
#[derive(Clone, Debug)]
enum Part {
    Text(String),
    Number(Expr),
    Bool(Expr),
    /// One of the numbered texts of the model.
    Word(Expr),
}

/// The only actor of its kind, or the one with this number. Without a kind any
/// actor will do.
#[derive(Clone, Debug)]
struct Target {
    def: Option<usize>,
    number: Option<Expr>,
}

#[derive(Clone, Debug)]
enum Change {
    New(Vec<Expr>),
    Copy(Place),
    Push(Expr),
    Put(Expr, Expr),
    Pop(usize),
}

#[derive(Clone, Debug)]
enum Waits {
    Nothing,
    /// Until the actor has started.
    Ready(Target),
    /// Until the actor has ended.
    Done(Target),
    /// Until no other actor has anything left to do.
    Drain,
    /// The same, and every actor that was stopped has ended.
    /// Until the task in this local has ended.
    Join(usize),
    /// Until the tasks of this scope have ended.
    Tasks(u32),
}

/// What a cancellation does to an await.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Interrupt {
    /// Ends the receive or task there.
    Drop,
    /// Goes on with the cleanup at this place.
    Goto(usize),
    /// Nothing: this is a cleanup already.
    Keep,
}

#[derive(Clone, Debug)]
struct Await {
    waits: Waits,
    interrupt: Interrupt,
}

/// Where a failure goes, and the locals that get its values.
type Other = Option<(usize, Vec<usize>)>;

#[derive(Clone, Debug)]
enum Op {
    Let(usize, Expr),
    Set(usize, Expr),
    List(Place, Change),
    /// The local gets why it was refused: 1 full, 2 stopping, 3 ended, or else 0.
    Send(Target, Vec<Expr>, Option<usize>),
    Print(Vec<Part>),
    /// Puts a text together and keeps its number.
    Join(usize, Vec<Part>),
    Spawn(usize, usize, Vec<Expr>),
    /// Starts the code there as a task of a scope.
    Fork(usize, usize, u32),
    /// Takes no more mail. What was accepted is still handled.
    Stop(Target),
    /// Stops the newest actor that has not ended. The local gets its number, or -1.
    SealNewest(usize),
    Await(Await),
    /// The result of a task that has ended.
    Take(usize, Vec<usize>, Other),
    CancelTasks(u32),
    CancelTask(usize),
    /// The task goes to another scope of its receive.
    Hand(usize, u32),
    /// A failure in this scope that nobody has taken.
    Hear(u32, Other),
    Handler(Option<(usize, usize)>),
    Give(Vec<Expr>),
    Throw(Vec<Expr>),
    /// The end of a cleanup after a cancellation.
    Quit,
    Fail,
    MayFail,
    UnlessJump(Expr, usize),
    Jump(usize),
}

struct ActorDef {
    name: String,
    limit: usize,
    mailbox: usize,
    /// None exist until something starts one.
    started: bool,
    /// The main function of a program: its sends take effect at once.
    at_once: bool,
    vars: Vec<(String, i64)>,
    lists: Vec<(String, Vec<i64>)>,
    /// The locals that get the values of a message.
    values: Vec<usize>,
    locals: Vec<String>,
    local_lists: Vec<String>,
    code: Vec<Op>,
    receive: usize,
    /// Where the code that runs first begins. Its first local is told whether
    /// this is a restart, the others get what the actor was started with.
    starting: Option<(usize, Vec<usize>)>,
    /// Where the code that runs before the actor ends begins.
    stopping: Option<usize>,
}

struct Invariant {
    text: String,
    expr: Expr,
    /// It is about every started actor of this kind.
    each: Option<usize>,
}

struct Model {
    actors: Vec<ActorDef>,
    /// The number of the actor of each kind that exists from the start.
    first: Vec<Option<usize>>,
    mail: Vec<(usize, Mail)>,
    texts: BTreeMap<i64, String>,
    /// The numbers of all texts, also of those that a run has put together.
    known: std::cell::RefCell<HashMap<String, i64>>,
    joined: std::cell::RefCell<Vec<String>>,
    /// Report every text that a finished run can have printed.
    outputs: bool,
    invariants: Vec<Invariant>,
    at_commit: bool,
    /// False keeps a serial receive's work private until the receive ends.
    commit_at_await: bool,
    cancel: bool,
    /// Take a step that no other actor can notice without trying the others.
    fewer: bool,
    /// After more failures than this an actor may end for good.
    restarts: Option<u32>,
    /// The time for the cleanup before a restart can run out.
    limited: bool,
    states: usize,
}

impl Model {
    fn broken(&self, state: &State) -> Result<Option<String>, String> {
        for invariant in &self.invariants {
            let each = state.actors.iter().enumerate();
            // Its state means nothing before its start hook has set it.
            let each = each.filter(|(_, a)| Some(a.def) == invariant.each && a.ready);
            let mut each: Vec<Option<usize>> = each.map(|(at, _)| Some(at)).collect();
            if invariant.each.is_none() {
                each.push(None);
            }
            for one in each {
                let actor = |def: usize| {
                    let at = self.first[def].or(one).expect("an actor to look at");
                    &state.actors[at].committed
                };
                let reads = Reads {
                    state: &|def, var| actor(def).vars[var],
                    locals: &[],
                    lists: &|place| match place {
                        Place::State(def, at) => &actor(def).lists[at],
                        Place::Local(_) => unreachable!("an invariant has no locals"),
                    },
                };
                match eval(&invariant.expr, &reads) {
                    Ok(0) => return Ok(Some(invariant.text.clone())),
                    Ok(_) => {}
                    Err(_) => {
                        return Err(format!("invariant {}: arithmetic failure", invariant.text));
                    }
                }
            }
        }
        for id in 0..state.actors.len() {
            let mailbox = self.actors[state.actors[id].def].mailbox;
            if self.occupied(state, id) > mailbox {
                let name = self.name(state, id);
                return Ok(Some(format!("mailbox of {name} holds at most {mailbox}")));
            }
        }
        Ok(None)
    }
}

/// A state, and the state and step that first led to it.
type Visited = (Rc<State>, Option<(usize, Label)>);

/// The report, and whether something broke. An unfinished search is an error.
///
/// With `check_swaps`, every pair of steps the independence rule calls
/// swappable is run in both orders and must meet in the same state.
pub fn check(input: &str, check_swaps: bool) -> Result<(String, bool), String> {
    explore(&parse(input)?, check_swaps, None)
}

/// Whether a finished run of the model can print exactly this.
pub fn check_printed(input: &str, printed: &str) -> Result<(String, bool), String> {
    explore(&parse(input)?, false, Some(printed))
}

fn explore(
    model: &Model,
    check_swaps: bool,
    printed: Option<&str>,
) -> Result<(String, bool), String> {
    let first = Rc::new(model.initial());
    let mut seen: HashMap<Rc<State>, usize> = HashMap::from([(first.clone(), 0)]);
    let mut order: Vec<Visited> = vec![(first, None)];
    let (mut at, mut swaps, mut dependent) = (0, 0u64, 0u64);
    let mut outputs = BTreeSet::new();
    while at < order.len() {
        let state = order[at].0.clone();
        if let Some(broken) = model.broken(&state)? {
            let mut steps = Vec::new();
            let mut i = at;
            while let Some((parent, label)) = order[i].1 {
                steps.push(model.describe(&order[parent].0, label));
                i = parent;
            }
            steps.reverse();
            let mut text = format!(
                "BROKEN: {broken}\nshortest schedule, {} steps:\n",
                steps.len()
            );
            for (n, step) in steps.iter().enumerate() {
                text += &format!("{:>3}. {step}\n", n + 1);
            }
            return Ok((text, true));
        }
        // One step is enough if no other actor can notice it, unless it goes back
        // to a known state: a circle of such steps would hide all the others.
        let private = (model.fewer && !check_swaps).then(|| model.private(&state));
        let private = private.flatten().filter(|label| {
            let next = model.step(&state, *label);
            next.is_some_and(|(next, _)| !seen.contains_key(&next))
        });
        let labels = private.map_or_else(|| model.labels(&state), |label| vec![label]);
        if labels.is_empty() {
            let stuck = model.stuck(&state);
            outputs.insert((state.printed.clone(), stuck));
        }
        let mut results = Vec::with_capacity(labels.len());
        for &label in &labels {
            let (next, touched) = model.step(&state, label).ok_or_else(|| {
                let step = model.describe(&state, label);
                format!("inconclusive: {step}. What follows is not modelled")
            })?;
            if !seen.contains_key(&next) {
                if order.len() >= model.states {
                    return Err(format!(
                        "inconclusive: stopped at {} states, nothing broken so far",
                        order.len()
                    ));
                }
                let next = Rc::new(next.clone());
                seen.insert(next.clone(), order.len());
                order.push((next, Some((at, label))));
            }
            results.push((label, next, touched));
        }
        if check_swaps {
            for (i, (a, after_a, ta)) in results.iter().enumerate() {
                for (b, after_b, tb) in &results[i + 1..] {
                    if ta.iter().any(|t| tb.contains(t)) {
                        dependent += 1;
                        continue;
                    }
                    let ab = model.step(after_a, *b).map(|r| r.0);
                    if ab.is_none() || ab != model.step(after_b, *a).map(|r| r.0) {
                        return Err(format!(
                            "internal error: {a:?} and {b:?} were called independent but are not"
                        ));
                    }
                    swaps += 1;
                }
            }
        }
        at += 1;
    }
    if let Some(printed) = printed {
        let possible = outputs.contains(&(printed.to_string(), false));
        let text = match possible {
            true => format!("POSSIBLE: one of {} outputs\n", outputs.len()),
            false => format!("NOT POSSIBLE: no schedule of this model prints {printed:?}\n"),
        };
        return Ok((text, !possible));
    }
    let mut text = format!(
        "HOLDS in every schedule of this model: {} states\n",
        order.len()
    );
    if model.outputs {
        text += &format!("{} different outputs:\n", outputs.len());
        for (output, stuck) in &outputs {
            let stuck = if *stuck {
                " and then waits forever"
            } else {
                ""
            };
            text += &format!("  {output:?}{stuck}\n");
        }
    }
    if check_swaps {
        text += &format!(
            "{swaps} independent pairs swapped with the same result, {dependent} pairs left ordered\n"
        );
    }
    Ok((text, false))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(input: &str) -> (bool, String) {
        let (text, broken) = check(input, true).unwrap();
        (broken, text)
    }

    #[test]
    fn examples() {
        for (input, broken) in [
            (include_str!("../examples/actors/stale-till.actors"), true),
            (include_str!("../examples/actors/serial-till.actors"), false),
            (include_str!("../examples/actors/fresh-till.actors"), false),
            (
                include_str!("../examples/actors/split-transfer.actors"),
                true,
            ),
            (
                include_str!("../examples/actors/split-transfer-at-end.actors"),
                false,
            ),
            (
                include_str!("../examples/actors/whole-transfer.actors"),
                false,
            ),
            (
                include_str!("../examples/actors/failed-turn-send.actors"),
                false,
            ),
            (
                include_str!("../examples/actors/failed-turn-send-early.actors"),
                true,
            ),
            (
                include_str!("../examples/actors/full-mailbox.actors"),
                false,
            ),
        ] {
            assert_eq!(verdict(input).0, broken, "{input}");
        }
    }

    /// Random small models: every pair called independent must really commute,
    /// and no mailbox may overfill. Both are checked in every reachable state.
    /// The search that leaves out steps must find the same outputs.
    fn random_models(part: u64) {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ (part << 32);
        let mut pick = |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let (mut swaps, mut compared) = (0, 0);
        for _ in 0..100 {
            let mut input = String::from("actors 1\nstates 20000\nrestarts 1\ncleanup limit\n");
            input += if pick(4) == 0 {
                "publish immediate\n"
            } else {
                "publish at-commit\n"
            };
            let cancel = pick(3) == 0;
            if cancel {
                input += "cancel any\n";
            }
            let rich = pick(2) == 0;
            for a in 0..3 {
                let kind = if pick(2) == 0 { "serial" } else { "concurrent" };
                input += &format!("actor A{a} {kind} mailbox {}\nvar x 0\n", 1 + pick(2));
                if rich && pick(3) == 0 {
                    input += "starting again\nset x x + 1\nend\n";
                }
                input += "receive m\n";
                let task = rich && pick(2) == 0;
                if task {
                    let (await_, last) = match pick(3) {
                        0 => ("await else undo", "label undo\nset x x + 1\nquit"),
                        1 => ("await", "throw"),
                        _ => ("", "set x x + m"),
                    };
                    input += &format!("task t\n{await_}\n{last}\nend\n");
                }
                for _ in 0..1 + pick(4) {
                    input += &match pick(if rich { 8 } else { 6 }) {
                        0 => "await\n".to_string(),
                        1 => "set x x + m\n".into(),
                        2 => "may-fail\n".into(),
                        6 => "if x == 2\nthrow\nend\n".into(),
                        7 => "print x\n".into(),
                        // Only to a later actor, so every model is finite.
                        _ if a < 2 => format!("send A{} x + m\n", a + 1 + pick(2 - a)),
                        _ => "set x m\n".into(),
                    };
                }
                if task && pick(2) == 0 {
                    input += "await task t\ntake t\n";
                }
                input += "end\n";
            }
            input += "mail A0 1\nmail A1 2\ninvariant A0.x == A0.x\noutputs\n";
            let all = match check(&input, true) {
                Ok((text, broken)) => {
                    assert!(!broken, "{input}\n{text}");
                    let line = text.lines().last().unwrap();
                    swaps += line.split(' ').next().unwrap().parse::<u64>().unwrap();
                    text
                }
                Err(error) => {
                    assert!(error.starts_with("inconclusive"), "{input}\n{error}");
                    continue;
                }
            };
            if !cancel {
                let fewer = check(&format!("{input}fewer states\n"), false).unwrap().0;
                let outputs = |text: &str| {
                    let lines = text.lines().filter(|l| l.starts_with("  "));
                    lines.map(str::to_string).collect::<Vec<_>>()
                };
                assert_eq!(outputs(&fewer), outputs(&all), "{input}");
                compared += 1;
            }
        }
        assert!(swaps > 10_000, "only {swaps} swaps tested");
        assert!(compared > 20, "only {compared} models compared");
    }
    #[test]
    fn random_models_1() {
        random_models(1);
    }
    #[test]
    fn random_models_2() {
        random_models(2);
    }
    #[test]
    fn random_models_3() {
        random_models(3);
    }
    #[test]
    fn random_models_4() {
        random_models(4);
    }

    #[test]
    fn rejects_bad_models() {
        let ok = "actors 1\nactor A serial\nvar x 0\nreceive m\nset x m\nend\ninvariant A.x == 0";
        assert!(!verdict(ok).0);
        for (from, to, message) in [
            ("actors 1", "actors 2", "first line"),
            ("set x m", "set y m", "not a state variable"),
            ("set x m", "set x m +", "ends early"),
            ("set x m", "send B m", "unknown actor B"),
            ("set x m", "if m\nset x m", "unknown instruction invariant"),
            ("invariant A.x == 0", "", "nothing to check"),
            ("actor A serial", "actor A serial mailbox 0", "bad mailbox"),
            (
                "actor A serial",
                "commit at-end\nactor A concurrent",
                "needs every actor to be serial",
            ),
        ] {
            let error = check(&ok.replace(from, to), false).unwrap_err();
            assert!(error.contains(message), "{to}: {error}");
        }
    }

    #[test]
    fn arithmetic_failure_fails_the_turn() {
        let input = "actors 1\nactor A serial\nvar x 1\nreceive m\nset x 5\nset x 9223372036854775807 + m\nend\nmail A 1\ninvariant A.x == 1";
        assert!(!verdict(input).0);
    }

    const COUNTER: &str = "actors 1
outputs
actor Main serial
receive start
let i 0
label again
if i < 2
send Counter i, 10
await
let i i + 1
goto again
end
end
actor Counter concurrent
var sum 0
receive n by
let seen sum
if n == 0
await
end
set sum seen + n + by
print text n - n + 7, sum, \" \", bool sum > 15, \"\\n\"
end
mail Main 0
text 7 \"sum \\h\"
";

    #[test]
    fn lists_every_output() {
        let (broken, text) = verdict(COUNTER);
        assert!(!broken);
        let outputs: Vec<&str> = text.lines().filter(|l| l.starts_with("  ")).collect();
        assert_eq!(
            outputs,
            // Message 0 reads the sum before it waits, so it always writes 10.
            [
                r#"  "sum #10 false\nsum #21 true\n""#,
                r#"  "sum #11 false\nsum #10 false\n""#,
            ]
        );
        assert!(text.contains("2 different outputs"), "{text}");
    }

    const STOPPING: &str = "actors 1
outputs
restarts 3
actor Main serial
receive start
send Worker 1
await
send Worker 2
await
stop Worker
send Worker 3
await
done Worker
print \"done\\n\"
end
actor Worker serial
receive n
print n, \" \"
await
end
stopping
await
print \"bye \"
end
mail Main 0
";

    #[test]
    fn knows_what_a_program_can_have_printed() {
        for (printed, possible) in [
            ("sum #11 false\nsum #10 false\n", true),
            ("sum #11 false\nsum #21 true\n", false),
            ("sum #11 false\n", false),
        ] {
            assert_eq!(!check_printed(COUNTER, printed).unwrap().1, possible);
        }
        // A run that never ends has not printed its output yet.
        let endless = STOPPING.replace("stop Worker\n", "");
        assert!(check_printed(&endless, "1 2 3 ").unwrap().1);
    }

    #[test]
    fn a_stopped_actor_handles_what_it_accepted() {
        let (_, text) = verdict(STOPPING);
        assert!(
            text.contains("1 different outputs:\n  \"1 2 bye done\\n\"\n"),
            "{text}"
        );
        // Without `stop`, `done` waits for something that never happens.
        let (_, text) = verdict(&STOPPING.replace("stop Worker\n", ""));
        assert!(
            text.contains("  \"1 2 3 \" and then waits forever\n"),
            "{text}"
        );
        // `drain` needs no `stop`.
        let (_, text) = verdict(
            &STOPPING
                .replace("stop Worker\n", "")
                .replace("done Worker", "drain"),
        );
        assert!(
            text.contains("1 different outputs:\n  \"1 2 3 done\\n\"\n"),
            "{text}"
        );
    }

    fn outputs(input: &str) -> Vec<String> {
        let (_, text) = verdict(input);
        let lines = text.lines().filter_map(|l| l.strip_prefix("  "));
        lines.map(str::to_string).collect()
    }

    #[test]
    fn an_actor_that_fails_too_often_may_end() {
        let failing = STOPPING.replace("print n, \" \"", "fail");
        assert_eq!(outputs(&failing), [r#""bye done\n""#]);
        // The failures were close together, or so far apart that it goes on.
        let failing = failing.replace("restarts 3", "restarts 1");
        assert_eq!(outputs(&failing), [r#""bye done\n""#, r#""done\n""#]);
        // A stop hook that fails ends the actor too.
        let failing = STOPPING.replace("print \"bye \"", "fail");
        assert_eq!(outputs(&failing), [r#""1 2 done\n""#]);
    }

    #[test]
    fn a_program_that_fails_is_not_a_pass() {
        let failing = STOPPING.replace("actor Main serial", "actor Main serial program");
        assert_eq!(outputs(&failing), outputs(STOPPING));
        let failing = failing.replace("done Worker", "fail");
        let error = check(&failing, false).unwrap_err();
        assert!(error.starts_with("inconclusive: Main fails"), "{error}");
    }

    const STARTED: &str = "actors 1
outputs
restarts 3
actor Main serial program
receive start
new all
let i 1
label again
if i < 3
spawn one Worker i * 10
await ready Worker@one
push all one
let i i + 1
goto again
end
send Worker@all[1] 1
send Worker@all[0] 2
send Worker@all[1] 3
label left
await drain
stop-newest last
if last >= 0
await done @last
goto left
end
end
actor Worker serial started
var base 0
list seen
starting again from
print \"up\", from, \" \"
set base from
end
receive n
if n == 3
may-fail
end
push seen base + n
print seen.size, \":\", seen[seen.size - 1], \" \"
end
stopping
print \"down\", base, \" \"
end
mail Main 0
invariant Worker.base == 0 || Worker.base == 10 || Worker.base == 20
";

    #[test]
    fn actors_can_be_started_on_the_way() {
        let all = outputs(STARTED);
        // The actor of message 3 starts again if it fails, and keeps its list.
        for (printed, possible) in [
            ("up10 up20 1:21 1:12 2:23 down20 down10 ", true),
            ("up10 up20 1:12 1:21 2:23 down20 down10 ", true),
            ("up10 up20 1:21 up20 1:12 down20 down10 ", true),
            ("up10 up20 1:21 1:12 2:23 down10 down20 ", false),
            ("up10 up20 1:21 1:12 1:23 down20 down10 ", false),
        ] {
            assert_eq!(all.contains(&format!("{printed:?}")), possible, "{printed}");
        }
        let (broken, text) = verdict(&STARTED.replace(" || Worker.base == 20", ""));
        assert!(broken && text.contains("Worker#2"), "{text}");
        let beyond = STARTED.replace("all[1] 3", "all[2] 3");
        assert!(check(&beyond, false).unwrap_err().contains("Main fails"));
    }

    /// One actor, whose receive is `code`, gets the messages 1 and 2.
    fn alone(kind: &str, code: &str) -> Vec<String> {
        let input = format!(
            "actors 1\noutputs\nrestarts 3\nactor A {kind}\nvar x 0\nreceive m\n{code}\nend\nmail A 1\nmail A 2"
        );
        let all = outputs(&input);
        // Leaving out steps that nobody notices must not leave out an output.
        let fewer = check(&format!("{input}\nfewer states"), false).unwrap().0;
        let fewer: Vec<&str> = fewer.lines().filter_map(|l| l.strip_prefix("  ")).collect();
        assert_eq!(fewer, all, "{input}");
        all
    }

    #[test]
    fn tasks_are_frames_of_their_actor() {
        // Two tasks of one receive are in either order, and never in between.
        let two = "task a
print \"a\"
print \"A\"
give m * 10
end
task b
print \"b\"
give 5
end
await task a
take a x1
await task b
take b x2
print x1 + x2, \" \"";
        assert_eq!(
            alone("serial", two),
            [
                r#""aAb15 aAb25 ""#,
                r#""aAb15 baA25 ""#,
                r#""baA15 aAb25 ""#,
                r#""baA15 baA25 ""#
            ]
        );
        // A concurrent actor takes the next message while it waits.
        assert!(alone("concurrent", two).len() > 4);
    }

    #[test]
    fn a_receive_cancels_the_tasks_it_leaves() {
        let code = "task a
await else undo
print \"late\"
give
label undo
print \"undo\"
quit
end
set x x + 1
print m, \" \"";
        // The task had not started, it waited, or it was over already.
        let all = alone("serial", code);
        assert_eq!(all, [r#""1 2 ""#]);
        let all = alone("serial", &code.replace("set x", "await\nset x"));
        for (printed, possible) in [
            ("1 2 ", true),
            ("1 undo2 undo", true),
            ("late1 2 ", true),
            ("1 2 undo", true),
            ("lateundo1 2 ", false),
        ] {
            assert_eq!(
                all.contains(&format!("{printed:?}")),
                possible,
                "{printed} {all:?}"
            );
        }
    }

    #[test]
    fn a_failure_of_a_task_reaches_who_awaits_it() {
        let code = "set x m
task a
set x 7
throw 4
end
await task a
take a else bad code
print \"no\"
label bad
print code, x, \" \"";
        assert_eq!(alone("serial", code), [r#""47 47 ""#]);
        // Nobody caught it, so the receive fails. What the task had done stays.
        let code = code
            .replace(
                "take a else bad code\nprint \"no\"\nlabel bad\nprint code, x, \" \"",
                "take a",
            )
            .replace("set x m", "print x");
        assert_eq!(alone("serial", &code), [r#""07""#]);
        // A panic cannot be caught.
        let code = "task a\nfail\nend\nawait task a\ntake a else bad code\nlabel bad\nprint \"no\"";
        assert_eq!(alone("serial", code), [r#""""#]);
        // A failure that nobody waited for fails the receive when it returns.
        let code = "task a\nthrow 1\nend\nawait\nset x x + 1\nprint x";
        assert_eq!(alone("serial", code), [r#""11""#, r#""12""#]);
    }

    #[test]
    fn a_scope_ends_its_own_tasks_only() {
        let code = "task out 1
await
print \"out\"
end
task in 2
await else undo
label undo
throw 9
end
await
cancel-tasks 2
await tasks 2
hear 2 else bad code
print \"quiet \"
goto on
label bad
print code, \" \"
label on
await task out
take out";
        let all = alone("serial", code);
        for (printed, possible) in [
            ("quiet outquiet out", true),
            ("9 out9 out", true),
            ("outquiet 9 out", true),
            ("quiet quiet ", false),
        ] {
            assert_eq!(
                all.contains(&format!("{printed:?}")),
                possible,
                "{printed} {all:?}"
            );
        }
    }

    #[test]
    fn a_failure_lets_the_others_clean_up() {
        let code = "if m == 2
throw
end
await else undo
print \"on \"
give
label undo
set x x + 5
await kept
print \"undo\", x";
        assert_eq!(alone("concurrent", code), [r#""on ""#, r#""undo5""#]);
        // A panic leaves no time for that.
        let panics = code.replace("throw", "fail");
        assert_eq!(alone("concurrent", &panics), [r#""""#, r#""on ""#]);
        // Not even for the rest, if it is in a cleanup.
        let panics = code.replace("await kept", "fail");
        assert_eq!(alone("concurrent", &panics), [r#""""#, r#""on ""#]);
    }

    #[test]
    fn a_cleanup_before_a_restart_has_a_time_limit() {
        let code = "if m == 2
throw
end
await else undo
give
label undo
print \"a\"
await kept
print \"b\"";
        assert_eq!(alone("concurrent", code), [r#""""#, r#""ab""#]);
        let input = format!(
            "actors 1\noutputs\ncleanup limit\nactor A concurrent\nreceive m\n{code}\nend\nmail A 1\nmail A 2"
        );
        assert_eq!(outputs(&input), [r#""""#, r#""a""#, r#""ab""#]);
    }

    #[test]
    fn an_actor_that_ends_stops_what_it_started() {
        let input = "actors 1
outputs
restarts 0
actor Main serial program
receive start
spawn a Parent
send Parent@a 1
send Parent@a 2
await done @a
await drain
print \"over\"
end
actor Parent serial started
var child -1
starting again
if again == 0
spawn c Child
set child c
end
end
receive m
if m == 2
fail
end
send Child@child m
end
actor Child serial started
receive m
print \"got \", m, \" \"
end
stopping
print \"child ends \"
end
mail Main 0";
        // It fails once: it ends, or goes on with its child. Then nobody ends it.
        assert_eq!(
            outputs(input),
            [
                r#""got 1 " and then waits forever"#,
                r#""got 1 child ends over""#,
                r#""got 1 overchild ends ""#
            ]
        );
        // The actors that `main` started do not depend on each other.
        let apart = input.replace("spawn a Parent", "spawn a Parent\nspawn b Child");
        let apart = apart.replace("await drain", "await drain\nsend Child@b 7\nawait drain");
        assert!(outputs(&apart).contains(&r#""got 1 child ends got 7 over""#.to_string()));
    }

    #[test]
    fn a_task_can_go_to_another_scope() {
        let code = "task a 1
await
print \"a \"
give m
end
hand a 2
cancel-tasks 1
await tasks 1
await task a
take a y
print y, \" \"";
        assert_eq!(alone("serial", code), [r#""a 1 a 2 ""#]);
    }

    #[test]
    fn a_cancelled_task_has_no_result() {
        let code = "task a
await else undo
give 7
label undo
print \"undo \"
quit
end
await
cancel a
await task a
take a y else lost why
print y, \" \"
goto over
label lost
print \"why\", why, \" \"
label over";
        // It was cancelled before it began, while it waited, or too late.
        let all = alone("serial", code);
        for (printed, possible) in [
            ("why2 7 ", true),
            ("undo why2 why2 ", true),
            ("7 7 ", true),
            ("undo 7 7 ", false),
        ] {
            assert_eq!(
                all.contains(&format!("{printed:?}")),
                possible,
                "{printed} {all:?}"
            );
        }
    }

    #[test]
    fn a_send_says_why_it_was_refused() {
        let input = "actors 1
outputs
actor Main serial program
receive start
spawn a Worker
try-send x Worker@a 1
try-send y Worker@a 2
stop @a
try-send z Worker@a 3
await done @a
try-send w Worker@a 4
print x, y, z, w
end
actor Worker serial mailbox 1 started
receive m
end
mail Main 0";
        // The first message may have left the mailbox before the second one.
        assert_eq!(
            outputs(input),
            [r#""0023""#, r#""0033""#, r#""0123""#, r#""0133""#]
        );
    }

    #[test]
    fn texts_are_put_together() {
        let code = "join a \"n\", m, bool m == 1
join b text a, \"!\"
join c \"n1true!\"
print text b, b == c, 7 / m, \" \"";
        assert_eq!(alone("serial", code), [r#""n1true!17 n2false!03 ""#]);
    }

    #[test]
    fn a_fault_of_the_arithmetic_can_be_caught() {
        let code = "handler bad code
let y 9223372036854775807 + m
label bad
print code
let code 0
handler bad2 code
let y m % (m - 1)
label bad2
print code, \" \"";
        assert_eq!(alone("serial", code), [r#""12 10 ""#]);
    }

    #[test]
    fn a_loop_without_effect_is_not_a_pass() {
        let input = COUNTER
            .replace("let i i + 1\n", "")
            .replace("send Counter i, 10\nawait\n", "");
        let error = check(&input, false).unwrap_err();
        assert_eq!(
            error,
            "inconclusive: Main loops without any effect. What follows is not modelled"
        );
    }

    #[test]
    fn rejects_bad_jumps_and_messages() {
        for (from, to, message) in [
            ("goto again", "goto nowhere", "unknown label nowhere"),
            ("let i 0", "label again", "declared twice"),
            (
                "send Counter i, 10",
                "send Counter i",
                "Counter has 2 values",
            ),
            ("mail Main 0", "mail Main 0, 1", "Main has 1 values"),
            ("receive n by", "receive n n", "declared twice"),
            ("\\h", "\\q", "unknown escape"),
            (
                "outputs",
                "fewer states\ncancel any\noutputs",
                "fewer states needs",
            ),
            ("let i 0", "push i 0", "unknown list i"),
            ("let i 0", "new i 0\nlet i 0", "i is a list"),
            ("let i 0", "new l 0\nlet i l", "use l[...]"),
            (
                "let i 0",
                "spawn i Counter 0",
                "not an actor started with 1",
            ),
            ("await\nlet", "await soon\nlet", "await takes no soon"),
        ] {
            let error = check(&COUNTER.replace(from, to), false).unwrap_err();
            assert!(error.contains(message), "{to}: {error}");
        }
    }

    #[test]
    fn unfinished_search_is_not_a_pass() {
        let input = "actors 1\nstates 50\nactor A serial\nvar x 0\nreceive m\nset x x + 1\nsend A m\nend\nmail A 1\ninvariant A.x >= 0";
        assert!(check(input, false).unwrap_err().starts_with("inconclusive"));
    }
}
