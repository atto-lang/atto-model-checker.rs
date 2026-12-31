//! Every schedule of a small actor model.
//!
//! The rules match `formal/verification/lean/actors/AttoActors/Machine.lean` in
//! atto-spec, with one addition: mailboxes have a size here, so
//! a send is admitted or refused by what is really queued and reserved.
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

const DEFAULT_STATES: usize = 200_000;
const MAX_STATES: usize = 2_000_000;
const MAX_INTERNAL: usize = 10_000;

#[derive(Clone, Debug)]
enum Expr {
    Number(i64),
    State(usize, usize),
    Local(usize),
    Binary(&'static str, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug)]
enum Op {
    Let(usize, Expr),
    Set(usize, Expr),
    Send(usize, Expr),
    Await,
    Fail,
    MayFail,
    UnlessJump(Expr, usize),
    Jump(usize),
}

struct ActorDef {
    name: String,
    limit: usize,
    mailbox: usize,
    vars: Vec<(String, i64)>,
    locals: Vec<String>,
    code: Vec<Op>,
}

struct Model {
    actors: Vec<ActorDef>,
    mail: Vec<(usize, i64)>,
    invariants: Vec<(String, Expr)>,
    at_commit: bool,
    /// False keeps a serial receive's work private until the receive ends.
    commit_at_await: bool,
    cancel: bool,
    states: usize,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Frame {
    pc: usize,
    locals: Vec<i64>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Actor {
    live: Vec<i64>,
    committed: Vec<i64>,
    running: Option<Frame>,
    parked: Vec<(u32, Frame)>,
    next_ticket: u32,
    inbox: Vec<i64>,
    staged: Vec<(usize, i64)>,
}

type State = Vec<Actor>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Label {
    Start(usize),
    Resume(usize, u32),
    Cancel(usize, u32),
    Run(usize, bool),
}

impl Label {
    fn actor(self) -> usize {
        match self {
            Label::Start(a) | Label::Resume(a, _) | Label::Cancel(a, _) | Label::Run(a, _) => a,
        }
    }
}

// ---- reading a model ----

fn tokens(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let (mut out, mut i) = (Vec::new(), 0);
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        let start = i;
        if c.is_ascii_alphanumeric() || c == '_' {
            while i < chars.len()
                && (chars[i].is_ascii_alphanumeric() || matches!(chars[i], '_' | '.'))
            {
                i += 1;
            }
        } else {
            let two: String = chars[i..chars.len().min(i + 2)].iter().collect();
            i += if matches!(two.as_str(), "==" | "!=" | "<=" | ">=" | "&&" | "||") {
                2
            } else {
                1
            };
        }
        out.push(chars[start..i].iter().collect());
    }
    out
}

const LEVELS: [&[&str]; 5] = [
    &["||"],
    &["&&"],
    &["==", "!=", "<", "<=", ">", ">="],
    &["+", "-"],
    &["*", "%"],
];

struct Parser<'a> {
    tokens: Vec<String>,
    at: usize,
    resolve: &'a dyn Fn(&str) -> Option<Expr>,
}

impl Parser<'_> {
    fn level(&mut self, level: usize) -> Result<Expr, String> {
        if level == LEVELS.len() {
            return self.atom();
        }
        let mut left = self.level(level + 1)?;
        while let Some(op) = self
            .tokens
            .get(self.at)
            .and_then(|t| LEVELS[level].iter().find(|o| *o == t))
        {
            self.at += 1;
            left = Expr::Binary(op, Box::new(left), Box::new(self.level(level + 1)?));
        }
        Ok(left)
    }
    fn atom(&mut self) -> Result<Expr, String> {
        let token = self
            .tokens
            .get(self.at)
            .cloned()
            .ok_or("expression ends early")?;
        self.at += 1;
        if token == "(" {
            let inner = self.level(0)?;
            if self.tokens.get(self.at).map(String::as_str) != Some(")") {
                return Err("missing )".into());
            }
            self.at += 1;
            return Ok(inner);
        }
        if token == "-" {
            return Ok(Expr::Binary(
                "-",
                Box::new(Expr::Number(0)),
                Box::new(self.atom()?),
            ));
        }
        if token.starts_with(|c: char| c.is_ascii_digit()) {
            return token
                .parse()
                .map(Expr::Number)
                .map_err(|_| format!("bad number {token}"));
        }
        (self.resolve)(&token).ok_or(format!("unknown name {token}"))
    }
}

fn expression(text: &str, resolve: &dyn Fn(&str) -> Option<Expr>) -> Result<Expr, String> {
    let mut parser = Parser {
        tokens: tokens(text),
        at: 0,
        resolve,
    };
    let expr = parser.level(0)?;
    match parser.tokens.get(parser.at) {
        None => Ok(expr),
        Some(extra) => Err(format!("unexpected {extra}")),
    }
}

fn split(line: &str) -> (&str, &str) {
    let (word, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
    (word, rest.trim())
}

fn name(text: &str) -> Result<String, String> {
    let ok = text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    ok.then(|| text.to_string())
        .ok_or(format!("bad name {text:?}"))
}

fn parse(input: &str) -> Result<Model, String> {
    let lines: Vec<(usize, &str)> = input
        .lines()
        .enumerate()
        .map(|(i, l)| (i + 1, l.split('#').next().unwrap_or("").trim()))
        .filter(|(_, l)| !l.is_empty())
        .collect();
    if lines.first().map(|l| l.1) != Some("actors 1") {
        return Err("the first line must be: actors 1".into());
    }
    let fail = |line: usize, text: String| format!("line {line}: {text}");
    // Names first, so a send can name an actor declared later.
    let mut ids = BTreeMap::new();
    for (line, text) in &lines {
        if let ("actor", rest) = split(text) {
            let id = name(split(rest).0).map_err(|e| fail(*line, e))?;
            let next = ids.len();
            if ids.insert(id.clone(), next).is_some() {
                return Err(fail(*line, format!("actor {id} is declared twice")));
            }
        }
    }
    let mut model = Model {
        actors: Vec::new(),
        mail: Vec::new(),
        invariants: Vec::new(),
        at_commit: true,
        commit_at_await: true,
        cancel: false,
        states: DEFAULT_STATES,
    };
    let mut pending = Vec::new();
    // Open `if` blocks: the jump to patch.
    let mut open: Vec<usize> = Vec::new();
    let mut receiving = false;
    for &(line, text) in &lines[1..] {
        let (word, rest) = split(text);
        let result = (|| -> Result<(), String> {
            if receiving {
                let id = model.actors.len() - 1;
                let actor = &mut model.actors[id];
                let vars = actor.vars.clone();
                let locals = actor.locals.clone();
                let resolve = |n: &str| {
                    locals
                        .iter()
                        .position(|l| l == n)
                        .map(Expr::Local)
                        .or_else(|| {
                            vars.iter()
                                .position(|(v, _)| v == n)
                                .map(|v| Expr::State(id, v))
                        })
                };
                let op = match word {
                    "let" => {
                        let (target, value) = split(rest);
                        let value = expression(value, &resolve)?;
                        let target = name(target)?;
                        if vars.iter().any(|(v, _)| *v == target) {
                            return Err(format!("{target} is a state variable; use set"));
                        }
                        let slot = locals.iter().position(|l| *l == target).unwrap_or_else(|| {
                            actor.locals.push(target);
                            locals.len()
                        });
                        Op::Let(slot, value)
                    }
                    "set" => {
                        let (target, value) = split(rest);
                        let slot = vars
                            .iter()
                            .position(|(v, _)| v == target)
                            .ok_or(format!("{target} is not a state variable"))?;
                        Op::Set(slot, expression(value, &resolve)?)
                    }
                    "send" => {
                        let (target, value) = split(rest);
                        let target = *ids.get(target).ok_or(format!("unknown actor {target}"))?;
                        Op::Send(target, expression(value, &resolve)?)
                    }
                    "if" => {
                        open.push(actor.code.len());
                        Op::UnlessJump(expression(rest, &resolve)?, usize::MAX)
                    }
                    "await" | "fail" | "may-fail" | "else" | "end" if !rest.is_empty() => {
                        return Err(format!("{word} takes nothing after it"));
                    }
                    "await" => Op::Await,
                    "fail" => Op::Fail,
                    "may-fail" => Op::MayFail,
                    "else" => {
                        let at = open.pop().ok_or("else without if")?;
                        let here = actor.code.len();
                        let Op::UnlessJump(_, to) = &mut actor.code[at] else {
                            return Err("second else".into());
                        };
                        *to = here + 1;
                        open.push(here);
                        Op::Jump(usize::MAX)
                    }
                    "end" => {
                        let here = actor.code.len();
                        match open.pop() {
                            Some(at) => match &mut actor.code[at] {
                                Op::UnlessJump(_, to) | Op::Jump(to) => *to = here,
                                _ => unreachable!(),
                            },
                            None => receiving = false,
                        }
                        return Ok(());
                    }
                    _ => return Err(format!("unknown instruction {word}")),
                };
                actor.code.push(op);
                return Ok(());
            }
            match word {
                "actor" => {
                    let fields: Vec<&str> = rest.split_whitespace().collect();
                    let (limit, mailbox) = match fields.as_slice() {
                        [_, "serial"] => (1, 512),
                        [_, "concurrent"] => (64, 512),
                        [_, "serial", "mailbox", m] => {
                            (1, m.parse().map_err(|_| "bad mailbox size")?)
                        }
                        [_, "concurrent", "mailbox", m] => {
                            (64, m.parse().map_err(|_| "bad mailbox size")?)
                        }
                        _ => {
                            return Err("expected: actor NAME serial|concurrent [mailbox N]".into())
                        }
                    };
                    if mailbox == 0 {
                        return Err("bad mailbox size".into());
                    }
                    model.actors.push(ActorDef {
                        name: fields[0].into(),
                        limit,
                        mailbox,
                        vars: vec![],
                        locals: vec![],
                        code: vec![],
                    });
                }
                "var" => {
                    let (var, value) = split(rest);
                    let var = name(var)?;
                    let value = value.parse().map_err(|_| "expected: var NAME NUMBER")?;
                    let actor = model.actors.last_mut().ok_or("var outside an actor")?;
                    if !actor.locals.is_empty() {
                        return Err("var after receive".into());
                    }
                    if actor.vars.iter().any(|(v, _)| *v == var) {
                        return Err(format!("{var} is declared twice"));
                    }
                    actor.vars.push((var, value));
                }
                "receive" => {
                    let payload = name(rest)?;
                    let actor = model.actors.last_mut().ok_or("receive outside an actor")?;
                    if !actor.locals.is_empty() {
                        return Err("an actor has one receive".into());
                    }
                    if actor.vars.iter().any(|(v, _)| *v == payload) {
                        return Err(format!("{payload} is already a state variable"));
                    }
                    actor.locals.push(payload);
                    receiving = true;
                }
                "mail" => {
                    let (target, value) = split(rest);
                    let target = *ids.get(target).ok_or(format!("unknown actor {target}"))?;
                    model.mail.push((
                        target,
                        value.parse().map_err(|_| "expected: mail ACTOR NUMBER")?,
                    ));
                }
                "invariant" => pending.push((line, rest.to_string())),
                "publish" => {
                    model.at_commit = match rest {
                        "at-commit" => true,
                        "immediate" => false,
                        _ => return Err("expected: publish at-commit|immediate".into()),
                    }
                }
                "commit" => {
                    model.commit_at_await = match rest {
                        "at-await" => true,
                        "at-end" => false,
                        _ => return Err("expected: commit at-await|at-end".into()),
                    }
                }
                "cancel" if rest == "any" => model.cancel = true,
                "states" => {
                    model.states = rest
                        .parse()
                        .ok()
                        .filter(|n| (1..=MAX_STATES).contains(n))
                        .ok_or(format!("states must be 1 to {MAX_STATES}"))?;
                }
                _ => return Err(format!("unknown record {word}")),
            }
            Ok(())
        })();
        result.map_err(|e| fail(line, e))?;
    }
    if receiving {
        return Err("the last receive has no end".into());
    }
    if let Some(actor) = model.actors.iter().find(|a| a.locals.is_empty()) {
        return Err(format!("actor {} has no receive", actor.name));
    }
    if !model.commit_at_await && model.actors.iter().any(|a| a.limit != 1) {
        return Err(
            "commit at-end needs every actor to be serial: overlapping receives share one state"
                .into(),
        );
    }
    if pending.is_empty() {
        return Err("nothing to check: add an invariant".into());
    }
    for (line, text) in pending {
        let resolve = |n: &str| {
            let (actor, var) = n.split_once('.')?;
            let actor = *ids.get(actor)?;
            let var = model.actors[actor]
                .vars
                .iter()
                .position(|(v, _)| v == var)?;
            Some(Expr::State(actor, var))
        };
        let expr = expression(&text, &resolve).map_err(|e| fail(line, e))?;
        model.invariants.push((text, expr));
    }
    for (id, actor) in model.actors.iter().enumerate() {
        if model.mail.iter().filter(|(t, _)| *t == id).count() > actor.mailbox {
            return Err(format!(
                "more starting mail than the mailbox of {} holds",
                actor.name
            ));
        }
    }
    Ok(model)
}

// ---- running it ----

/// `None` is an arithmetic failure. In guest code that fails the turn.
fn eval(expr: &Expr, state: &dyn Fn(usize, usize) -> i64, locals: &[i64]) -> Option<i64> {
    Some(match expr {
        Expr::Number(n) => *n,
        Expr::State(actor, var) => state(*actor, *var),
        Expr::Local(slot) => locals[*slot],
        Expr::Binary(op, a, b) => {
            let (a, b) = (eval(a, state, locals)?, eval(b, state, locals)?);
            match *op {
                "+" => a.checked_add(b)?,
                "-" => a.checked_sub(b)?,
                "*" => a.checked_mul(b)?,
                "%" => a.checked_rem(b)?,
                "==" => (a == b) as i64,
                "!=" => (a != b) as i64,
                "<" => (a < b) as i64,
                "<=" => (a <= b) as i64,
                ">" => (a > b) as i64,
                ">=" => (a >= b) as i64,
                "&&" => (a != 0 && b != 0) as i64,
                _ => (a != 0 || b != 0) as i64,
            }
        }
    })
}

enum Next {
    Write(usize, i64),
    Send(usize, i64),
    Await,
    MayFail,
    Fail,
    Done,
}

/// Follows lets and jumps to the next thing that has an effect.
fn advance(code: &[Op], frame: &mut Frame, live: &[i64]) -> Next {
    let mut budget = MAX_INTERNAL;
    loop {
        budget -= 1;
        if budget == 0 {
            return Next::Fail;
        }
        let Some(op) = code.get(frame.pc) else {
            return Next::Done;
        };
        frame.pc += 1;
        let value = |e: &Expr| eval(e, &|_, v| live[v], &frame.locals);
        match op {
            Op::Let(slot, e) => match value(e) {
                Some(v) => frame.locals[*slot] = v,
                None => return Next::Fail,
            },
            Op::UnlessJump(e, to) => match value(e) {
                Some(0) => frame.pc = *to,
                Some(_) => {}
                None => return Next::Fail,
            },
            Op::Jump(to) => frame.pc = *to,
            Op::Set(var, e) => return value(e).map_or(Next::Fail, |v| Next::Write(*var, v)),
            Op::Send(target, e) => return value(e).map_or(Next::Fail, |v| Next::Send(*target, v)),
            Op::Await => return Next::Await,
            Op::Fail => return Next::Fail,
            Op::MayFail => return Next::MayFail,
        }
    }
}

impl Model {
    fn initial(&self) -> State {
        self.actors
            .iter()
            .enumerate()
            .map(|(id, def)| {
                let vars: Vec<i64> = def.vars.iter().map(|v| v.1).collect();
                Actor {
                    live: vars.clone(),
                    committed: vars,
                    running: None,
                    parked: vec![],
                    next_ticket: 0,
                    inbox: self
                        .mail
                        .iter()
                        .filter(|(t, _)| *t == id)
                        .map(|m| m.1)
                        .collect(),
                    staged: vec![],
                }
            })
            .collect()
    }

    /// Queued mail plus room promised to turns that have not committed.
    fn occupied(&self, state: &State, target: usize) -> usize {
        state[target].inbox.len()
            + state
                .iter()
                .flat_map(|a| &a.staged)
                .filter(|(t, _)| *t == target)
                .count()
    }

    fn labels(&self, state: &State) -> Vec<Label> {
        let mut out = Vec::new();
        for (id, actor) in state.iter().enumerate() {
            if let Some(frame) = &actor.running {
                out.push(Label::Run(id, false));
                let next = advance(&self.actors[id].code, &mut frame.clone(), &actor.live);
                if matches!(next, Next::MayFail) {
                    out.push(Label::Run(id, true));
                }
            } else {
                if !actor.inbox.is_empty() && actor.parked.len() < self.actors[id].limit {
                    out.push(Label::Start(id));
                }
                out.extend(actor.parked.iter().map(|p| Label::Resume(id, p.0)));
            }
            if self.cancel {
                out.extend(actor.parked.iter().map(|p| Label::Cancel(id, p.0)));
            }
        }
        out
    }

    /// The next state, and the actors this step reads or changes.
    fn step(&self, state: &State, label: Label) -> Option<(State, Vec<usize>)> {
        let id = label.actor();
        let mut next = state.clone();
        let mut touched = vec![id];
        let actor = &mut next[id];
        match label {
            Label::Start(_) => {
                if actor.running.is_some()
                    || actor.inbox.is_empty()
                    || actor.parked.len() >= self.actors[id].limit
                {
                    return None;
                }
                let mut locals = vec![0; self.actors[id].locals.len()];
                locals[0] = actor.inbox.remove(0);
                actor.running = Some(Frame { pc: 0, locals });
            }
            Label::Resume(_, ticket) => {
                let at = actor.parked.iter().position(|p| p.0 == ticket)?;
                if actor.running.is_some() {
                    return None;
                }
                actor.running = Some(actor.parked.remove(at).1);
            }
            Label::Cancel(_, ticket) => {
                let at = actor.parked.iter().position(|p| p.0 == ticket)?;
                actor.parked.remove(at);
                if !self.commit_at_await {
                    touched.extend(actor.staged.iter().map(|s| s.0));
                    actor.live = actor.committed.clone();
                    actor.staged.clear();
                }
            }
            Label::Run(_, fails) => {
                let mut frame = actor.running.take()?;
                let effect = advance(&self.actors[id].code, &mut frame, &actor.live);
                let mut commit = false;
                match effect {
                    Next::Write(var, value) => {
                        actor.live[var] = value;
                        actor.running = Some(frame);
                    }
                    Next::MayFail if !fails => actor.running = Some(frame),
                    Next::Send(target, value) => {
                        actor.running = Some(frame);
                        touched.push(target);
                        if self.occupied(&next, target) < self.actors[target].mailbox {
                            if self.at_commit {
                                next[id].staged.push((target, value));
                            } else {
                                next[target].inbox.push(value);
                            }
                        }
                    }
                    Next::Await => {
                        actor.parked.push((actor.next_ticket, frame));
                        actor.next_ticket += 1;
                        commit = self.commit_at_await;
                    }
                    Next::Done => commit = true,
                    Next::Fail | Next::MayFail => {
                        // Giving reserved room back affects those targets too.
                        touched.extend(actor.staged.iter().map(|s| s.0));
                        actor.live = actor.committed.clone();
                        actor.parked.clear();
                        actor.staged.clear();
                    }
                }
                if commit {
                    let actor = &mut next[id];
                    actor.committed = actor.live.clone();
                    for (target, value) in std::mem::take(&mut actor.staged) {
                        touched.push(target);
                        next[target].inbox.push(value);
                    }
                }
            }
        }
        Some((next, touched))
    }

    fn broken(&self, state: &State) -> Result<Option<String>, String> {
        for (text, expr) in &self.invariants {
            match eval(expr, &|a, v| state[a].committed[v], &[]) {
                Some(0) => return Ok(Some(text.clone())),
                Some(_) => {}
                None => return Err(format!("invariant {text}: arithmetic failure")),
            }
        }
        for (id, def) in self.actors.iter().enumerate() {
            if self.occupied(state, id) > def.mailbox {
                return Ok(Some(format!(
                    "mailbox of {} holds at most {}",
                    def.name, def.mailbox
                )));
            }
        }
        Ok(None)
    }

    fn describe(&self, state: &State, label: Label) -> String {
        let who = &self.actors[label.actor()].name;
        let actor = &state[label.actor()];
        match label {
            Label::Start(_) => format!("{who} starts message {}", actor.inbox[0]),
            Label::Resume(_, t) => format!("{who} resumes receive #{t}"),
            Label::Cancel(_, t) => format!("{who} loses receive #{t} to cancellation"),
            Label::Run(id, fails) => {
                let mut frame = actor.running.clone().expect("a run label has a frame");
                match advance(&self.actors[id].code, &mut frame, &actor.live) {
                    Next::Write(var, v) => {
                        format!("{who} sets {} = {v}", self.actors[id].vars[var].0)
                    }
                    Next::Send(t, v) => {
                        let refused = self.occupied(state, t) >= self.actors[t].mailbox;
                        format!(
                            "{who} sends {v} to {}{}",
                            self.actors[t].name,
                            if refused { " (refused: full)" } else { "" }
                        )
                    }
                    Next::Await => {
                        let commits = if self.commit_at_await {
                            " (state and mail commit)"
                        } else {
                            ""
                        };
                        format!("{who} awaits as receive #{}{commits}", actor.next_ticket)
                    }
                    Next::MayFail if !fails => format!("{who} does not fail"),
                    Next::MayFail | Next::Fail => format!("{who} fails (state goes back)"),
                    Next::Done => format!("{who} finishes (state and mail commit)"),
                }
            }
        }
    }
}

/// A state, and the state and step that first led to it.
type Visited = (Rc<State>, Option<(usize, Label)>);

/// The report, and whether something broke. An unfinished search is an error.
///
/// With `check_swaps`, every pair of steps the independence rule calls
/// swappable is run in both orders and must meet in the same state.
pub fn check(input: &str, check_swaps: bool) -> Result<(String, bool), String> {
    let model = parse(input)?;
    let first = Rc::new(model.initial());
    let mut seen: HashMap<Rc<State>, usize> = HashMap::from([(first.clone(), 0)]);
    let mut order: Vec<Visited> = vec![(first, None)];
    let (mut at, mut swaps, mut dependent) = (0, 0u64, 0u64);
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
        let labels = model.labels(&state);
        let mut results = Vec::with_capacity(labels.len());
        for &label in &labels {
            let (next, touched) = model
                .step(&state, label)
                .ok_or("internal error: an offered step was refused")?;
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
    let mut text = format!(
        "HOLDS in every schedule of this model: {} states\n",
        order.len()
    );
    if check_swaps {
        text += &format!("{swaps} independent pairs swapped with the same result, {dependent} pairs left ordered\n");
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
    #[test]
    fn random_models_respect_independence_and_mailboxes() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut pick = |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let mut swaps = 0;
        for _ in 0..400 {
            let mut input = String::from("actors 1\nstates 20000\n");
            input += if pick(4) == 0 {
                "publish immediate\n"
            } else {
                "publish at-commit\n"
            };
            if pick(3) == 0 {
                input += "cancel any\n";
            }
            for a in 0..3 {
                let kind = if pick(2) == 0 { "serial" } else { "concurrent" };
                input += &format!(
                    "actor A{a} {kind} mailbox {}\nvar x 0\nreceive m\n",
                    1 + pick(2)
                );
                for _ in 0..1 + pick(4) {
                    input += &match pick(6) {
                        0 => "await\n".to_string(),
                        1 => "set x x + m\n".into(),
                        2 => "may-fail\n".into(),
                        // Only to a later actor, so every model is finite.
                        _ if a < 2 => format!("send A{} x + m\n", a + 1 + pick(2 - a)),
                        _ => "set x m\n".into(),
                    };
                }
                input += "end\n";
            }
            input += "mail A0 1\nmail A1 2\ninvariant A0.x == A0.x\n";
            match check(&input, true) {
                Ok((text, broken)) => {
                    assert!(!broken, "{input}\n{text}");
                    let line = text.lines().nth(1).unwrap();
                    swaps += line.split(' ').next().unwrap().parse::<u64>().unwrap();
                }
                Err(error) => assert!(error.starts_with("inconclusive"), "{input}\n{error}"),
            }
        }
        assert!(swaps > 10_000, "only {swaps} swaps tested");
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

    #[test]
    fn unfinished_search_is_not_a_pass() {
        let input = "actors 1\nstates 50\nactor A serial\nvar x 0\nreceive m\nset x x + 1\nsend A m\nend\nmail A 1\ninvariant A.x >= 0";
        assert!(check(input, false).unwrap_err().starts_with("inconclusive"));
    }
}
