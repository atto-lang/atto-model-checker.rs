//! Every schedule of one actor's mailbox with batch receive and urgent mail.
//!
//! The rules are those of `proposals/batch-receive-and-urgent-mail-v1.md`,
//! chapter 18 (restart) and chapter 27 (rules 13 and 19) in atto-spec. The
//! mailbox is two real queues, as a runtime would build it. The checks do not
//! trust it: they work from the delivery number of each message and from
//! counters of their own. Each `Broken` value breaks one rule, and a test
//! requires the checks to notice.
use std::collections::{HashMap, VecDeque};
use std::fmt::Write;

const MAX_STATES: usize = 4_000_000;
const NORMAL: usize = 0;
const URGENT: usize = 1;

/// A message variant. The pairs are for the old and the new code.
struct Kind {
    name: &'static str,
    queue: [usize; 2],
    reads: [bool; 2],
}

const fn kind(name: &'static str, queue: [usize; 2], reads: [bool; 2]) -> Kind {
    Kind { name, queue, reads }
}

const BOTH: [bool; 2] = [true, true];
const OLD: [bool; 2] = [true, false];
const NEW: [bool; 2] = [false, true];
const PUBLISH: Kind = kind("normal", [NORMAL; 2], BOTH);
const ACK: Kind = kind("urgent", [URGENT; 2], BOTH);
const OLD_PUBLISH: Kind = kind("normal-old-only", [NORMAL; 2], OLD);
const OLD_ACK: Kind = kind("urgent-old-only", [URGENT; 2], OLD);
const NEW_ACK: Kind = kind("urgent-new-only", [URGENT; 2], NEW);
const PROMOTED: Kind = kind("becomes-urgent", [NORMAL, URGENT], BOTH);
const DEMOTED: Kind = kind("becomes-normal", [URGENT, NORMAL], BOTH);

/// What one search covers.
struct Setting {
    name: &'static str,
    kinds: &'static [Kind],
    /// Kinds already waiting at the start.
    waiting: &'static [usize],
    sends: u8,
    open_sends: usize,
    room: [usize; 2],
    in_a_row: u8,
    receives: usize,
    limits: &'static [usize],
    failures: u8,
    upgrade: bool,
}

const SETTINGS: &[Setting] = &[
    Setting {
        name: "two queues, restarts",
        kinds: &[PUBLISH, ACK],
        waiting: &[],
        sends: 6,
        open_sends: 1,
        room: [3, 4],
        in_a_row: 2,
        receives: 1,
        limits: &[1, 3],
        failures: 2,
        upgrade: false,
    },
    Setting {
        name: "overlapping receives",
        kinds: &[PUBLISH, ACK],
        waiting: &[],
        sends: 5,
        open_sends: 1,
        room: [3, 4],
        in_a_row: 2,
        receives: 2,
        limits: &[1, 3],
        failures: 1,
        upgrade: false,
    },
    Setting {
        name: "upgrade, same queues",
        kinds: &[PUBLISH, ACK, OLD_PUBLISH, OLD_ACK, NEW_ACK],
        waiting: &[],
        sends: 4,
        open_sends: 1,
        room: [3, 3],
        in_a_row: 1,
        receives: 2,
        limits: &[2],
        failures: 1,
        upgrade: true,
    },
    Setting {
        name: "upgrade, other queues",
        kinds: &[ACK, OLD_PUBLISH, PROMOTED, DEMOTED],
        waiting: &[],
        sends: 4,
        open_sends: 2,
        room: [3, 2],
        in_a_row: 1,
        receives: 1,
        limits: &[2],
        failures: 1,
        upgrade: true,
    },
    Setting {
        name: "8 in a row, as decided",
        kinds: &[PUBLISH, ACK],
        waiting: &[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
        sends: 1,
        open_sends: 1,
        room: [4, 12],
        in_a_row: 8,
        receives: 1,
        limits: &[1, 3, 63],
        failures: 2,
        upgrade: false,
    },
];

/// One rule, broken on purpose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Broken {
    HeldMailCounts,
    RestartResetsCount,
    SwitchIgnoresOpenSends,
    SwitchChecksNormalOnly,
    SwitchIgnoresSuspended,
    BatchCrossesSwitch,
    BatchIgnoresCount,
    BatchSkips,
    BatchRunsAgain,
    RestartDropsMail,
    RestartMergesQueues,
    SortByQueue,
    SharedRoom,
    NormalFirst,
    RestartAcceptsAll,
    SwitchResetsCount,
}

/// Each broken rule, and the setting that must notice it.
const BROKEN: &[(&str, Broken, usize)] = &[
    ("held-mail-counts", Broken::HeldMailCounts, 2),
    ("restart-resets-count", Broken::RestartResetsCount, 0),
    (
        "switch-ignores-open-sends",
        Broken::SwitchIgnoresOpenSends,
        2,
    ),
    (
        "switch-checks-normal-only",
        Broken::SwitchChecksNormalOnly,
        2,
    ),
    (
        "switch-ignores-suspended",
        Broken::SwitchIgnoresSuspended,
        2,
    ),
    ("batch-crosses-switch", Broken::BatchCrossesSwitch, 2),
    ("batch-ignores-count", Broken::BatchIgnoresCount, 0),
    ("batch-skips", Broken::BatchSkips, 2),
    ("batch-runs-again", Broken::BatchRunsAgain, 0),
    ("restart-drops-mail", Broken::RestartDropsMail, 0),
    ("restart-merges-queues", Broken::RestartMergesQueues, 0),
    ("sort-by-queue", Broken::SortByQueue, 3),
    ("shared-room", Broken::SharedRoom, 0),
    ("normal-first", Broken::NormalFirst, 0),
    ("restart-accepts-all", Broken::RestartAcceptsAll, 2),
    ("switch-resets-count", Broken::SwitchResetsCount, 3),
];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Mail {
    /// The order of delivery, over both queues.
    number: u8,
    kind: u8,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Receive {
    code: usize,
    mail: Vec<Mail>,
    batched: bool,
    awaited: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    code: usize,
    upgrading: bool,
    upgrades: u8,
    queues: [VecDeque<Mail>; 2],
    /// Urgent messages started in a row while normal mail could start.
    count: u8,
    running: Option<Receive>,
    /// Failed and not yet running again. Mail still arrives.
    down: bool,
    suspended: Vec<Receive>,
    /// Sends with a reserved place whose sender has not committed.
    open: Vec<u8>,
    sends: u8,
    failures: u8,
    delivered: u8,
    // Kept for the checks only.
    started: u16,
    finished: u8,
    lost: u8,
    row: u8,
    overtaken: u8,
}

#[derive(Clone, Copy, Debug)]
enum Step {
    Send(u8),
    Commit(usize),
    Abort(usize),
    Start,
    Batch { limit: usize, same: bool },
    Await,
    Resume(usize),
    Finish,
    Fail,
    Recover,
    Upgrade,
    Switch,
    RollBack,
    CancelOld,
}

pub struct Found {
    pub problem: String,
    pub steps: Vec<String>,
}

struct Totals {
    states: usize,
    /// The most normal messages that started while one urgent message waited.
    overtaken: u8,
}

struct Search<'a> {
    set: &'a Setting,
    broken: Option<Broken>,
    /// The answer that was not chosen: during an upgrade, urgent mail that both
    /// versions can read waits for the new code even while old normal mail is left.
    hold_urgent: bool,
}

impl Search<'_> {
    fn is(&self, rule: Broken) -> bool {
        self.broken == Some(rule)
    }

    fn queue_of(&self, kind: u8, code: usize) -> usize {
        self.set.kinds[kind as usize].queue[code]
    }

    fn old_only(&self, kind: u8) -> bool {
        !self.set.kinds[kind as usize].reads[1]
    }

    fn open_in(&self, s: &State, queue: usize) -> usize {
        s.open
            .iter()
            .filter(|k| self.queue_of(**k, s.code) == queue)
            .count()
    }

    /// How many messages at the front of a queue may start now.
    fn ready(&self, s: &State, queue: usize) -> usize {
        let waiting = &s.queues[queue];
        if !s.upgrading {
            return waiting.len();
        }
        let open_old = |l: usize| {
            !self.is(Broken::SwitchIgnoresOpenSends)
                && s.open
                    .iter()
                    .any(|k| self.old_only(*k) && self.queue_of(*k, s.code) == l)
        };
        let old_in = |l: usize| open_old(l) || s.queues[l].iter().any(|m| self.old_only(m.kind));
        if open_old(queue) || (!self.hold_urgent && queue == URGENT && old_in(NORMAL)) {
            return waiting.len();
        }
        waiting
            .iter()
            .rposition(|m| self.old_only(m.kind))
            .map_or(0, |at| at + 1)
    }

    fn normal_waits(&self, s: &State) -> bool {
        if self.is(Broken::HeldMailCounts) {
            !s.queues[NORMAL].is_empty()
        } else {
            self.ready(s, NORMAL) > 0
        }
    }

    fn next_queue(&self, s: &State) -> Option<usize> {
        let urgent = self.ready(s, URGENT) > 0;
        let normal = self.ready(s, NORMAL) > 0;
        if self.is(Broken::NormalFirst) && normal {
            return Some(NORMAL);
        }
        if urgent && !(self.normal_waits(s) && s.count >= self.set.in_a_row) {
            Some(URGENT)
        } else {
            normal.then_some(NORMAL)
        }
    }

    /// Takes one message out of a queue, and checks that it may start now.
    fn take(&self, s: &mut State, queue: usize, at: usize) -> Result<Mail, String> {
        let normal_ready = self.ready(s, NORMAL) > 0;
        let normal_waits = self.normal_waits(s);
        let ready = self.ready(s, queue);
        let mail = s.queues[queue].remove(at).expect("a message at this place");

        let rule = &self.set.kinds[mail.kind as usize];
        if !rule.reads[s.code] {
            return Err(format!("{} started on code that cannot read it", rule.name));
        }
        if rule.queue[s.code] != queue {
            return Err(format!("{} started from the wrong queue", rule.name));
        }
        if s.started & (1 << mail.number) != 0 {
            return Err(format!("message {} started twice", mail.number));
        }
        s.started |= 1 << mail.number;
        let older =
            s.queues.iter().flatten().any(|other| {
                other.number < mail.number && self.queue_of(other.kind, s.code) == queue
            });
        if older {
            return Err(format!(
                "message {} started before older mail of its queue",
                mail.number
            ));
        }
        if at >= ready {
            return Err(format!("message {} belongs to the new code", mail.number));
        }

        if queue == URGENT {
            s.count = if normal_waits { s.count + 1 } else { 0 };
            s.row = if normal_ready { s.row + 1 } else { 0 };
            s.overtaken = 0;
            if s.row > self.set.in_a_row {
                return Err(format!(
                    "{} urgent messages in a row while normal mail waits",
                    s.row
                ));
            }
        } else {
            s.count = 0;
            s.row = 0;
            if !s.queues[URGENT].is_empty() {
                s.overtaken += 1;
            }
        }
        Ok(mail)
    }

    fn can_switch(&self, s: &State) -> bool {
        let old = |queue: usize| s.queues[queue].iter().any(|m| self.old_only(m.kind));
        s.upgrading
            && s.running.is_none()
            && (s.suspended.is_empty() || self.is(Broken::SwitchIgnoresSuspended))
            && !old(NORMAL)
            && (!old(URGENT) || self.is(Broken::SwitchChecksNormalOnly))
            && (self.is(Broken::SwitchIgnoresOpenSends)
                || !s.open.iter().any(|k| self.old_only(*k)))
    }

    /// Steps the runtime takes by itself. The rest come from outside.
    fn own_steps(&self, s: &State) -> Vec<Step> {
        let mut out = Vec::new();
        if s.down {
            return vec![Step::Recover];
        }
        if s.running.is_some() {
            out.push(Step::Finish);
            return out;
        }
        if s.suspended.len() < self.set.receives && self.next_queue(s).is_some() {
            out.push(Step::Start);
        }
        out.extend((0..s.suspended.len()).map(Step::Resume));
        if self.can_switch(s) {
            out.push(Step::Switch);
        }
        out
    }

    fn outside_steps(&self, s: &State) -> Vec<Step> {
        let mut out = Vec::new();
        for i in 0..s.open.len() {
            out.push(Step::Commit(i));
            out.push(Step::Abort(i));
        }
        if s.sends > 0 && s.open.len() < self.set.open_sends {
            for kind in 0..self.set.kinds.len() as u8 {
                if self.admits(s, kind) {
                    out.push(Step::Send(kind));
                }
            }
        }
        if let Some(receive) = &s.running {
            if !receive.batched {
                for &limit in self.set.limits {
                    out.push(Step::Batch { limit, same: false });
                    out.push(Step::Batch { limit, same: true });
                }
            }
            if !receive.awaited {
                out.push(Step::Await);
            }
            if s.failures > 0 {
                out.push(Step::Fail);
            }
        }
        if s.upgrades > 0 && !s.upgrading {
            out.push(Step::Upgrade);
        }
        if s.upgrading {
            out.push(Step::RollBack);
            out.push(Step::CancelOld);
        }
        out
    }

    fn admits(&self, s: &State, kind: u8) -> bool {
        let reads = self.set.kinds[kind as usize].reads;
        let unchecked = s.down && self.is(Broken::RestartAcceptsAll);
        if unchecked {
            // Falls through to the check for room.
        } else if !reads[s.code] || (s.upgrading && !reads[1]) {
            return false;
        }
        let queue = self.queue_of(kind, s.code);
        let used = |l: usize| s.queues[l].len() + self.open_in(s, l);
        if self.is(Broken::SharedRoom) {
            used(NORMAL) + used(URGENT) < self.set.room[NORMAL] + self.set.room[URGENT]
        } else {
            used(queue) < self.set.room[queue]
        }
    }

    fn apply(&self, state: &State, step: Step) -> Result<State, String> {
        let mut s = state.clone();
        match step {
            Step::Send(kind) => {
                let queue = self.queue_of(kind, s.code);
                if s.queues[queue].len() + self.open_in(&s, queue) >= self.set.room[queue] {
                    return Err("a send was accepted into a full queue".into());
                }
                s.sends -= 1;
                s.open.push(kind);
                s.open.sort_unstable();
            }
            Step::Commit(i) => {
                let kind = s.open.remove(i);
                self.deliver(&mut s, kind);
            }
            Step::Abort(i) => {
                s.open.remove(i);
            }
            Step::Start => {
                let queue = self.next_queue(&s).expect("a queue that may start");
                if queue == NORMAL && self.ready(&s, URGENT) > 0 && s.row < self.set.in_a_row {
                    return Err("normal mail started while urgent mail was ready".into());
                }
                let mail = self.take(&mut s, queue, 0)?;
                if s.suspended.iter().any(|r| r.code != s.code) {
                    return Err("new code started while old code was suspended".into());
                }
                s.running = Some(Receive {
                    code: s.code,
                    mail: vec![mail],
                    batched: false,
                    awaited: false,
                });
            }
            Step::Batch { limit, same } => self.batch(&mut s, limit, same)?,
            Step::Await => {
                let mut receive = s.running.take().expect("a running receive");
                receive.awaited = true;
                receive.batched = false;
                s.suspended.push(receive);
            }
            Step::Resume(i) => s.running = Some(s.suspended.remove(i)),
            Step::Finish => {
                let receive = s.running.take().expect("a running receive");
                s.finished += receive.mail.len() as u8;
            }
            Step::Fail => self.restart(&mut s),
            Step::Recover => s.down = false,
            Step::Upgrade => {
                s.upgrades -= 1;
                s.upgrading = true;
            }
            Step::Switch => self.switch(&mut s),
            Step::RollBack => s.upgrading = false,
            Step::CancelOld => {
                let receives = s.suspended.drain(..).chain(s.running.take());
                s.lost += receives.map(|r| r.mail.len() as u8).sum::<u8>();
                for queue in &mut s.queues {
                    let before = queue.len();
                    queue.retain(|m| !self.old_only(m.kind));
                    s.lost += (before - queue.len()) as u8;
                }
            }
        }
        let held: usize = s.queues.iter().map(VecDeque::len).sum::<usize>()
            + s.running
                .iter()
                .chain(&s.suspended)
                .map(|r| r.mail.len())
                .sum::<usize>();
        if held + (s.finished + s.lost) as usize != s.delivered as usize {
            return Err("an accepted message disappeared without a report".into());
        }
        Ok(s)
    }

    fn deliver(&self, s: &mut State, kind: u8) {
        let mail = Mail {
            number: s.delivered,
            kind,
        };
        s.delivered += 1;
        s.queues[self.queue_of(kind, s.code)].push_back(mail);
    }

    fn batch(&self, s: &mut State, limit: usize, same: bool) -> Result<(), String> {
        let first = s.running.as_ref().expect("a running receive").mail[0];
        let queue = self.queue_of(first.kind, s.code);
        let mut taken = Vec::new();
        let mut at = 0;
        while taken.len() < limit && at < s.queues[queue].len() {
            if at >= self.ready(s, queue) && !self.is(Broken::BatchCrossesSwitch) {
                break;
            }
            let full_row = self.normal_waits(s) && s.count >= self.set.in_a_row;
            if queue == URGENT && full_row && !self.is(Broken::BatchIgnoresCount) {
                break;
            }
            if same && s.queues[queue][at].kind != first.kind {
                if self.is(Broken::BatchSkips) {
                    at += 1;
                    continue;
                }
                break;
            }
            taken.push(self.take(s, queue, at)?);
        }
        let receive = s.running.as_mut().expect("a running receive");
        receive.mail.extend(taken);
        receive.batched = true;
        Ok(())
    }

    fn restart(&self, s: &mut State) {
        s.failures -= 1;
        s.down = true;
        let running = s.running.take().expect("a running receive");
        if self.is(Broken::BatchRunsAgain) {
            let queue = self.queue_of(running.mail[0].kind, s.code);
            s.lost += 1;
            for &mail in running.mail[1..].iter().rev() {
                s.queues[queue].push_front(mail);
            }
        } else {
            s.lost += running.mail.len() as u8;
        }
        s.lost += s
            .suspended
            .drain(..)
            .map(|r| r.mail.len() as u8)
            .sum::<u8>();
        if self.is(Broken::RestartResetsCount) {
            s.count = 0;
        }
        if self.is(Broken::RestartDropsMail) {
            s.queues[NORMAL].clear();
        }
        if self.is(Broken::RestartMergesQueues) {
            let urgent = std::mem::take(&mut s.queues[URGENT]);
            s.queues[NORMAL].extend(urgent);
        }
    }

    fn switch(&self, s: &mut State) {
        s.upgrading = false;
        s.code = 1;
        if self.is(Broken::SwitchResetsCount) {
            s.count = 0;
        }
        let mut mail: Vec<Mail> = s.queues.iter_mut().flat_map(std::mem::take).collect();
        if !self.is(Broken::SortByQueue) {
            mail.sort_unstable_by_key(|m| m.number);
        }
        for m in mail {
            s.queues[self.queue_of(m.kind, 1)].push_back(m);
        }
    }

    fn first(&self) -> State {
        let mut s = State {
            code: 0,
            upgrading: false,
            upgrades: self.set.upgrade as u8,
            queues: Default::default(),
            count: 0,
            running: None,
            down: false,
            suspended: vec![],
            open: vec![],
            sends: self.set.sends,
            failures: self.set.failures,
            delivered: 0,
            started: 0,
            finished: 0,
            lost: 0,
            row: 0,
            overtaken: 0,
        };
        for &kind in self.set.waiting {
            self.deliver(&mut s, kind as u8);
        }
        s
    }

    /// Breadth first, so the steps of a finding are as few as possible.
    fn run(&self) -> Result<Result<Totals, Found>, String> {
        let first = self.first();
        let mut seen: HashMap<State, usize> = HashMap::from([(first.clone(), 0)]);
        let mut from: Vec<(usize, Option<Step>)> = vec![(0, None)];
        let mut queue = VecDeque::from([(first, 0)]);
        let mut overtaken = 0;
        while let Some((state, at)) = queue.pop_front() {
            overtaken = overtaken.max(state.overtaken);
            let own = self.own_steps(&state);
            // A waiting deadline must not hide a mailbox that cannot move.
            let waits = state.upgrading || state.queues.iter().any(|l| !l.is_empty());
            if own.is_empty() && state.open.is_empty() && waits {
                let problem = "stuck: mail or an upgrade waits and nothing can run".into();
                return Ok(Err(Found {
                    problem,
                    steps: self.path(&from, at, None),
                }));
            }
            for step in own.into_iter().chain(self.outside_steps(&state)) {
                match self.apply(&state, step) {
                    Err(problem) => {
                        let steps = self.path(&from, at, Some(step));
                        return Ok(Err(Found { problem, steps }));
                    }
                    Ok(next) => {
                        if seen.contains_key(&next) {
                            continue;
                        }
                        if from.len() >= MAX_STATES {
                            return Err(format!("unfinished after {MAX_STATES} states"));
                        }
                        let id = from.len();
                        from.push((at, Some(step)));
                        seen.insert(next.clone(), id);
                        queue.push_back((next, id));
                    }
                }
            }
        }
        Ok(Ok(Totals {
            states: from.len(),
            overtaken,
        }))
    }

    fn path(
        &self,
        from: &[(usize, Option<Step>)],
        mut at: usize,
        last: Option<Step>,
    ) -> Vec<String> {
        let mut steps: Vec<Step> = last.into_iter().collect();
        while let (before, Some(step)) = from[at] {
            steps.push(step);
            at = before;
        }
        steps.reverse();
        // Replayed, to name the messages that each step moved.
        let mut state = self.first();
        let mut out = Vec::new();
        for step in steps {
            let text = match step {
                Step::Send(kind) => format!("send {}", self.set.kinds[kind as usize].name),
                Step::Commit(i) => format!(
                    "deliver {} as message {}",
                    self.set.kinds[state.open[i] as usize].name, state.delivered
                ),
                other => format!("{other:?}").to_lowercase(),
            };
            out.push(text);
            match self.apply(&state, step) {
                Ok(next) => state = next,
                Err(_) => break,
            }
        }
        out
    }
}

/// The report, and whether a rule was broken.
pub fn report(args: &[String]) -> Result<(String, bool), String> {
    let mut out = String::new();
    let (broken, settings) = match args {
        [] => (None, SETTINGS),
        [name] => {
            let found = BROKEN.iter().find(|b| b.0 == name).ok_or_else(|| {
                let names: Vec<&str> = BROKEN.iter().map(|b| b.0).collect();
                format!("unknown rule to break; use one of: {}", names.join(", "))
            })?;
            (Some(found.1), &SETTINGS[found.2..=found.2])
        }
        _ => return Err("expected at most one rule to break".into()),
    };
    for set in settings {
        match (Search { set, broken, hold_urgent: false }).run()? {
            Ok(totals) => writeln!(
                out,
                "holds: {} ({} states; at most {} normal messages started while an urgent one waited)",
                set.name, totals.states, totals.overtaken
            )
            .unwrap(),
            Err(found) => {
                writeln!(out, "broken: {}: {}", set.name, found.problem).unwrap();
                for step in found.steps {
                    writeln!(out, "  {step}").unwrap();
                }
                return Ok((out, true));
            }
        }
    }
    Ok((out, false))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn search(set: &Setting, broken: Option<Broken>, hold_urgent: bool) -> Result<Totals, Found> {
        Search {
            set,
            broken,
            hold_urgent,
        }
        .run()
        .expect("a finished search")
    }

    #[test]
    fn rules_hold_in_every_setting() {
        std::thread::scope(|scope| {
            for set in SETTINGS {
                scope.spawn(move || {
                    for hold_urgent in [false, true] {
                        if hold_urgent && !set.upgrade {
                            continue;
                        }
                        match search(set, None, hold_urgent) {
                            Ok(t) => println!(
                                "{} (urgent held: {hold_urgent}): {} states, overtaken {}",
                                set.name, t.states, t.overtaken
                            ),
                            Err(f) => panic!("{}: {} {:#?}", set.name, f.problem, f.steps),
                        }
                    }
                });
            }
        });
    }

    #[test]
    fn every_broken_rule_is_noticed() {
        std::thread::scope(|scope| {
            for part in BROKEN.chunks(BROKEN.len().div_ceil(4)) {
                scope.spawn(move || {
                    for (name, broken, set) in part {
                        let Err(found) = search(&SETTINGS[*set], Some(*broken), false) else {
                            panic!("{name} went unnoticed");
                        };
                        println!("{name}: {} {:?}", found.problem, found.steps);
                    }
                });
            }
        });
    }

    /// Ten normal messages wait, the last one only for the old code, and one
    /// urgent message that both versions can read.
    #[test]
    fn urgent_mail_need_not_wait_for_old_normal_mail() {
        let set = Setting {
            name: "drain",
            kinds: &[PUBLISH, ACK, OLD_PUBLISH],
            waiting: &[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
            sends: 0,
            open_sends: 0,
            room: [12, 4],
            in_a_row: 8,
            receives: 1,
            limits: &[],
            failures: 0,
            upgrade: true,
        };
        let overtaken = |hold_urgent| match search(&set, None, hold_urgent) {
            Ok(totals) => totals.overtaken,
            Err(found) => panic!("{} {:?}", found.problem, found.steps),
        };
        assert_eq!((overtaken(false), overtaken(true)), (0, 10));
    }
}
