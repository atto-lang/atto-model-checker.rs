//! Every schedule of a small supervision tree: failures, restarts, escalation
//! and shutdown.
//!
//! The rules are those of chapters 13 and 18 in atto-spec. The checks do not
//! trust the model's own bookkeeping: they use facts kept only for them (who
//! was told to stop, which failure was charged, when a restart began). Each
//! `Broken` value breaks one rule, and a test requires the checks to notice.
use std::collections::{HashMap, VecDeque};
use std::fmt::Write;

const MAX_STATES: usize = 4_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Strategy {
    One,
    All,
    Rest,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Permanent,
    Transient,
    Temporary,
}

/// A supervisor if it has a strategy, otherwise an actor.
struct Node {
    name: &'static str,
    parent: usize,
    mode: Mode,
    policy: Option<(Strategy, u8)>,
}

const fn actor(name: &'static str, parent: usize, mode: Mode) -> Node {
    Node {
        name,
        parent,
        mode,
        policy: None,
    }
}

const fn supervisor(name: &'static str, parent: usize, strategy: Strategy, budget: u8) -> Node {
    Node {
        name,
        parent,
        mode: Mode::Permanent,
        policy: Some((strategy, budget)),
    }
}

const ROOT: usize = 0;
const NONE: usize = usize::MAX;

/// What one search covers. Node 0 is the root. Siblings are in registration order.
struct Setting {
    name: &'static str,
    tree: &'static [Node],
    /// Length of every restart window, in clock steps. 0: the clock stands still.
    window: u8,
    failures: u8,
    exits: u8,
    repeats: u8,
    shutdown: bool,
}

use Mode::{Permanent, Temporary, Transient};
use Strategy::{All, One, Rest};

const FLAT: [Setting; 3] = [
    flat(
        "one_for_one",
        &[
            supervisor("root", NONE, One, 1),
            actor("a", 0, Permanent),
            actor("b", 0, Transient),
            actor("c", 0, Temporary),
        ],
    ),
    flat(
        "one_for_all",
        &[
            supervisor("root", NONE, All, 1),
            actor("a", 0, Permanent),
            actor("b", 0, Transient),
            actor("c", 0, Temporary),
        ],
    ),
    flat(
        "rest_for_one",
        &[
            supervisor("root", NONE, Rest, 1),
            actor("a", 0, Permanent),
            actor("b", 0, Transient),
            actor("c", 0, Permanent),
        ],
    ),
];

const fn flat(name: &'static str, tree: &'static [Node]) -> Setting {
    Setting {
        name,
        tree,
        window: 2,
        failures: 2,
        exits: 1,
        repeats: 1,
        shutdown: true,
    }
}

const NESTED: [Setting; 3] = [
    nested(
        "nested, one_for_one over rest_for_one",
        &[
            supervisor("root", NONE, One, 1),
            supervisor("inner", 0, Rest, 1),
            actor("a", 1, Permanent),
            actor("b", 1, Permanent),
            actor("c", 0, Permanent),
        ],
    ),
    nested(
        "nested, one_for_all over one_for_one",
        &[
            supervisor("root", NONE, All, 1),
            actor("c", 0, Permanent),
            supervisor("inner", 0, One, 1),
            actor("a", 2, Permanent),
            actor("b", 2, Transient),
        ],
    ),
    nested(
        "nested, rest_for_one over one_for_all",
        &[
            supervisor("root", NONE, Rest, 1),
            supervisor("inner", 0, All, 1),
            actor("a", 1, Permanent),
            actor("b", 1, Temporary),
            actor("c", 0, Permanent),
        ],
    ),
];

const fn nested(name: &'static str, tree: &'static [Node]) -> Setting {
    Setting {
        name,
        tree,
        window: 2,
        failures: 4,
        exits: 0,
        repeats: 0,
        shutdown: true,
    }
}

fn settings() -> impl Iterator<Item = &'static Setting> {
    FLAT.iter().chain(&NESTED)
}

/// One rule, broken on purpose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Broken {
    RestartBeforeCleanup,
    StaleNoticeCounts,
    BudgetIgnored,
    BudgetOffByOne,
    WindowTooShort,
    RestartForgetsRest,
    StopKeepsRestart,
    FenceOnlyDirect,
    StopForwards,
    StartBackwards,
    StopLeavesChildren,
    SpanTooWide,
    TemporaryRestarts,
    NormalExitRestarts,
    UnreadExitRestarts,
    NoticeLostWhileBusy,
    EscalationSilent,
}

/// Each broken rule, and the setting that must notice it.
const BROKEN: &[(&str, Broken, &Setting)] = &[
    (
        "restart-before-cleanup",
        Broken::RestartBeforeCleanup,
        &FLAT[1],
    ),
    ("stale-notice-counts", Broken::StaleNoticeCounts, &FLAT[0]),
    ("budget-ignored", Broken::BudgetIgnored, &FLAT[0]),
    ("budget-off-by-one", Broken::BudgetOffByOne, &FLAT[0]),
    ("window-too-short", Broken::WindowTooShort, &FLAT[0]),
    (
        "restart-forgets-rest",
        Broken::RestartForgetsRest,
        &NESTED[0],
    ),
    ("stop-keeps-restart", Broken::StopKeepsRestart, &NESTED[0]),
    ("fence-only-direct", Broken::FenceOnlyDirect, &NESTED[0]),
    ("stop-forwards", Broken::StopForwards, &FLAT[1]),
    ("start-backwards", Broken::StartBackwards, &FLAT[1]),
    (
        "stop-leaves-children",
        Broken::StopLeavesChildren,
        &NESTED[1],
    ),
    ("span-too-wide", Broken::SpanTooWide, &FLAT[2]),
    ("temporary-restarts", Broken::TemporaryRestarts, &FLAT[0]),
    ("normal-exit-restarts", Broken::NormalExitRestarts, &FLAT[0]),
    ("unread-exit-restarts", Broken::UnreadExitRestarts, &FLAT[1]),
    (
        "notice-lost-while-busy",
        Broken::NoticeLostWhileBusy,
        &FLAT[0],
    ),
    ("escalation-silent", Broken::EscalationSilent, &NESTED[0]),
];

/// A set of nodes, one bit each.
type Set = u8;

const fn bit(i: usize) -> Set {
    1 << i
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum End {
    Failed,
    Normal,
    /// Told to by its supervisor, which needs no notice.
    Stopped,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Phase {
    /// Not running, and its memory is released.
    Down,
    Up,
    /// An actor that ended and has not finished its cleanup.
    Cleaning(End),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Job {
    Idle,
    Start(Set),
    /// Stop these, then start those.
    Replace {
        stop: Set,
        start: Set,
        failed: u8,
    },
    /// Stop every child, then end.
    Close(End),
}

/// How many charges have each age: four bits per age, the newest lowest.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct Ages(u16);

impl Ages {
    fn add(&mut self) {
        self.0 += 1;
    }

    fn count(self) -> usize {
        (0..4).map(|age| (self.0 >> (4 * age) & 15) as usize).sum()
    }

    /// The clock moves, and what is now as old as the window is dropped.
    fn age(&mut self, window: u8) {
        self.0 = (self.0 << 4) & ((1u32 << (4 * window)) - 1) as u16;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Member {
    phase: Phase,
    incarnation: u8,
    /// Ended and not to be replaced by this incarnation of its supervisor.
    finished: bool,
    job: Job,
    /// Ages of the charges that still count.
    charges: Ages,
    /// Incarnation of its supervisor when it last started.
    owner: u8,
    /// How it last ended.
    last: Option<End>,
    // Kept for the checks only.
    /// Told to stop, or giving up.
    ending: bool,
    /// Incarnation whose failure was last charged. 0: none.
    charged: u8,
    /// Ages of the restarts that really began.
    began: Ages,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Notice {
    child: u8,
    incarnation: u8,
    failed: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    nodes: Vec<Member>,
    /// Sorted, because a supervisor may take its notices in any order.
    notices: Vec<Notice>,
    failures: u8,
    exits: u8,
    repeats: u8,
    shutdown: bool,
}

#[derive(Clone, Copy, Debug)]
enum Step {
    // The supervisors and the cleanup.
    Cleaned(usize),
    Work(usize),
    Take(usize),
    // The world outside.
    Fail(usize),
    Exit(usize),
    Repeat(usize),
    Clock,
    Shutdown,
}

#[derive(Debug)]
pub struct Found {
    pub problem: String,
    pub steps: Vec<String>,
}

#[derive(Debug)]
struct Totals {
    states: usize,
    /// The most times that one actor started.
    starts: u8,
}

struct Search<'a> {
    set: &'a Setting,
    broken: Option<Broken>,
}

impl Search<'_> {
    fn is(&self, rule: Broken) -> bool {
        self.broken == Some(rule)
    }

    fn name(&self, i: usize) -> &'static str {
        self.set.tree[i].name
    }

    fn children(&self, i: usize) -> impl DoubleEndedIterator<Item = usize> + '_ {
        (0..self.set.tree.len()).filter(move |c| self.set.tree[*c].parent == i)
    }

    fn all_children(&self, i: usize) -> Set {
        self.children(i).fold(0, |set, c| set | bit(c))
    }

    /// Up, and for a supervisor: all its children were started.
    fn ready(&self, s: &State, i: usize) -> bool {
        s.nodes[i].phase == Phase::Up && !matches!(s.nodes[i].job, Job::Start(_))
    }

    fn start(&self, s: &mut State, i: usize) -> Result<(), String> {
        let name = self.name(i);
        let parent = self.set.tree[i].parent;
        // Checks.
        if s.nodes[i].phase != Phase::Down {
            return Err(format!(
                "{name} started before its old incarnation was cleaned up"
            ));
        }
        let mut above = parent;
        while above != NONE {
            if s.nodes[above].phase != Phase::Up || s.nodes[above].ending {
                return Err(format!(
                    "{name} started although {} is stopping",
                    self.name(above)
                ));
            }
            above = self.set.tree[above].parent;
        }
        if parent != NONE {
            let owner = s.nodes[parent].incarnation;
            if s.nodes[i].incarnation > 0 && s.nodes[i].owner == owner {
                match (self.set.tree[i].mode, s.nodes[i].last) {
                    (Temporary, _) => return Err(format!("{name} is temporary and restarted")),
                    (Transient, Some(End::Normal)) => {
                        return Err(format!("{name} ended normally and restarted"))
                    }
                    _ => {}
                }
            }
            let waits = |c: usize| {
                let n = &s.nodes[c];
                n.phase == Phase::Down
                    && !n.finished
                    && !s.notices.iter().any(|m| m.child as usize == c)
            };
            if let Some(c) = self
                .children(parent)
                .take_while(|c| *c < i)
                .find(|c| waits(*c))
            {
                return Err(format!("{name} started before {}", self.name(c)));
            }
            s.nodes[i].owner = owner;
        }
        let all = self.all_children(i);
        let n = &mut s.nodes[i];
        n.phase = Phase::Up;
        n.incarnation += 1;
        n.finished = false;
        n.ending = false;
        n.charges = Ages::default();
        n.began = Ages::default();
        n.job = if all == 0 { Job::Idle } else { Job::Start(all) };
        for c in self.children(i) {
            s.nodes[c].finished = false;
        }
        Ok(())
    }

    /// A supervisor tells one running child to stop.
    fn stop(&self, s: &mut State, i: usize) -> Result<(), String> {
        let parent = self.set.tree[i].parent;
        if parent != NONE {
            let (strategy, _) = self.set.tree[parent].policy.expect("a supervisor");
            let allowed = match s.nodes[parent].job {
                Job::Close(_) => true,
                Job::Replace { failed, .. } => {
                    strategy == All || strategy == Rest && i > failed as usize
                }
                _ => false,
            };
            if !allowed {
                return Err(format!(
                    "{} was stopped for a failure outside its span",
                    self.name(i)
                ));
            }
            let later = self
                .children(parent)
                .find(|c| *c > i && s.nodes[*c].phase != Phase::Down);
            if let Some(c) = later {
                return Err(format!(
                    "{} was stopped before {}",
                    self.name(i),
                    self.name(c)
                ));
            }
        }
        s.nodes[i].ending = true;
        if self.set.tree[i].policy.is_none() {
            s.nodes[i].phase = Phase::Cleaning(End::Stopped);
            return Ok(());
        }
        let busy = matches!(s.nodes[i].job, Job::Replace { .. } | Job::Start(_));
        if !(busy && self.is(Broken::StopKeepsRestart)) {
            s.nodes[i].job = Job::Close(End::Stopped);
        }
        Ok(())
    }

    /// The node is gone. Its supervisor hears of it unless it asked for this.
    fn down(&self, s: &mut State, i: usize, end: End) -> Result<(), String> {
        if let Some(c) = self.children(i).find(|c| s.nodes[*c].phase != Phase::Down) {
            return Err(format!(
                "{} ended and left {} behind",
                self.name(i),
                self.name(c)
            ));
        }
        s.nodes[i].phase = Phase::Down;
        s.nodes[i].job = Job::Idle;
        s.nodes[i].last = Some(end);
        s.notices
            .retain(|m| self.set.tree[m.child as usize].parent != i);
        let silent = self.is(Broken::EscalationSilent) && self.set.tree[i].policy.is_some();
        if end != End::Stopped && i != ROOT && !silent {
            let incarnation = s.nodes[i].incarnation;
            s.notices.push(Notice {
                child: i as u8,
                incarnation,
                failed: end == End::Failed,
            });
            s.notices.sort_unstable();
        }
        Ok(())
    }

    /// A supervisor above is ending, so this one starts nothing and waits its turn.
    fn fenced(&self, s: &State, i: usize) -> bool {
        let mut above = self.set.tree[i].parent;
        while above != NONE && !self.is(Broken::FenceOnlyDirect) {
            if matches!(s.nodes[above].job, Job::Close(_)) {
                return true;
            }
            above = self.set.tree[above].parent;
        }
        false
    }

    /// The next thing this supervisor can do for its job, if anything.
    fn work(&self, s: &State, i: usize) -> Option<State> {
        self.try_work(s, i).map(|r| r.unwrap_or_else(|_| s.clone()))
    }

    fn try_work(&self, s: &State, i: usize) -> Option<Result<State, String>> {
        if self.fenced(s, i) && !matches!(s.nodes[i].job, Job::Close(_)) {
            return None;
        }
        let mut t = s.clone();
        let done = |r: Result<(), String>, t: State| Some(r.map(|()| t));
        match s.nodes[i].job {
            Job::Idle => None,
            Job::Start(set) => {
                // Each child waits until the one before it is ready, or has failed.
                let opening = self
                    .children(i)
                    .any(|c| s.nodes[c].phase == Phase::Up && !self.ready(s, c));
                if opening {
                    return None;
                }
                let mut left = self.children(i).filter(|c| set & bit(*c) != 0);
                let next = if self.is(Broken::StartBackwards) {
                    left.next_back()
                } else {
                    left.next()
                };
                match next {
                    None => {
                        t.nodes[i].job = Job::Idle;
                        done(Ok(()), t)
                    }
                    Some(c) => {
                        t.nodes[i].job = Job::Start(set & !bit(c));
                        let r = self.start(&mut t, c);
                        done(r, t)
                    }
                }
            }
            Job::Replace { stop, start, .. } => match self.stop_next(s, i, stop) {
                Next::Stop(c) => {
                    let r = self.stop(&mut t, c);
                    done(r, t)
                }
                Next::Wait if !self.is(Broken::RestartBeforeCleanup) => None,
                _ => {
                    // A child may have ended normally in the meantime. Its notice
                    // may still be unread, so look at the child itself.
                    let mut left = start;
                    for c in self.children(i).filter(|c| start & bit(*c) != 0) {
                        let n = &mut t.nodes[c];
                        let normal =
                            n.last == Some(End::Normal) && n.owner == s.nodes[i].incarnation;
                        if normal
                            && self.set.tree[c].mode == Transient
                            && !self.is(Broken::UnreadExitRestarts)
                            && !self.is(Broken::NormalExitRestarts)
                        {
                            n.finished = true;
                            left &= !bit(c);
                        }
                    }
                    t.nodes[i].job = Job::Start(left);
                    done(Ok(()), t)
                }
            },
            Job::Close(end) => match self.stop_next(s, i, self.all_children(i)) {
                Next::Stop(_) if self.is(Broken::StopLeavesChildren) => {
                    let r = self.down(&mut t, i, end);
                    done(r, t)
                }
                Next::Stop(c) => {
                    let r = self.stop(&mut t, c);
                    done(r, t)
                }
                Next::Wait => None,
                Next::Done => {
                    let r = self.down(&mut t, i, end);
                    done(r, t)
                }
            },
        }
    }

    fn stop_next(&self, s: &State, i: usize, set: Set) -> Next {
        let mut left = self
            .children(i)
            .filter(|c| set & bit(*c) != 0 && s.nodes[*c].phase != Phase::Down);
        let next = if self.is(Broken::StopForwards) {
            left.next()
        } else {
            left.next_back()
        };
        match next {
            None => Next::Done,
            Some(c)
                if s.nodes[c].phase == Phase::Up && !matches!(s.nodes[c].job, Job::Close(_)) =>
            {
                Next::Stop(c)
            }
            Some(_) => Next::Wait,
        }
    }

    /// A supervisor takes one notice from its CONTROL lane.
    fn take(&self, s: &mut State, at: usize) -> Result<(), String> {
        let notice = s.notices.remove(at);
        let c = notice.child as usize;
        let p = self.set.tree[c].parent;
        let (strategy, budget) = self.set.tree[p].policy.expect("a supervisor");
        // Children that the running job has not started yet.
        let left = if let Job::Start(set) = s.nodes[p].job {
            set
        } else {
            0
        };
        let stale = s.nodes[c].incarnation != notice.incarnation
            || s.nodes[c].phase != Phase::Down
            || s.nodes[c].finished
            || left & bit(c) != 0;
        if stale && !self.is(Broken::StaleNoticeCounts) {
            return Ok(());
        }
        let replace = match self.set.tree[c].mode {
            Permanent => true,
            Transient => notice.failed || self.is(Broken::NormalExitRestarts),
            Temporary => self.is(Broken::TemporaryRestarts),
        };
        if !replace {
            s.nodes[c].finished = true;
            return Ok(());
        }
        // Checks: an ended child of this incarnation, charged for the first time.
        if s.nodes[c].owner != s.nodes[p].incarnation {
            return Err(format!(
                "{} was charged for a child of its old incarnation",
                self.name(p)
            ));
        }
        if s.nodes[c].charged >= notice.incarnation {
            return Err(format!("one failure of {} was charged twice", self.name(c)));
        }
        s.nodes[c].charged = notice.incarnation;

        let limit = match self.broken {
            Some(Broken::BudgetIgnored) => usize::MAX,
            Some(Broken::BudgetOffByOne) => budget as usize + 1,
            _ => budget as usize,
        };
        if s.nodes[p].charges.count() >= limit {
            s.nodes[p].job = Job::Close(End::Failed);
            s.nodes[p].ending = true;
            return Ok(());
        }
        s.nodes[p].charges.add();
        s.nodes[p].began.add();
        if s.nodes[p].began.count() > budget as usize {
            return Err(format!(
                "{} began more restarts than its budget allows",
                self.name(p)
            ));
        }
        let from = if self.is(Broken::SpanTooWide) { 0 } else { c };
        let span = match strategy {
            One => bit(c),
            All => self.all_children(p),
            Rest => self
                .children(p)
                .filter(|x| *x >= from)
                .fold(0, |set, x| set | bit(x)),
        };
        let mut start = if self.is(Broken::RestartForgetsRest) {
            0
        } else {
            left
        };
        for x in self.children(p).filter(|x| span & bit(*x) != 0) {
            if self.set.tree[x].mode == Temporary && !(x == c && self.is(Broken::TemporaryRestarts))
            {
                // Not started yet: this supervisor still owes it its first start.
                if left & bit(x) == 0 {
                    s.nodes[x].finished = true;
                }
            } else if !s.nodes[x].finished {
                start |= bit(x);
            }
        }
        s.nodes[p].job = Job::Replace {
            stop: span,
            start,
            failed: c as u8,
        };
        Ok(())
    }

    fn may_take(&self, s: &State, at: usize) -> bool {
        let p = self.set.tree[s.notices[at].child as usize].parent;
        s.nodes[p].phase == Phase::Up
            && !self.fenced(s, p)
            && matches!(s.nodes[p].job, Job::Idle | Job::Start(_))
    }

    /// Steps of the supervisors and of cleanup. They always happen in the end.
    fn own_steps(&self, s: &State) -> Vec<Step> {
        let nodes = 0..s.nodes.len();
        let cleaned = nodes
            .clone()
            .filter(|i| matches!(s.nodes[*i].phase, Phase::Cleaning(_)));
        let work = nodes.filter(|i| s.nodes[*i].phase == Phase::Up && self.work(s, *i).is_some());
        let take = (0..s.notices.len()).filter(|at| self.may_take(s, *at));
        cleaned
            .map(Step::Cleaned)
            .chain(work.map(Step::Work))
            .chain(take.map(Step::Take))
            .collect()
    }

    /// Steps that nothing requires to happen.
    fn outside_steps(&self, s: &State) -> Vec<Step> {
        let mut steps = vec![];
        for i in 0..s.nodes.len() {
            if s.nodes[i].phase == Phase::Up && self.set.tree[i].policy.is_none() {
                if s.failures > 0 {
                    steps.push(Step::Fail(i));
                }
                if s.exits > 0 {
                    steps.push(Step::Exit(i));
                }
            }
        }
        if s.repeats > 0 {
            steps.extend((0..s.notices.len()).map(Step::Repeat));
        }
        if s.nodes
            .iter()
            .any(|n| n.charges.count() + n.began.count() > 0)
            && self.set.window > 0
        {
            steps.push(Step::Clock);
        }
        if s.shutdown && s.nodes[ROOT].phase == Phase::Up {
            steps.push(Step::Shutdown);
        }
        steps
    }

    fn apply(&self, s: &State, step: Step) -> Result<State, String> {
        let mut t = s.clone();
        match step {
            Step::Work(i) => return self.try_work(s, i).expect("a step that is possible"),
            Step::Take(at) => self.take(&mut t, at)?,
            Step::Cleaned(i) => {
                let Phase::Cleaning(end) = s.nodes[i].phase else {
                    unreachable!()
                };
                self.down(&mut t, i, end)?;
                let p = self.set.tree[i].parent;
                if self.is(Broken::NoticeLostWhileBusy) && t.nodes[p].job != Job::Idle {
                    t.notices.retain(|m| m.child as usize != i);
                }
            }
            Step::Fail(i) => {
                t.failures -= 1;
                t.nodes[i].phase = Phase::Cleaning(End::Failed);
            }
            Step::Exit(i) => {
                t.exits -= 1;
                t.nodes[i].phase = Phase::Cleaning(End::Normal);
            }
            Step::Repeat(at) => {
                t.repeats -= 1;
                t.notices.insert(at, s.notices[at]);
            }
            Step::Clock => {
                let window = self.set.window;
                let counted = if self.is(Broken::WindowTooShort) {
                    window - 1
                } else {
                    window
                };
                for n in &mut t.nodes {
                    n.charges.age(counted);
                    n.began.age(window);
                }
            }
            Step::Shutdown => {
                t.shutdown = false;
                self.stop(&mut t, ROOT)?;
            }
        }
        Ok(t)
    }

    /// With no step left, every child must run or be done for good.
    fn unsettled(&self, s: &State) -> Option<String> {
        for (i, n) in s.nodes.iter().enumerate() {
            if n.phase == Phase::Up && n.ending {
                return Some(format!("stuck: {} should end and runs on", self.name(i)));
            }
            let p = self.set.tree[i].parent;
            if p != NONE && s.nodes[p].phase == Phase::Up && n.phase != Phase::Up && !n.finished {
                return Some(format!(
                    "stuck: {} is down and nobody will restart it",
                    self.name(i)
                ));
            }
            if p != NONE && s.nodes[p].phase != Phase::Up && n.phase != Phase::Down {
                return Some(format!("stuck: {} runs without a supervisor", self.name(i)));
            }
        }
        None
    }

    fn first(&self) -> State {
        let node = Member {
            phase: Phase::Down,
            incarnation: 0,
            finished: false,
            job: Job::Idle,
            charges: Ages::default(),
            ending: false,
            owner: 0,
            charged: 0,
            last: None,
            began: Ages::default(),
        };
        let mut s = State {
            nodes: vec![node; self.set.tree.len()],
            notices: vec![],
            failures: self.set.failures,
            exits: self.set.exits,
            repeats: self.set.repeats,
            shutdown: self.set.shutdown,
        };
        self.start(&mut s, ROOT).expect("the root starts");
        s
    }

    /// Breadth first, so the steps of a finding are as few as possible.
    fn run(&self) -> Result<Result<Totals, Found>, String> {
        let first = self.first();
        let mut seen: HashMap<State, usize> = HashMap::from([(first.clone(), 0)]);
        let mut from: Vec<(usize, Option<Step>)> = vec![(0, None)];
        let mut queue = VecDeque::from([(first, 0)]);
        // Own steps only: from each state, and how many lead into it.
        let mut onward: Vec<Vec<u32>> = vec![];
        let mut into: Vec<u32> = vec![0];
        let mut starts = 0;
        while let Some((state, at)) = queue.pop_front() {
            for (i, n) in state.nodes.iter().enumerate() {
                if self.set.tree[i].policy.is_none() {
                    starts = starts.max(n.incarnation);
                }
            }
            let own = self.own_steps(&state);
            if own.is_empty() {
                if let Some(problem) = self.unsettled(&state) {
                    return Ok(Err(Found {
                        problem,
                        steps: self.path(&from, at, None),
                    }));
                }
            }
            let count = own.len();
            let mut next_own = Vec::with_capacity(count);
            for (k, step) in own
                .into_iter()
                .chain(self.outside_steps(&state))
                .enumerate()
            {
                let next = match self.apply(&state, step) {
                    Ok(next) => next,
                    Err(problem) => {
                        return Ok(Err(Found {
                            problem,
                            steps: self.path(&from, at, Some(step)),
                        }))
                    }
                };
                let id = match seen.get(&next) {
                    Some(id) => *id,
                    None => {
                        let id = from.len();
                        if id >= MAX_STATES {
                            return Err(format!("unfinished after {MAX_STATES} states"));
                        }
                        from.push((at, Some(step)));
                        into.push(0);
                        seen.insert(next.clone(), id);
                        queue.push_back((next, id));
                        id
                    }
                };
                if k < count {
                    into[id] += 1;
                    next_own.push(id as u32);
                }
            }
            onward.push(next_own);
        }
        if let Some(at) = endless(&onward, into) {
            let problem = "the supervisors can go on forever with no new failure".into();
            return Ok(Err(Found {
                problem,
                steps: self.path(&from, at, None),
            }));
        }
        Ok(Ok(Totals {
            states: from.len(),
            starts,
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
        // Replayed, to name what each step did.
        let mut state = self.first();
        let mut out = Vec::new();
        for step in steps {
            let next = self.apply(&state, step);
            out.push(self.describe(&state, step, next.as_ref().ok()));
            match next {
                Ok(next) => state = next,
                Err(_) => break,
            }
        }
        out
    }

    fn describe(&self, s: &State, step: Step, next: Option<&State>) -> String {
        match step {
            Step::Cleaned(i) => format!("{} is cleaned up", self.name(i)),
            Step::Fail(i) => format!("{} fails", self.name(i)),
            Step::Exit(i) => format!("{} ends normally", self.name(i)),
            Step::Clock => "the clock moves".into(),
            Step::Shutdown => "shutdown begins".into(),
            Step::Repeat(at) => {
                format!(
                    "the notice about {} arrives twice",
                    self.name(s.notices[at].child as usize)
                )
            }
            Step::Take(at) => {
                let c = s.notices[at].child as usize;
                let p = self.set.tree[c].parent;
                let action = match next.map(|n| n.nodes[p].job) {
                    Some(Job::Replace { .. }) => "restarts for it",
                    Some(Job::Close(_)) => "gives up: its budget is spent",
                    Some(_) => "does nothing for it",
                    None => "acts on it",
                };
                format!(
                    "{} reads the notice about {} and {action}",
                    self.name(p),
                    self.name(c)
                )
            }
            Step::Work(i) if next.is_none() => {
                format!(
                    "{} takes its next step, which breaks the rule",
                    self.name(i)
                )
            }
            Step::Work(i) => {
                let changed = next.and_then(|n| {
                    self.children(i).find_map(|c| {
                        if n.nodes[c].incarnation != s.nodes[c].incarnation {
                            Some(format!("starts {}", self.name(c)))
                        } else if n.nodes[c].ending && !s.nodes[c].ending {
                            Some(format!("stops {}", self.name(c)))
                        } else {
                            None
                        }
                    })
                });
                let ended = next.is_some_and(|n| n.nodes[i].phase == Phase::Down);
                let what = changed.unwrap_or_else(|| {
                    if ended {
                        "has ended".into()
                    } else {
                        "goes on to its next task".into()
                    }
                });
                format!("{} {what}", self.name(i))
            }
        }
    }
}

enum Next {
    Stop(usize),
    Wait,
    Done,
}

/// A state on, or after, a cycle. Removes states that nothing leads into.
fn endless(onward: &[Vec<u32>], mut into: Vec<u32>) -> Option<usize> {
    let mut free: Vec<usize> = (0..into.len()).filter(|i| into[*i] == 0).collect();
    while let Some(i) = free.pop() {
        for &next in &onward[i] {
            into[next as usize] -= 1;
            if into[next as usize] == 0 {
                free.push(next as usize);
            }
        }
    }
    into.iter().position(|n| *n > 0)
}

/// Restart numbers that every supervisor of a chain uses. Times in ms.
pub struct Limits {
    pub budget: u64,
    pub window: u64,
    pub backoff: u64,
    /// Each supervisor's window is this many times as long as the one below.
    pub growth: u64,
}

/// The starting numbers of chapter 18.
pub const DEFAULT: Limits = Limits {
    budget: 3,
    window: 10_000,
    backoff: 10,
    growth: 4,
};

/// How long an actor that always fails after `run` ms takes to bring down `levels`
/// nested supervisors, or the level (1 is the lowest) that restarts it forever.
///
/// Replays each charge. Every new supervisor begins with a full budget and the
/// first backoff, and a restart itself takes no time.
pub fn crash_loop(limits: &Limits, levels: u32, run: u64) -> Result<u64, u32> {
    let mut child = run;
    for level in 1..=levels {
        let window = limits.window * limits.growth.pow(level - 1);
        let (mut now, mut backoff) = (child, limits.backoff);
        let mut charges: Vec<u64> = vec![];
        loop {
            charges.retain(|t| now - t < window);
            if charges.len() as u64 >= limits.budget {
                break;
            }
            // The backoff only grows, so from here on the charges expire in time.
            if backoff >= window {
                return Err(level);
            }
            charges.push(now);
            now += backoff + child;
            backoff *= 2;
        }
        child = now;
    }
    Ok(child)
}

fn crash_loops(limits: &Limits) -> String {
    let mut out = format!(
        "{} restarts in {} ms, backoff from {} ms, {}:\n",
        limits.budget,
        limits.window,
        limits.backoff,
        match limits.growth {
            1 => "the same window at every level".into(),
            n => format!("each window {n} times the one below"),
        }
    );
    for levels in 1..=6 {
        let ends = |run| crash_loop(limits, levels, run).is_ok();
        if !ends(0) {
            writeln!(
                out,
                "  {levels} nested: never stopped, even if the actor fails at once"
            )
            .unwrap();
            continue;
        }
        let (mut low, mut high) = (0, limits.window);
        while high - low > 1 {
            let middle = (low + high) / 2;
            if ends(middle) {
                low = middle
            } else {
                high = middle
            }
        }
        writeln!(
            out,
            "  {levels} nested: stopped only if the actor fails within {low} ms"
        )
        .unwrap();
    }
    out
}

/// The report, and whether a rule was broken.
pub fn report(args: &[String]) -> Result<(String, bool), String> {
    let chosen: Vec<(&Setting, Option<Broken>)> = match args {
        [] => settings().map(|set| (set, None)).collect(),
        [name] if name == "crash-loops" => {
            let same = Limits {
                growth: 1,
                ..DEFAULT
            };
            return Ok((crash_loops(&DEFAULT) + &crash_loops(&same), false));
        }
        [name] => {
            let found = BROKEN.iter().find(|b| b.0 == name).ok_or_else(|| {
                let names: Vec<&str> = BROKEN.iter().map(|b| b.0).collect();
                format!(
                    "unknown rule to break; use crash-loops or one of: {}",
                    names.join(", ")
                )
            })?;
            vec![(found.2, Some(found.1))]
        }
        _ => return Err("expected at most one rule to break".into()),
    };
    let mut out = String::new();
    for (set, broken) in chosen {
        match (Search { set, broken }).run()? {
            Ok(t) => writeln!(
                out,
                "holds: {} ({} states; an actor started at most {} times)",
                set.name, t.states, t.starts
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

    fn search(set: &Setting, broken: Option<Broken>) -> Result<Totals, Found> {
        Search { set, broken }.run().expect("a finished search")
    }

    #[test]
    fn rules_hold_in_every_setting() {
        std::thread::scope(|scope| {
            for set in settings() {
                scope.spawn(move || match search(set, None) {
                    Ok(t) => println!("{}: {} states, {} starts", set.name, t.states, t.starts),
                    Err(f) => panic!("{}: {} {:#?}", set.name, f.problem, f.steps),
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
                        let Err(found) = search(set, Some(*broken)) else {
                            panic!("{name} went unnoticed");
                        };
                        println!("{name}: {} {:#?}", found.problem, found.steps);
                    }
                });
            }
        });
    }

    #[test]
    fn a_cycle_is_endless() {
        assert_eq!(endless(&[vec![1, 2], vec![2], vec![]], vec![0, 1, 2]), None);
        assert!(endless(&[vec![1], vec![2], vec![1]], vec![0, 2, 1]).is_some());
    }

    /// Each level multiplies: a new supervisor begins with a full budget.
    #[test]
    fn nesting_multiplies_the_starts() {
        const TREE: &[Node] = &[
            supervisor("root", NONE, One, 1),
            supervisor("middle", 0, One, 1),
            supervisor("inner", 1, One, 1),
            actor("a", 2, Permanent),
        ];
        let set = Setting {
            name: "chain",
            tree: TREE,
            window: 0,
            failures: 9,
            exits: 0,
            repeats: 0,
            shutdown: false,
        };
        assert_eq!(search(&set, None).unwrap().starts, 8);
    }

    #[test]
    fn crash_loops_follow_the_formula() {
        for budget in 1..=4u64 {
            for window in [50, 1_000, 10_000] {
                for (backoff, growth) in [(1, 1), (10, 1), (1, budget + 1), (10, budget + 1)] {
                    let limits = Limits {
                        budget,
                        window,
                        backoff,
                        growth,
                    };
                    let waits = backoff * ((1 << budget) - 1);
                    for levels in 1..=5u32 {
                        for run in [0, 1, 3, 10, 28, 29, 184, 185, 809, 810, 3_309, 3_310] {
                            let fast = (budget + 1).pow(levels - 1) * (budget * run + waits)
                                < window * growth.pow(levels - 1);
                            assert_eq!(crash_loop(&limits, levels, run).is_ok(), fast);
                        }
                    }
                }
            }
        }
    }
}
