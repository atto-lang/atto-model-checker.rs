//! What one step of a model does.
//!
//! A receive, a hook and a task are each a frame. Only one frame of an actor runs
//! at a time, until it awaits or ends.
use super::{Await, Expr, Interrupt, Model, Op, Part, Place, Target, Waits};

pub(super) const MAX_INTERNAL: usize = 10_000;
/// The number of the first text that a run puts together.
const JOINED: i64 = 1 << 40;
/// Actors that one run may have.
const MAX_ACTORS: usize = 64;
/// Stand for the printed text and the set of actors among what a step touches.
const PRINTED: usize = usize::MAX;
const SPAWNED: usize = usize::MAX - 1;

pub(super) type Mail = Vec<i64>;

#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub(super) struct Values {
    pub vars: Vec<i64>,
    pub lists: Vec<Vec<i64>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Role {
    Receive,
    Task,
    Start,
    Stop,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Outcome {
    Value(Mail),
    Thrown(Mail),
    Panicked,
    Cancelled,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Settled {
    id: u32,
    parent: u32,
    scope: u32,
    outcome: Outcome,
}

impl Settled {
    fn failed(&self) -> bool {
        matches!(self.outcome, Outcome::Thrown(_) | Outcome::Panicked)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Wait {
    Nothing,
    Ready(usize),
    Done(usize),
    Drain,
    Join(u32),
    /// Until the tasks of this scope of the frame have ended.
    Tasks(u32),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Frame {
    id: u32,
    role: Role,
    parent: Option<u32>,
    /// Which scope of the parent it belongs to.
    scope: u32,
    pc: usize,
    wait: Wait,
    /// What a cancellation does while the frame waits.
    interrupt: Interrupt,
    cancelled: bool,
    /// It has returned this and waits for its tasks.
    closing: Option<Outcome>,
    /// Where a fault goes, and the local that is told which one it was.
    handler: Option<(usize, usize)>,
    locals: Vec<i64>,
    lists: Vec<Vec<i64>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Phase {
    Starting,
    Open,
    /// A receive or hook threw. The other frames run their cleanup.
    Unwinding {
        hook: bool,
    },
    /// It failed too often, if all of that was within the time of the limit.
    Deciding,
    Stopping,
    Ended,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Actor {
    pub def: usize,
    phase: Phase,
    /// It takes no more mail.
    sealed: bool,
    /// Its start hook has succeeded once.
    pub ready: bool,
    args: Mail,
    /// The actor that started it, until that one has ended. `main` is none.
    parent: Option<usize>,
    live: Values,
    pub committed: Values,
    running: Option<Frame>,
    frames: Vec<Frame>,
    /// Tasks that ended and whose result nobody has taken.
    settled: Vec<Settled>,
    /// Counted only if the model limits it.
    failures: u32,
    inbox: Vec<Mail>,
    staged: Vec<(usize, Mail)>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct State {
    pub actors: Vec<Actor>,
    /// Printing is not undone when a turn fails.
    pub printed: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Label {
    Start(usize),
    Resume(usize, u32),
    Cancel(usize, u32),
    Run(usize, bool),
    Finish(usize),
    Restart(usize),
    GiveUp(usize),
    /// The time for the cleanup before a restart is over.
    Expire(usize),
}

impl Label {
    fn actor(self) -> usize {
        match self {
            Label::Start(a) | Label::Resume(a, _) | Label::Cancel(a, _) | Label::Run(a, _) => a,
            Label::Finish(a) | Label::Restart(a) | Label::GiveUp(a) | Label::Expire(a) => a,
        }
    }
}

/// Why a calculation has no result. The first two are errors that can be caught.
#[derive(Clone, Copy)]
pub(super) enum Fault {
    Overflow,
    ZeroDivisor,
    Panic,
}

pub(super) struct Reads<'a> {
    pub state: &'a dyn Fn(usize, usize) -> i64,
    pub locals: &'a [i64],
    pub lists: &'a dyn Fn(Place) -> &'a [i64],
}

pub(super) fn eval(expr: &Expr, reads: &Reads) -> Result<i64, Fault> {
    Ok(match expr {
        Expr::Number(n) => *n,
        Expr::State(actor, var) => (reads.state)(*actor, *var),
        Expr::Local(slot) => reads.locals[*slot],
        Expr::Size(list) => (reads.lists)(*list).len() as i64,
        Expr::At(list, at) => {
            let at = usize::try_from(eval(at, reads)?).map_err(|_| Fault::Panic)?;
            *(reads.lists)(*list).get(at).ok_or(Fault::Panic)?
        }
        // As in Atto, the right side counts only if the left does not decide.
        Expr::Binary("&&", a, b) => (eval(a, reads)? != 0 && eval(b, reads)? != 0) as i64,
        Expr::Binary("||", a, b) => (eval(a, reads)? != 0 || eval(b, reads)? != 0) as i64,
        Expr::Binary(op, a, b) => {
            let (a, b) = (eval(a, reads)?, eval(b, reads)?);
            match *op {
                "+" => a.checked_add(b).ok_or(Fault::Overflow)?,
                "-" => a.checked_sub(b).ok_or(Fault::Overflow)?,
                "*" => a.checked_mul(b).ok_or(Fault::Overflow)?,
                "%" | "/" if b == 0 => return Err(Fault::ZeroDivisor),
                "/" => a.checked_div(b).ok_or(Fault::Overflow)?,
                "%" => a.checked_rem(b).ok_or(Fault::Overflow)?,
                "==" => (a == b) as i64,
                "!=" => (a != b) as i64,
                "<" => (a < b) as i64,
                "<=" => (a <= b) as i64,
                ">" => (a > b) as i64,
                _ => (a >= b) as i64,
            }
        }
    })
}

enum Next {
    Write(usize, i64),
    Send(usize, Mail, Option<usize>),
    Print(String),
    Stop(usize),
    SealNewest(usize),
    Spawn(usize, usize, Mail),
    Fork(usize, usize, u32),
    Await(Wait, Interrupt),
    CancelTasks(u32),
    CancelTask(u32),
    MayFail,
    End(Outcome),
    /// Runs on without any effect.
    Endless,
    /// More actors than a run may have.
    TooMany,
}

impl Model {
    /// The actor that `target` stands for.
    fn target(&self, target: &Target, actors: &[usize], reads: &Reads) -> Result<usize, Fault> {
        let Some(number) = &target.number else {
            let first = target.def.and_then(|def| self.first[def]);
            return Ok(first.expect("an actor that exists from the start"));
        };
        let at = usize::try_from(eval(number, reads)?).map_err(|_| Fault::Panic)?;
        match actors.get(at) {
            Some(def) if target.def.is_none_or(|wanted| wanted == *def) => Ok(at),
            _ => Err(Fault::Panic),
        }
    }

    fn joined(&self, parts: &[Part], reads: &Reads) -> Result<String, Fault> {
        let mut text = String::new();
        for part in parts {
            match part {
                Part::Text(t) => text += t,
                Part::Number(e) => text += &eval(e, reads)?.to_string(),
                Part::Bool(e) => {
                    text += if eval(e, reads)? != 0 {
                        "true"
                    } else {
                        "false"
                    }
                }
                Part::Word(e) => {
                    let number = eval(e, reads)?;
                    let joined = self.joined.borrow();
                    let at = number
                        .checked_sub(JOINED)
                        .and_then(|at| usize::try_from(at).ok());
                    match at.and_then(|at| joined.get(at)).or(self.texts.get(&number)) {
                        Some(t) => text += t,
                        None => text += &format!("<text {number}>"),
                    }
                }
            }
        }
        Ok(text)
    }
    /// The number of a text. Equal texts have the same one.
    fn number_of(&self, text: String) -> i64 {
        let mut joined = self.joined.borrow_mut();
        *self
            .known
            .borrow_mut()
            .entry(text)
            .or_insert_with_key(|text| {
                joined.push(text.clone());
                JOINED + joined.len() as i64 - 1
            })
    }

    /// Follows everything that only this frame can see to the next thing that has
    /// an effect. `kinds` are the definitions of all actors.
    fn advance(&self, kinds: &[usize], actor: &mut Actor, frame: &mut Frame) -> Next {
        for _ in 0..MAX_INTERNAL {
            match self.one(kinds, actor, frame) {
                Ok(None) => {}
                Ok(Some(next)) => return next,
                Err(Fault::Panic) => return Next::End(Outcome::Panicked),
                Err(fault) => match frame.handler.take() {
                    Some((pc, slot)) => {
                        frame.pc = pc;
                        frame.locals[slot] = match fault {
                            Fault::Overflow => 1,
                            _ => 2,
                        };
                    }
                    None => return Next::End(Outcome::Thrown(vec![])),
                },
            }
        }
        Next::Endless
    }
    fn one(
        &self,
        kinds: &[usize],
        actor: &mut Actor,
        frame: &mut Frame,
    ) -> Result<Option<Next>, Fault> {
        let op = &self.actors[actor.def].code[frame.pc];
        frame.pc += 1;
        let (live, locals, lists) = (&actor.live, &frame.locals, &frame.lists);
        let list = |place: Place| match place {
            Place::Local(at) => lists[at].as_slice(),
            Place::State(_, at) => live.lists[at].as_slice(),
        };
        let reads = Reads {
            state: &|_, var| live.vars[var],
            locals,
            lists: &list,
        };
        let value = |e: &Expr| eval(e, &reads);
        let all = |values: &[Expr]| values.iter().map(value).collect::<Result<Mail, Fault>>();
        let target = |t: &Target| self.target(t, kinds, &reads);
        Ok(Some(match op {
            Op::Let(slot, e) => {
                let value = value(e)?;
                frame.locals[*slot] = value;
                return Ok(None);
            }
            Op::UnlessJump(e, to) => {
                if value(e)? == 0 {
                    frame.pc = *to;
                }
                return Ok(None);
            }
            Op::Jump(to) => {
                frame.pc = *to;
                return Ok(None);
            }
            Op::Handler(to) => {
                frame.handler = *to;
                return Ok(None);
            }
            Op::List(place, change) => {
                let (at, value) = match change {
                    super::Change::New(values) => {
                        let values = all(values)?;
                        *list_mut(actor, frame, *place) = values;
                        return Ok(None);
                    }
                    super::Change::Copy(from) => {
                        let values = list(*from).to_vec();
                        *list_mut(actor, frame, *place) = values;
                        return Ok(None);
                    }
                    super::Change::Pop(slot) => {
                        let value = list_mut(actor, frame, *place).pop().ok_or(Fault::Panic)?;
                        frame.locals[*slot] = value;
                        return Ok(None);
                    }
                    super::Change::Push(e) => (None, value(e)?),
                    super::Change::Put(at, e) => (Some(value(at)?), value(e)?),
                };
                let list = list_mut(actor, frame, *place);
                match at {
                    None => list.push(value),
                    Some(at) => {
                        let at = usize::try_from(at).map_err(|_| Fault::Panic)?;
                        *list.get_mut(at).ok_or(Fault::Panic)? = value;
                    }
                }
                return Ok(None);
            }
            Op::Take(task, slots, other) => {
                let id = locals[*task];
                let found = actor.settled.iter().position(|t| i64::from(t.id) == id);
                let outcome = match found {
                    Some(at) => actor.settled.remove(at).outcome,
                    None => return Err(Fault::Panic),
                };
                let (values, slots) = match (outcome, other) {
                    (Outcome::Value(values), _) => (values, slots),
                    (Outcome::Thrown(values), Some((to, slots))) => {
                        frame.pc = *to;
                        (values, slots)
                    }
                    (Outcome::Thrown(values), None) => {
                        return Ok(Some(Next::End(Outcome::Thrown(values))));
                    }
                    // The first value says that it was cancelled, and did not fail.
                    (Outcome::Cancelled, Some((to, slots))) => {
                        frame.pc = *to;
                        let mut values = vec![0; slots.len()];
                        if let Some(first) = values.first_mut() {
                            *first = 2;
                        }
                        (values, slots)
                    }
                    (Outcome::Panicked | Outcome::Cancelled, _) => return Err(Fault::Panic),
                };
                for (slot, value) in slots.iter().zip(values) {
                    frame.locals[*slot] = value;
                }
                return Ok(None);
            }
            Op::Hear(scope, other) => {
                let (parent, scope) = (frame.id, *scope);
                let of = |t: &Settled| t.parent == parent && t.scope == scope;
                let failures = actor.settled.iter().filter(|t| of(t) && t.failed());
                let failures: Vec<Outcome> = failures.map(|t| t.outcome.clone()).collect();
                actor.settled.retain(|t| !of(t));
                if failures.contains(&Outcome::Panicked) {
                    return Err(Fault::Panic);
                }
                let Some(Outcome::Thrown(values)) = failures.into_iter().next() else {
                    return Ok(None);
                };
                let Some((to, slots)) = other else {
                    return Ok(Some(Next::End(Outcome::Thrown(values))));
                };
                frame.pc = *to;
                for (slot, value) in slots.iter().zip(values) {
                    frame.locals[*slot] = value;
                }
                return Ok(None);
            }
            Op::Hand(task, scope) => {
                let id = locals[*task];
                let mut frames = actor.frames.iter_mut();
                let mut settled = actor.settled.iter_mut();
                if let Some(task) = frames.find(|f| i64::from(f.id) == id) {
                    task.scope = *scope;
                } else if let Some(task) = settled.find(|t| i64::from(t.id) == id) {
                    task.scope = *scope;
                }
                return Ok(None);
            }
            Op::Set(var, e) => Next::Write(*var, value(e)?),
            Op::Send(to, values, answer) => {
                let to = target(to)?;
                Next::Send(to, all(values)?, *answer)
            }
            Op::Print(parts) => Next::Print(self.joined(parts, &reads)?),
            Op::Join(slot, parts) => {
                let number = self.number_of(self.joined(parts, &reads)?);
                frame.locals[*slot] = number;
                return Ok(None);
            }
            Op::Spawn(slot, def, values) => {
                if kinds.len() >= MAX_ACTORS {
                    return Ok(Some(Next::TooMany));
                }
                Next::Spawn(*slot, *def, all(values)?)
            }
            Op::Fork(slot, pc, scope) => Next::Fork(*slot, *pc, *scope),
            Op::Stop(t) => Next::Stop(target(t)?),
            Op::SealNewest(slot) => Next::SealNewest(*slot),
            Op::CancelTasks(scope) => Next::CancelTasks(*scope),
            Op::CancelTask(slot) => {
                Next::CancelTask(u32::try_from(locals[*slot]).map_err(|_| Fault::Panic)?)
            }
            Op::Await(Await { waits, interrupt }) => {
                let wait = match waits {
                    Waits::Nothing => Wait::Nothing,
                    Waits::Ready(t) => Wait::Ready(target(t)?),
                    Waits::Done(t) => Wait::Done(target(t)?),
                    Waits::Drain => Wait::Drain,
                    Waits::Tasks(scope) => Wait::Tasks(*scope),
                    Waits::Join(slot) => {
                        Wait::Join(u32::try_from(locals[*slot]).map_err(|_| Fault::Panic)?)
                    }
                };
                Next::Await(wait, *interrupt)
            }
            Op::Give(values) => Next::End(Outcome::Value(all(values)?)),
            Op::Throw(values) => Next::End(Outcome::Thrown(all(values)?)),
            Op::Quit => Next::End(Outcome::Cancelled),
            Op::Fail => Next::End(Outcome::Panicked),
            Op::MayFail => Next::MayFail,
        }))
    }

    // ---- states ----

    fn actor(&self, def: usize, args: Mail, inbox: Vec<Mail>) -> Actor {
        let of = &self.actors[def];
        let values = Values {
            vars: of.vars.iter().map(|v| v.1).collect(),
            lists: of.lists.iter().map(|l| l.1.clone()).collect(),
        };
        let mut actor = Actor {
            def,
            phase: Phase::Open,
            sealed: false,
            ready: false,
            args,
            parent: None,
            live: values.clone(),
            committed: values,
            running: None,
            frames: vec![],
            settled: vec![],
            failures: 0,
            inbox,
            staged: vec![],
        };
        self.begin(&mut actor, false);
        actor
    }
    /// A new incarnation. Nothing else of the actor can run before its start hook
    /// has ended, so the hook runs at once.
    fn begin(&self, actor: &mut Actor, again: bool) {
        let Some((pc, slots)) = &self.actors[actor.def].starting else {
            actor.phase = Phase::Open;
            actor.ready = true;
            return;
        };
        let mut frame = self.frame(actor, Role::Start, *pc);
        frame.locals[slots[0]] = again as i64;
        for (slot, value) in slots[1..].iter().zip(&actor.args) {
            frame.locals[*slot] = *value;
        }
        actor.phase = Phase::Starting;
        actor.running = Some(frame);
    }
    /// A frame of its own, with the smallest number that is free.
    fn frame(&self, actor: &Actor, role: Role, pc: usize) -> Frame {
        let of = &self.actors[actor.def];
        let taken = |id: u32| {
            actor
                .frames
                .iter()
                .chain(&actor.running)
                .any(|f| f.id == id)
                || actor.settled.iter().any(|t| t.id == id)
        };
        Frame {
            id: (0..).find(|id| !taken(*id)).expect("a free number"),
            role,
            parent: None,
            scope: 0,
            pc,
            wait: Wait::Nothing,
            interrupt: Interrupt::Drop,
            cancelled: false,
            closing: None,
            handler: None,
            locals: vec![0; of.locals.len()],
            lists: vec![vec![]; of.local_lists.len()],
        }
    }

    pub(super) fn initial(&self) -> State {
        let mut actors = vec![];
        for (def, first) in self.first.iter().enumerate() {
            if first.is_some() {
                let mail = self.mail.iter().filter(|m| m.0 == def);
                actors.push(self.actor(def, vec![], mail.map(|m| m.1.clone()).collect()));
            }
        }
        State {
            actors,
            printed: String::new(),
        }
    }

    fn admits(&self, state: &State, target: usize) -> bool {
        !state.actors[target].sealed
            && self.occupied(state, target) < self.actors[state.actors[target].def].mailbox
    }

    /// Queued mail plus room promised to turns that have not committed.
    pub(super) fn occupied(&self, state: &State, target: usize) -> usize {
        let staged = state.actors.iter().flat_map(|a| &a.staged);
        state.actors[target].inbox.len() + staged.filter(|(t, _)| *t == target).count()
    }

    fn idle(&self, state: &State, id: usize) -> bool {
        let actor = &state.actors[id];
        actor.phase == Phase::Ended
            || (actor.phase == Phase::Open
                && actor.running.is_none()
                && actor.frames.is_empty()
                && self.occupied(state, id) == 0)
    }

    fn over(&self, state: &State, id: usize, frame: &Frame) -> bool {
        let mut others = (0..state.actors.len()).filter(|other| *other != id);
        let actor = &state.actors[id];
        match frame.wait {
            Wait::Nothing => true,
            Wait::Ready(target) => {
                state.actors[target].ready || state.actors[target].phase == Phase::Ended
            }
            Wait::Done(target) => state.actors[target].phase == Phase::Ended,
            Wait::Drain => others.all(|other| self.idle(state, other)),
            Wait::Join(task) => actor.settled.iter().any(|t| t.id == task),
            Wait::Tasks(scope) => {
                let of = |f: &Frame| f.parent == Some(frame.id) && f.scope == scope;
                !actor.frames.iter().any(of)
            }
        }
    }

    fn kinds(state: &State) -> Vec<usize> {
        state.actors.iter().map(|a| a.def).collect()
    }

    /// What the running frame does next, without doing it.
    fn upcoming(&self, state: &State, id: usize) -> Option<Next> {
        let mut actor = state.actors[id].clone();
        let mut frame = actor.running.take()?;
        Some(self.advance(&Self::kinds(state), &mut actor, &mut frame))
    }

    pub(super) fn labels(&self, state: &State) -> Vec<Label> {
        let mut out = Vec::new();
        for (id, actor) in state.actors.iter().enumerate() {
            if actor.running.is_some() {
                out.push(Label::Run(id, false));
                if matches!(self.upcoming(state, id), Some(Next::MayFail)) {
                    out.push(Label::Run(id, true));
                }
            } else {
                let receives = actor.frames.iter().filter(|f| f.role == Role::Receive);
                if actor.phase == Phase::Open
                    && !actor.inbox.is_empty()
                    && receives.count() < self.actors[actor.def].limit
                {
                    out.push(Label::Start(id));
                }
                let ready = actor.frames.iter();
                let ready = ready.filter(|f| f.closing.is_none() && self.over(state, id, f));
                out.extend(ready.map(|f| Label::Resume(id, f.id)));
                if actor.phase == Phase::Open && actor.sealed && self.idle(state, id) {
                    out.push(Label::Finish(id));
                }
                if actor.phase == Phase::Deciding {
                    out.extend([Label::Restart(id), Label::GiveUp(id)]);
                }
                let cleans = |f: &Frame| f.closing.is_none() && f.interrupt == Interrupt::Keep;
                if self.limited
                    && matches!(actor.phase, Phase::Unwinding { .. })
                    && actor.frames.iter().any(cleans)
                {
                    out.push(Label::Expire(id));
                }
            }
            if self.cancel {
                let can =
                    |f: &&Frame| f.role == Role::Receive && !f.cancelled && f.closing.is_none();
                out.extend(
                    actor
                        .frames
                        .iter()
                        .filter(can)
                        .map(|f| Label::Cancel(id, f.id)),
                );
            }
        }
        out
    }

    /// A step that no other actor can notice, so that its order among theirs does
    /// not matter.
    pub(super) fn private(&self, state: &State) -> Option<Label> {
        (0..state.actors.len())
            .find(|id| {
                let next = self.upcoming(state, *id);
                matches!(next, Some(Next::Write(..) | Next::Fork(..)))
            })
            .map(|id| Label::Run(id, false))
    }

    /// Whether something still waits in a state without any further step.
    pub(super) fn stuck(&self, state: &State) -> bool {
        state.actors.iter().any(|a| !a.frames.is_empty())
    }

    /// The next state, and the actors this step reads or changes. `None` if the
    /// model does not say what follows.
    pub(super) fn step(&self, state: &State, label: Label) -> Option<(State, Vec<usize>)> {
        let id = label.actor();
        let mut turn = Turn {
            model: self,
            next: state.clone(),
            id,
            touched: vec![id],
            lost: false,
        };
        turn.step(state, label)?;
        (!turn.lost).then_some((turn.next, turn.touched))
    }

    // ---- words ----

    pub(super) fn name(&self, state: &State, id: usize) -> String {
        let def = state.actors[id].def;
        let name = &self.actors[def].name;
        match state.actors[..id].iter().filter(|a| a.def == def).count() {
            0 => name.clone(),
            n => format!("{name}#{}", n + 1),
        }
    }

    pub(super) fn describe(&self, state: &State, label: Label) -> String {
        let who = self.name(state, label.actor());
        let actor = &state.actors[label.actor()];
        let frame = |f: &Frame| match f.role {
            Role::Receive => format!("receive #{}", f.id),
            Role::Task => format!("task #{}", f.id),
            Role::Start => "its start hook".into(),
            Role::Stop => "its stop hook".into(),
        };
        let named = |id: u32| {
            let found = actor.frames.iter().find(|f| f.id == id);
            found.map_or_else(|| format!("#{id}"), frame)
        };
        match label {
            Label::Start(_) => format!("{who} starts message {}", shown(&actor.inbox[0])),
            Label::Finish(_) => format!("{who} has no mail left and ends"),
            Label::Restart(_) => format!("{who} restarts, because its failures were not close"),
            Label::GiveUp(_) => format!("{who} has failed too often and ends for good"),
            Label::Expire(_) => format!("{who} has no more time for its cleanup"),
            Label::Resume(_, t) => format!("{who} resumes {}", named(t)),
            Label::Cancel(_, t) => format!("{who} loses {} to cancellation", named(t)),
            Label::Run(id, fails) => {
                let running = actor.running.as_ref().expect("a run label has a frame");
                match self.upcoming(state, id).expect("a running frame") {
                    Next::Write(var, v) => {
                        format!("{who} sets {} = {v}", self.actors[actor.def].vars[var].0)
                    }
                    Next::Send(t, v, _) => {
                        let refused = match self.admits(state, t) {
                            true => "",
                            false if state.actors[t].sealed => " (refused: stopped)",
                            false => " (refused: full)",
                        };
                        format!(
                            "{who} sends {} to {}{refused}",
                            shown(&v),
                            self.name(state, t)
                        )
                    }
                    Next::Print(text) => format!("{who} prints {text:?}"),
                    Next::Endless => format!("{who} loops without any effect"),
                    Next::TooMany => format!("{who} starts more than {MAX_ACTORS} actors"),
                    Next::Stop(t) => format!("{who} stops {}", self.name(state, t)),
                    Next::SealNewest(_) => format!("{who} ends the newest actor that is left"),
                    Next::Spawn(_, def, args) => {
                        let name = &self.actors[def].name;
                        format!("{who} starts an actor {name}({})", shown(&args))
                    }
                    Next::Fork(..) => format!("{who} starts a task in {}", frame(running)),
                    Next::CancelTasks(_) => format!("{who} cancels the tasks that are left"),
                    Next::CancelTask(_) => format!("{who} cancels a task"),
                    Next::Await(..) => {
                        let commits = if self.commit_at_await {
                            " (state and mail commit)"
                        } else {
                            ""
                        };
                        format!("{who} awaits as {}{commits}", frame(running))
                    }
                    Next::MayFail if !fails => format!("{who} does not fail"),
                    Next::End(Outcome::Value(_)) if running.role == Role::Task => {
                        format!("{who} finishes {}", frame(running))
                    }
                    Next::End(_) if running.role == Role::Task => {
                        format!("{who} fails in {}", frame(running))
                    }
                    Next::End(Outcome::Value(_)) => {
                        format!("{who} finishes (state and mail commit)")
                    }
                    Next::End(Outcome::Cancelled) => {
                        format!("{who} ends the cleanup of {}", frame(running))
                    }
                    Next::MayFail | Next::End(_) => format!("{who} fails (state goes back)"),
                }
            }
        }
    }
}

fn list_mut<'a>(actor: &'a mut Actor, frame: &'a mut Frame, place: Place) -> &'a mut Vec<i64> {
    match place {
        Place::Local(at) => &mut frame.lists[at],
        Place::State(_, at) => &mut actor.live.lists[at],
    }
}

fn shown(mail: &[i64]) -> String {
    let values: Vec<String> = mail.iter().map(i64::to_string).collect();
    values.join(", ")
}

/// One step of the actor `id`.
struct Turn<'a> {
    model: &'a Model,
    next: State,
    id: usize,
    touched: Vec<usize>,
    /// Something that the model does not describe has happened.
    lost: bool,
}

impl Turn<'_> {
    fn actor(&mut self) -> &mut Actor {
        &mut self.next.actors[self.id]
    }
    fn of(&self) -> &super::ActorDef {
        &self.model.actors[self.next.actors[self.id].def]
    }

    fn step(&mut self, state: &State, label: Label) -> Option<()> {
        let model = self.model;
        match label {
            Label::Start(_) => {
                let actor = self.actor();
                let receives = actor.frames.iter().filter(|f| f.role == Role::Receive);
                if actor.running.is_some()
                    || actor.phase != Phase::Open
                    || actor.inbox.is_empty()
                    || receives.count() >= model.actors[actor.def].limit
                {
                    return None;
                }
                let of = &model.actors[actor.def];
                let mut frame = model.frame(actor, Role::Receive, of.receive);
                let mail = actor.inbox.remove(0);
                for (slot, value) in of.values.iter().zip(mail) {
                    frame.locals[*slot] = value;
                }
                actor.running = Some(frame);
            }
            Label::Finish(_) => match self.of().stopping {
                Some(pc) => {
                    let actor = self.actor();
                    actor.phase = Phase::Stopping;
                    actor.running = Some(model.frame(actor, Role::Stop, pc));
                }
                None => self.ended(),
            },
            Label::Restart(_) => {
                let actor = self.actor();
                actor.failures -= 1;
                model.begin(actor, true);
            }
            Label::GiveUp(_) => self.end_failed(),
            Label::Expire(_) => {
                self.rollback();
                self.actor().frames.clear();
                self.unwound();
            }
            Label::Resume(_, wanted) => {
                let others = state.actors.len();
                let actor = self.actor();
                let at = actor.frames.iter().position(|f| f.id == wanted)?;
                if actor.running.is_some() {
                    return None;
                }
                let mut frame = actor.frames.remove(at);
                let wait = std::mem::replace(&mut frame.wait, Wait::Nothing);
                actor.running = Some(frame);
                match wait {
                    Wait::Nothing | Wait::Join(_) | Wait::Tasks(_) => {}
                    Wait::Ready(target) | Wait::Done(target) => self.touched.push(target),
                    Wait::Drain => {
                        self.touched.extend((0..others).chain([SPAWNED]));
                    }
                }
            }
            Label::Cancel(_, wanted) => {
                if !model.commit_at_await {
                    self.rollback();
                }
                self.actor().frames.iter().position(|f| f.id == wanted)?;
                self.cancel(wanted);
            }
            Label::Run(_, fails) => {
                let kinds = Model::kinds(state);
                let mut frame = self.actor().running.take()?;
                let effect = model.advance(&kinds, self.actor(), &mut frame);
                self.effect(frame, effect, fails)?;
            }
        }
        Some(())
    }

    fn effect(&mut self, mut frame: Frame, effect: Next, fails: bool) -> Option<()> {
        let model = self.model;
        match effect {
            Next::Endless | Next::TooMany => return None,
            Next::Write(var, value) => self.actor().live.vars[var] = value,
            Next::MayFail if !fails => {}
            Next::Send(target, value, answer) => {
                self.touched.push(target);
                let to = &self.next.actors[target];
                let refused = match (to.phase == Phase::Ended, to.sealed) {
                    (true, _) => 3,
                    (_, true) => 2,
                    _ => i64::from(!model.admits(&self.next, target)),
                };
                if let Some(slot) = answer {
                    frame.locals[slot] = refused;
                }
                if refused == 0 {
                    if model.at_commit && !self.of().at_once {
                        self.actor().staged.push((target, value));
                    } else {
                        self.next.actors[target].inbox.push(value);
                    }
                }
            }
            Next::Print(text) => {
                self.touched.push(PRINTED);
                self.next.printed += &text;
            }
            Next::Stop(target) => {
                self.touched.push(target);
                self.next.actors[target].sealed = true;
            }
            Next::SealNewest(slot) => {
                let id = self.id;
                self.touched
                    .extend((0..self.next.actors.len()).chain([SPAWNED]));
                let actors = self.next.actors.iter_mut().enumerate().rev();
                let mut left = actors.filter(|(at, a)| *at != id && a.phase != Phase::Ended);
                frame.locals[slot] = -1;
                if let Some((at, newest)) = left.next() {
                    newest.sealed = true;
                    frame.locals[slot] = at as i64;
                }
            }
            Next::Spawn(slot, def, args) => {
                self.touched.extend([SPAWNED, self.next.actors.len()]);
                frame.locals[slot] = self.next.actors.len() as i64;
                let mut started = model.actor(def, args, vec![]);
                started.parent = (!self.of().at_once).then_some(self.id);
                self.next.actors.push(started);
            }
            Next::Fork(slot, pc, scope) => {
                let parent = frame.id;
                self.actor().running = Some(frame);
                let mut task = model.frame(self.actor(), Role::Task, pc);
                let mut frame = self.actor().running.take()?;
                task.parent = Some(parent);
                task.scope = scope;
                task.locals.clone_from(&frame.locals);
                task.lists.clone_from(&frame.lists);
                frame.locals[slot] = i64::from(task.id);
                self.park(task);
                self.actor().running = Some(frame);
                return Some(());
            }
            Next::CancelTasks(scope) => {
                let id = frame.id;
                self.cancel_tasks(id, Some(scope));
            }
            Next::CancelTask(task) => self.cancel(task),
            Next::Await(wait, interrupt) => {
                if model.commit_at_await {
                    self.commit();
                }
                let id = frame.id;
                frame.wait = wait;
                frame.interrupt = interrupt;
                let interrupted = frame.cancelled && interrupt != Interrupt::Keep;
                self.park(frame);
                if interrupted {
                    self.interrupt(id);
                }
                return Some(());
            }
            Next::MayFail => {
                self.leave(frame, Outcome::Panicked);
                return Some(());
            }
            Next::End(outcome) => {
                self.leave(frame, outcome);
                return Some(());
            }
        }
        self.actor().running = Some(frame);
        Some(())
    }

    fn park(&mut self, frame: Frame) {
        let frames = &mut self.actor().frames;
        let at = frames.partition_point(|f| f.id < frame.id);
        frames.insert(at, frame);
    }

    fn commit(&mut self) {
        let actor = &mut self.next.actors[self.id];
        actor.committed.clone_from(&actor.live);
        for (target, value) in std::mem::take(&mut actor.staged) {
            self.touched.push(target);
            if self.next.actors[target].phase != Phase::Ended {
                self.next.actors[target].inbox.push(value);
            }
        }
    }
    /// Giving reserved room back affects the targets too.
    fn discard(&mut self) {
        let staged = std::mem::take(&mut self.actor().staged);
        self.touched.extend(staged.iter().map(|s| s.0));
    }
    fn rollback(&mut self) {
        self.discard();
        let actor = self.actor();
        actor.live.clone_from(&actor.committed);
    }

    // ---- ends of frames ----

    fn has_tasks(&self, frame: u32) -> bool {
        let actor = &self.next.actors[self.id];
        actor.frames.iter().any(|f| f.parent == Some(frame))
    }

    /// The last turn of a frame is over.
    fn leave(&mut self, mut frame: Frame, outcome: Outcome) {
        let completed = matches!(outcome, Outcome::Value(_));
        let panicked = outcome == Outcome::Panicked;
        let task = frame.role == Role::Task;
        if task {
            if panicked && !frame.cancelled {
                self.discard();
            } else {
                self.commit();
            }
        } else if frame.cancelled {
            if panicked {
                self.rollback();
            } else {
                self.commit();
            }
        }
        if panicked && frame.cancelled && matches!(self.actor().phase, Phase::Unwinding { .. }) {
            // No other cleanup runs.
            self.actor().frames.clear();
            self.unwound();
            return;
        }
        let fails = !completed && !frame.cancelled && !task;
        if fails || !self.has_tasks(frame.id) {
            self.finish(frame, outcome);
            return;
        }
        if !task {
            self.commit();
        }
        let id = frame.id;
        frame.closing = Some(outcome);
        self.park(frame);
        self.cancel_tasks(id, None);
    }

    /// The frame has ended and so have its tasks, unless it failed.
    fn finish(&mut self, frame: Frame, mut outcome: Outcome) {
        let task = frame.role == Role::Task;
        // What a task failed with, and nobody awaited, is the failure of the frame.
        let mut settled = self.actor().settled.iter();
        let unheard = settled.find(|t| t.parent == frame.id && t.failed());
        if let Some(failure) = unheard.map(|t| &t.outcome) {
            let completed = matches!(outcome, Outcome::Value(_));
            if completed || (!task && *failure == Outcome::Panicked) {
                outcome = failure.clone();
            }
        }
        self.actor().settled.retain(|t| t.parent != frame.id);
        if let (true, Some(parent)) = (task, frame.parent) {
            self.actor().settled.push(Settled {
                id: frame.id,
                parent,
                scope: frame.scope,
                outcome,
            });
            self.actor().settled.sort_by_key(|t| t.id);
            self.close(parent);
            self.unwound();
            return;
        }
        if frame.cancelled {
            self.unwound();
            return;
        }
        match (outcome, frame.role) {
            (Outcome::Value(_), role) => {
                self.commit();
                let actor = self.actor();
                match role {
                    Role::Start => {
                        actor.phase = Phase::Open;
                        actor.ready = true;
                    }
                    Role::Stop => self.ended(),
                    _ => {}
                }
            }
            // `main` is no actor: when it fails, so does the program.
            _ if self.of().at_once => self.lost = true,
            (Outcome::Thrown(_), _) if !self.actor().frames.is_empty() => self.recover(frame),
            (_, role) => {
                self.rollback();
                self.actor().frames.clear();
                self.failed(role != Role::Receive);
            }
        }
    }

    /// A frame that has returned ends once its last task has.
    fn close(&mut self, id: u32) {
        if self.has_tasks(id) {
            return;
        }
        let frames = &mut self.actor().frames;
        let at = frames
            .iter()
            .position(|f| f.id == id && f.closing.is_some());
        if let Some(at) = at {
            let mut frame = frames.remove(at);
            let outcome = frame.closing.take().expect("a frame that closes");
            self.finish(frame, outcome);
        }
    }

    fn cancel_tasks(&mut self, parent: u32, scope: Option<u32>) {
        let tasks = self.actor().frames.iter();
        let tasks: Vec<u32> = (tasks
            .filter(|f| f.parent == Some(parent) && scope.is_none_or(|s| s == f.scope)))
        .map(|f| f.id)
        .collect();
        for task in tasks {
            self.cancel(task);
        }
    }
    fn cancel(&mut self, id: u32) {
        let Some(frame) = self.actor().frames.iter_mut().find(|f| f.id == id) else {
            return;
        };
        if std::mem::replace(&mut frame.cancelled, true) {
            return;
        }
        if let Some(outcome) = &mut frame.closing {
            if matches!(outcome, Outcome::Value(_)) {
                *outcome = Outcome::Cancelled;
            }
            return;
        }
        if frame.interrupt != Interrupt::Keep {
            self.interrupt(id);
        }
    }
    /// A cancelled frame gives up its wait. It goes on with its cleanup, or ends.
    fn interrupt(&mut self, id: u32) {
        self.cancel_tasks(id, None);
        let frames = &mut self.actor().frames;
        let Some(at) = frames.iter().position(|f| f.id == id) else {
            return;
        };
        if let Interrupt::Goto(pc) = frames[at].interrupt {
            let frame = &mut frames[at];
            frame.pc = pc;
            frame.wait = Wait::Nothing;
            frame.interrupt = Interrupt::Keep;
            frame.handler = None;
        } else {
            let frame = frames.remove(at);
            self.leave(frame, Outcome::Cancelled);
        }
    }

    // ---- failures ----

    fn count(&mut self) {
        if let Some(most) = self.model.restarts {
            let actor = self.actor();
            actor.failures = (actor.failures + 1).min(most + 1);
        }
    }

    /// A receive or hook threw while the actor has other frames. They run their
    /// cleanup, and what that commits stays.
    fn recover(&mut self, mut frame: Frame) {
        self.rollback();
        let hook = frame.role != Role::Receive;
        if !hook {
            self.count();
        }
        self.actor().phase = Phase::Unwinding { hook };
        if self.has_tasks(frame.id) {
            frame.cancelled = true;
            frame.closing = Some(Outcome::Cancelled);
            self.park(frame);
        }
        let all: Vec<u32> = self.actor().frames.iter().map(|f| f.id).collect();
        for id in all {
            self.cancel(id);
        }
        self.unwound();
    }
    fn unwound(&mut self) {
        let actor = self.actor();
        if let (Phase::Unwinding { hook }, true, None) =
            (actor.phase, actor.frames.is_empty(), &actor.running)
        {
            self.restart_or_end(hook);
        }
    }
    fn failed(&mut self, hook: bool) {
        if !hook {
            self.count();
        }
        self.restart_or_end(hook);
    }
    fn restart_or_end(&mut self, hook: bool) {
        let model = self.model;
        let actor = self.actor();
        actor.settled.clear();
        if hook {
            self.end_failed();
        } else if model.restarts.is_some_and(|most| actor.failures > most) {
            actor.phase = Phase::Deciding;
        } else {
            model.begin(actor, true);
        }
    }
    /// The mail that is left is lost.
    fn end_failed(&mut self) {
        let actor = self.actor();
        actor.sealed = true;
        actor.inbox.clear();
        actor.settled.clear();
        self.ended();
    }
    /// The actors that it started are told to stop. A restart is no end.
    fn ended(&mut self) {
        self.actor().phase = Phase::Ended;
        self.actor().parent = None;
        for (at, actor) in self.next.actors.iter_mut().enumerate() {
            if actor.parent == Some(self.id) {
                actor.parent = None;
                actor.sealed = true;
                self.touched.push(at);
            }
        }
    }
}
