//! Every schedule of a small actor model.
//!
//! The rules match `formal/verification/lean/actors/AttoActors/Machine.lean` in
//! atto-spec, with one addition: mailboxes have a size here, so
//! a send is admitted or refused by what is really queued and reserved.
use std::collections::{BTreeMap, BTreeSet, HashMap};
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

/// A piece of a printed text.
#[derive(Clone, Debug)]
enum Part {
    Text(String),
    Number(Expr),
    Bool(Expr),
    /// One of the numbered texts of the model.
    Word(Expr),
}

#[derive(Clone, Debug)]
enum Op {
    Let(usize, Expr),
    Set(usize, Expr),
    Send(usize, Vec<Expr>),
    Print(Vec<Part>),
    /// Takes no more mail. What was accepted is still handled.
    Stop(usize),
    Await,
    /// An await that lasts until the actor has ended.
    Done(usize),
    /// An await that lasts until no other actor has anything left to do.
    Drain,
    End,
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
    /// How many values a message has. They are the first locals.
    values: usize,
    locals: Vec<String>,
    code: Vec<Op>,
    /// Where the code that runs before the actor ends begins.
    stopping: Option<usize>,
}

type Mail = Vec<i64>;

struct Model {
    actors: Vec<ActorDef>,
    mail: Vec<(usize, Mail)>,
    texts: BTreeMap<i64, String>,
    /// Report every text that a finished run can have printed.
    outputs: bool,
    invariants: Vec<(String, Expr)>,
    at_commit: bool,
    /// False keeps a serial receive's work private until the receive ends.
    commit_at_await: bool,
    cancel: bool,
    /// How often an actor may fail before the search gives up.
    restarts: Option<u32>,
    states: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Wait {
    Nothing,
    Done(usize),
    Drain,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Life {
    Open,
    Closed,
    Stopping,
    Ended,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Frame {
    pc: usize,
    wait: Wait,
    locals: Vec<i64>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Actor {
    live: Vec<i64>,
    committed: Vec<i64>,
    running: Option<Frame>,
    parked: Vec<(u32, Frame)>,
    next_ticket: u32,
    life: Life,
    /// Counted only if the model limits it.
    failures: u32,
    inbox: Vec<Mail>,
    staged: Vec<(usize, Mail)>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    actors: Vec<Actor>,
    /// Printing is not undone when a turn fails.
    printed: String,
}

/// Stands for the printed text among the actors that a step touches.
const PRINTED: usize = usize::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Label {
    Start(usize),
    Resume(usize, u32),
    Cancel(usize, u32),
    Run(usize, bool),
    Finish(usize),
}

impl Label {
    fn actor(self) -> usize {
        match self {
            Label::Start(a) | Label::Resume(a, _) | Label::Cancel(a, _) | Label::Run(a, _) => a,
            Label::Finish(a) => a,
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

/// Cuts at the commas outside texts and parentheses.
fn list(text: &str) -> Vec<&str> {
    let (mut out, mut from, mut depth, mut quoted, mut escaped) = (vec![], 0, 0, false, false);
    for (i, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '(' if !quoted => depth += 1,
            ')' if !quoted => depth -= 1,
            ',' if !quoted && depth == 0 => {
                out.push(text[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
    }
    if !text.is_empty() {
        out.push(text[from..].trim());
    }
    out
}

/// `"..."` with `\n`, `\"`, `\\` and `\h` for the `#` that starts a comment.
fn quoted(text: &str) -> Result<String, String> {
    let inner = text
        .strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .ok_or("a text has no end")?;
    let (mut out, mut chars) = (String::new(), inner.chars());
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' => match chars.next() {
                Some('n') => '\n',
                Some('h') => '#',
                Some(c @ ('"' | '\\')) => c,
                _ => return Err("unknown escape in a text".into()),
            },
            '"' => return Err("a text ends early".into()),
            c => c,
        });
    }
    Ok(out)
}

fn numbers(text: &str) -> Option<Mail> {
    list(text).iter().map(|v| v.parse().ok()).collect()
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
        texts: BTreeMap::new(),
        outputs: false,
        invariants: Vec::new(),
        at_commit: true,
        commit_at_await: true,
        cancel: false,
        restarts: None,
        states: DEFAULT_STATES,
    };
    let mut pending = Vec::new();
    // Open `if` blocks: the jump to patch.
    let mut open: Vec<usize> = Vec::new();
    let mut labels: BTreeMap<String, usize> = BTreeMap::new();
    let mut gotos: Vec<(usize, usize, String)> = Vec::new();
    let mut sends: Vec<(usize, usize, usize)> = Vec::new();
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
                        let values: Vec<Expr> = list(value)
                            .iter()
                            .map(|v| expression(v, &resolve))
                            .collect::<Result<_, _>>()?;
                        sends.push((line, target, values.len()));
                        Op::Send(target, values)
                    }
                    "print" => Op::Print(
                        list(rest)
                            .iter()
                            .map(|part| {
                                if part.starts_with('"') {
                                    return quoted(part).map(Part::Text);
                                }
                                match split(part) {
                                    ("bool", e) => expression(e, &resolve).map(Part::Bool),
                                    ("text", e) => expression(e, &resolve).map(Part::Word),
                                    _ => expression(part, &resolve).map(Part::Number),
                                }
                            })
                            .collect::<Result<_, _>>()?,
                    ),
                    "label" => {
                        if labels.insert(name(rest)?, actor.code.len()).is_some() {
                            return Err(format!("label {rest} is declared twice"));
                        }
                        return Ok(());
                    }
                    "goto" => {
                        gotos.push((line, actor.code.len(), name(rest)?));
                        Op::Jump(usize::MAX)
                    }
                    "if" => {
                        open.push(actor.code.len());
                        Op::UnlessJump(expression(rest, &resolve)?, usize::MAX)
                    }
                    "stop" | "done" => {
                        let target = *ids.get(rest).ok_or(format!("unknown actor {rest}"))?;
                        if word == "stop" {
                            Op::Stop(target)
                        } else {
                            Op::Done(target)
                        }
                    }
                    "await" | "drain" | "fail" | "may-fail" | "else" | "end"
                        if !rest.is_empty() =>
                    {
                        return Err(format!("{word} takes nothing after it"));
                    }
                    "await" => Op::Await,
                    "drain" => Op::Drain,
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
                            None => {
                                receiving = false;
                                actor.code.push(Op::End);
                                for (line, at, label) in gotos.drain(..) {
                                    let to = labels.get(&label).ok_or(format!(
                                        "line {line} goes to unknown label {label}"
                                    ))?;
                                    actor.code[at] = Op::Jump(*to);
                                }
                                labels.clear();
                            }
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
                        values: 0,
                        locals: vec![],
                        code: vec![],
                        stopping: None,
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
                    let values: Vec<String> = rest
                        .split_whitespace()
                        .map(name)
                        .collect::<Result<_, _>>()?;
                    if values.is_empty() {
                        return Err("expected: receive NAME...".into());
                    }
                    let actor = model.actors.last_mut().ok_or("receive outside an actor")?;
                    if !actor.locals.is_empty() {
                        return Err("an actor has one receive".into());
                    }
                    for value in values {
                        if actor.locals.contains(&value) || actor.vars.iter().any(|v| v.0 == value)
                        {
                            return Err(format!("{value} is declared twice"));
                        }
                        actor.locals.push(value);
                    }
                    actor.values = actor.locals.len();
                    receiving = true;
                }
                "stopping" if rest.is_empty() => {
                    let actor = model.actors.last_mut().ok_or("stopping outside an actor")?;
                    if actor.code.is_empty() || actor.stopping.is_some() {
                        return Err("stopping comes once, after receive".into());
                    }
                    actor.stopping = Some(actor.code.len());
                    receiving = true;
                }
                "mail" => {
                    let (target, value) = split(rest);
                    let target = *ids.get(target).ok_or(format!("unknown actor {target}"))?;
                    let value = numbers(value).ok_or("expected: mail ACTOR NUMBER, ...")?;
                    sends.push((line, target, value.len()));
                    model.mail.push((target, value));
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
                "text" => {
                    let (number, text) = split(rest);
                    let number = number
                        .parse()
                        .map_err(|_| "expected: text NUMBER \"...\"")?;
                    if model.texts.insert(number, quoted(text)?).is_some() {
                        return Err(format!("text {number} is declared twice"));
                    }
                }
                "restarts" => {
                    model.restarts = Some(rest.parse().map_err(|_| "expected: restarts NUMBER")?);
                }
                "outputs" if rest.is_empty() => model.outputs = true,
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
    for (line, target, count) in sends {
        let actor = &model.actors[target];
        if actor.values != count {
            let text = format!("a message to {} has {} values", actor.name, actor.values);
            return Err(fail(line, text));
        }
    }
    if pending.is_empty() && !model.outputs {
        return Err("nothing to check: add an invariant or outputs".into());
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
        // As in Atto, the right side counts only if the left does not decide.
        Expr::Binary("&&", a, b) => {
            (eval(a, state, locals)? != 0 && eval(b, state, locals)? != 0) as i64
        }
        Expr::Binary("||", a, b) => {
            (eval(a, state, locals)? != 0 || eval(b, state, locals)? != 0) as i64
        }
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
                _ => (a >= b) as i64,
            }
        }
    })
}

enum Next {
    Write(usize, i64),
    Send(usize, Mail),
    Print(String),
    Stop(usize),
    Await(Wait),
    MayFail,
    Fail,
    Done,
    /// Runs on without any effect.
    Endless,
}

/// Follows lets and jumps to the next thing that has an effect.
fn advance(code: &[Op], texts: &BTreeMap<i64, String>, frame: &mut Frame, live: &[i64]) -> Next {
    let mut budget = MAX_INTERNAL;
    loop {
        budget -= 1;
        if budget == 0 {
            return Next::Endless;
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
            Op::Send(target, values) => {
                let values: Option<Mail> = values.iter().map(value).collect();
                return values.map_or(Next::Fail, |v| Next::Send(*target, v));
            }
            Op::Print(parts) => {
                let text: Option<String> = parts
                    .iter()
                    .map(|part| match part {
                        Part::Text(text) => Some(text.clone()),
                        Part::Number(e) => value(e).map(|v| v.to_string()),
                        Part::Word(e) => value(e).map(|v| match texts.get(&v) {
                            Some(text) => text.clone(),
                            None => format!("<text {v}>"),
                        }),
                        Part::Bool(e) => value(e).map(|v| (v != 0).to_string()),
                    })
                    .collect();
                return text.map_or(Next::Fail, Next::Print);
            }
            Op::Stop(target) => return Next::Stop(*target),
            Op::Await => return Next::Await(Wait::Nothing),
            Op::Done(target) => return Next::Await(Wait::Done(*target)),
            Op::Drain => return Next::Await(Wait::Drain),
            Op::End => return Next::Done,
            Op::Fail => return Next::Fail,
            Op::MayFail => return Next::MayFail,
        }
    }
}

impl Model {
    fn initial(&self) -> State {
        let actors = self
            .actors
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
                    life: Life::Open,
                    failures: 0,
                    inbox: self
                        .mail
                        .iter()
                        .filter(|(t, _)| *t == id)
                        .map(|m| m.1.clone())
                        .collect(),
                    staged: vec![],
                }
            })
            .collect();
        State {
            actors,
            printed: String::new(),
        }
    }

    fn admits(&self, state: &State, target: usize) -> bool {
        state.actors[target].life == Life::Open
            && self.occupied(state, target) < self.actors[target].mailbox
    }

    /// Queued mail plus room promised to turns that have not committed.
    fn occupied(&self, state: &State, target: usize) -> usize {
        state.actors[target].inbox.len()
            + state
                .actors
                .iter()
                .flat_map(|a| &a.staged)
                .filter(|(t, _)| *t == target)
                .count()
    }

    fn idle(&self, state: &State, id: usize) -> bool {
        let actor = &state.actors[id];
        actor.running.is_none() && actor.parked.is_empty() && self.occupied(state, id) == 0
    }

    fn over(&self, state: &State, id: usize, wait: Wait) -> bool {
        match wait {
            Wait::Nothing => true,
            Wait::Done(target) => state.actors[target].life == Life::Ended,
            Wait::Drain => {
                (0..self.actors.len()).all(|other| other == id || self.idle(state, other))
            }
        }
    }

    fn labels(&self, state: &State) -> Vec<Label> {
        let mut out = Vec::new();
        for (id, actor) in state.actors.iter().enumerate() {
            if let Some(frame) = &actor.running {
                out.push(Label::Run(id, false));
                let next = advance(
                    &self.actors[id].code,
                    &self.texts,
                    &mut frame.clone(),
                    &actor.live,
                );
                if matches!(next, Next::MayFail) {
                    out.push(Label::Run(id, true));
                }
            } else {
                if !actor.inbox.is_empty() && actor.parked.len() < self.actors[id].limit {
                    out.push(Label::Start(id));
                }
                let ready = actor.parked.iter();
                let ready = ready.filter(|p| self.over(state, id, p.1.wait));
                out.extend(ready.map(|p| Label::Resume(id, p.0)));
                if actor.life == Life::Closed && self.idle(state, id) {
                    out.push(Label::Finish(id));
                }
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
        let actor = &mut next.actors[id];
        match label {
            Label::Start(_) => {
                if actor.running.is_some()
                    || actor.inbox.is_empty()
                    || actor.parked.len() >= self.actors[id].limit
                {
                    return None;
                }
                let mut locals = vec![0; self.actors[id].locals.len()];
                let mail = actor.inbox.remove(0);
                locals[..mail.len()].copy_from_slice(&mail);
                let wait = Wait::Nothing;
                actor.running = Some(Frame {
                    pc: 0,
                    wait,
                    locals,
                });
            }
            Label::Finish(_) => match self.actors[id].stopping {
                Some(pc) => {
                    actor.life = Life::Stopping;
                    actor.running = Some(Frame {
                        pc,
                        wait: Wait::Nothing,
                        locals: vec![0; self.actors[id].locals.len()],
                    });
                }
                None => actor.life = Life::Ended,
            },
            Label::Resume(_, ticket) => {
                let at = actor.parked.iter().position(|p| p.0 == ticket)?;
                if actor.running.is_some() {
                    return None;
                }
                let mut frame = actor.parked.remove(at).1;
                match std::mem::replace(&mut frame.wait, Wait::Nothing) {
                    Wait::Nothing => {}
                    Wait::Done(target) => touched.push(target),
                    Wait::Drain => touched.extend(0..self.actors.len()),
                }
                actor.running = Some(frame);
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
                let effect = advance(&self.actors[id].code, &self.texts, &mut frame, &actor.live);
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
                        if self.admits(&next, target) {
                            if self.at_commit {
                                next.actors[id].staged.push((target, value));
                            } else {
                                next.actors[target].inbox.push(value);
                            }
                        }
                    }
                    Next::Print(text) => {
                        actor.running = Some(frame);
                        touched.push(PRINTED);
                        next.printed += &text;
                    }
                    Next::Endless => return None,
                    Next::Stop(target) => {
                        actor.running = Some(frame);
                        touched.push(target);
                        let target = &mut next.actors[target];
                        if target.life == Life::Open {
                            target.life = Life::Closed;
                        }
                    }
                    Next::Await(wait) => {
                        frame.wait = wait;
                        actor.parked.push((actor.next_ticket, frame));
                        actor.next_ticket += 1;
                        commit = self.commit_at_await;
                    }
                    Next::Done => {
                        commit = true;
                        if actor.life == Life::Stopping {
                            actor.life = Life::Ended;
                        }
                    }
                    Next::Fail | Next::MayFail => {
                        // Giving reserved room back affects those targets too.
                        touched.extend(actor.staged.iter().map(|s| s.0));
                        if let Some(most) = self.restarts {
                            actor.failures += 1;
                            if actor.failures > most || actor.life == Life::Stopping {
                                return None;
                            }
                        }
                        actor.live = actor.committed.clone();
                        actor.parked.clear();
                        actor.staged.clear();
                    }
                }
                if commit {
                    let actor = &mut next.actors[id];
                    actor.committed = actor.live.clone();
                    for (target, value) in std::mem::take(&mut actor.staged) {
                        touched.push(target);
                        next.actors[target].inbox.push(value);
                    }
                }
            }
        }
        Some((next, touched))
    }

    fn broken(&self, state: &State) -> Result<Option<String>, String> {
        for (text, expr) in &self.invariants {
            match eval(expr, &|a, v| state.actors[a].committed[v], &[]) {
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
        let actor = &state.actors[label.actor()];
        match label {
            Label::Start(_) => format!("{who} starts message {}", shown(&actor.inbox[0])),
            Label::Finish(_) => format!("{who} has no mail left and ends"),
            Label::Resume(_, t) => format!("{who} resumes receive #{t}"),
            Label::Cancel(_, t) => format!("{who} loses receive #{t} to cancellation"),
            Label::Run(id, fails) => {
                let mut frame = actor.running.clone().expect("a run label has a frame");
                match advance(&self.actors[id].code, &self.texts, &mut frame, &actor.live) {
                    Next::Write(var, v) => {
                        format!("{who} sets {} = {v}", self.actors[id].vars[var].0)
                    }
                    Next::Send(t, v) => {
                        let refused = !self.admits(state, t);
                        format!(
                            "{who} sends {} to {}{}",
                            shown(&v),
                            self.actors[t].name,
                            match refused {
                                false => "",
                                true if state.actors[t].life == Life::Open => " (refused: full)",
                                true => " (refused: stopped)",
                            }
                        )
                    }
                    Next::Print(text) => format!("{who} prints {text:?}"),
                    Next::Endless => format!("{who} loops without any effect"),
                    Next::Stop(t) => format!("{who} stops {}", self.actors[t].name),
                    Next::Await(_) => {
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

fn shown(mail: &[i64]) -> String {
    let values: Vec<String> = mail.iter().map(i64::to_string).collect();
    values.join(", ")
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
        let labels = model.labels(&state);
        if labels.is_empty() {
            let stuck = state.actors.iter().any(|a| !a.parked.is_empty());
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

    #[test]
    fn too_many_failures_are_not_a_pass() {
        let failing = STOPPING.replace("print n, \" \"", "fail");
        verdict(&failing);
        for (input, step) in [
            (failing.replace("restarts 3", "restarts 1"), "Worker fails"),
            (STOPPING.replace("print \"bye \"", "fail"), "Worker fails"),
        ] {
            let error = check(&input, false).unwrap_err();
            assert!(
                error.starts_with(&format!("inconclusive: {step}")),
                "{error}"
            );
        }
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
