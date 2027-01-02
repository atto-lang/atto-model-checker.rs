//! Reading a model from text.
use super::*;
use std::collections::BTreeMap;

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
    &["*", "/", "%"],
];

/// What a name stands for.
enum Named {
    Value(Expr),
    List(Place),
}

type Resolve<'a> = &'a dyn Fn(&str) -> Option<Named>;

struct Parser<'a> {
    tokens: Vec<String>,
    at: usize,
    resolve: Resolve<'a>,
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
    fn close(&mut self, with: &str) -> Result<(), String> {
        if self.tokens.get(self.at).map(String::as_str) != Some(with) {
            return Err(format!("missing {with}"));
        }
        self.at += 1;
        Ok(())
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
            self.close(")")?;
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
        if let Some(Named::List(list)) = token.strip_suffix(".size").and_then(self.resolve) {
            return Ok(Expr::Size(list));
        }
        match (self.resolve)(&token).ok_or(format!("unknown name {token}"))? {
            Named::Value(value) => Ok(value),
            Named::List(list) => {
                self.close("[")
                    .map_err(|_| format!("{token} is a list: use {token}[...] or {token}.size"))?;
                let at = self.level(0)?;
                self.close("]")?;
                Ok(Expr::At(list, Box::new(at)))
            }
        }
    }
}

fn expression(text: &str, resolve: Resolve) -> Result<Expr, String> {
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

/// Cuts at the commas outside texts and brackets.
fn list(text: &str) -> Vec<&str> {
    let (mut out, mut from, mut depth, mut quoted, mut escaped) = (vec![], 0, 0, false, false);
    for (i, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '(' | '[' if !quoted => depth += 1,
            ')' | ']' if !quoted => depth -= 1,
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

impl ActorDef {
    fn named(&self, n: &str) -> Option<Named> {
        let at = |names: &[String]| names.iter().position(|l| l == n);
        if let Some(slot) = at(&self.locals) {
            return Some(Named::Value(Expr::Local(slot)));
        }
        if let Some(slot) = at(&self.local_lists) {
            return Some(Named::List(Place::Local(slot)));
        }
        self.state(0, n)
    }
    /// A name of its state, for the actor number `id`.
    fn state(&self, id: usize, n: &str) -> Option<Named> {
        if let Some(var) = self.vars.iter().position(|(v, _)| v == n) {
            return Some(Named::Value(Expr::State(id, var)));
        }
        let list = self.lists.iter().position(|(l, _)| l == n)?;
        Some(Named::List(Place::State(id, list)))
    }
    fn expr(&self, text: &str) -> Result<Expr, String> {
        expression(text, &|n| self.named(n))
    }
    fn exprs(&self, text: &str) -> Result<Vec<Expr>, String> {
        list(text).iter().map(|v| self.expr(v)).collect()
    }
    fn parts(&self, text: &str) -> Result<Vec<Part>, String> {
        let part = |part: &&str| {
            if part.starts_with('"') {
                return quoted(part).map(Part::Text);
            }
            match split(part) {
                ("bool", e) => self.expr(e).map(Part::Bool),
                ("text", e) => self.expr(e).map(Part::Word),
                _ => self.expr(part).map(Part::Number),
            }
        };
        list(text).iter().map(part).collect()
    }
    /// The slot of a local, which the first use declares.
    fn slot(&mut self, text: &str) -> Result<usize, String> {
        let text = name(text)?;
        match self.named(&text) {
            Some(Named::Value(Expr::Local(slot))) => Ok(slot),
            Some(Named::Value(_)) => Err(format!("{text} is a state variable; use set")),
            Some(Named::List(_)) => Err(format!("{text} is a list")),
            None => {
                self.locals.push(text);
                Ok(self.locals.len() - 1)
            }
        }
    }
    fn slots(&mut self, text: &str) -> Result<Vec<usize>, String> {
        text.split_whitespace().map(|n| self.slot(n)).collect()
    }
    fn place(&mut self, text: &str, declares: bool) -> Result<Place, String> {
        let text = name(text)?;
        match self.named(&text) {
            Some(Named::List(place)) => Ok(place),
            Some(Named::Value(_)) => Err(format!("{text} is not a list")),
            None if declares => {
                self.local_lists.push(text);
                Ok(Place::Local(self.local_lists.len() - 1))
            }
            None => Err(format!("unknown list {text}")),
        }
    }
}

/// An open block, with the jump that its end completes.
enum Block {
    If(usize),
    Else(usize),
    Task(usize),
}

#[derive(Default)]
struct Reader {
    ids: BTreeMap<String, usize>,
    open: Vec<Block>,
    labels: BTreeMap<String, usize>,
    /// The line, the instruction and the label it names.
    gotos: Vec<(usize, usize, String)>,
    /// The line, the actor and how many values are sent to it or start it.
    sends: Vec<(usize, usize, usize)>,
    spawns: Vec<(usize, usize, usize)>,
    line: usize,
}

const HERE: usize = usize::MAX;

impl Reader {
    fn id(&self, name: &str) -> Result<usize, String> {
        let id = self.ids.get(name).copied();
        id.ok_or(format!("unknown actor {name}"))
    }
    /// `NAME`, or `NAME@NUMBER` for an actor that was started on the way.
    fn target(&self, actor: &ActorDef, text: &str) -> Result<Target, String> {
        let (kind, number) = match text.split_once('@') {
            Some((kind, number)) => (kind, Some(actor.expr(number)?)),
            None => (text, None),
        };
        let def = match kind {
            "" => None,
            kind => Some(self.id(kind)?),
        };
        Ok(Target { def, number })
    }
    fn goto(&mut self, actor: &ActorDef, label: &str) -> Result<usize, String> {
        self.gotos.push((self.line, actor.code.len(), name(label)?));
        Ok(HERE)
    }
    /// `DEPTH LABEL`, where a failed task of a block sends this code.
    fn stops<'a>(
        &mut self,
        actor: &ActorDef,
        text: &'a str,
    ) -> Result<((u32, usize), &'a str), String> {
        let (depth, more) = split(text);
        let (label, more) = split(more);
        let depth = depth.parse().map_err(|_| format!("bad depth {depth}"))?;
        self.gotos
            .push((self.line, actor.code.len(), format!("?{}", name(label)?)));
        Ok(((depth, HERE), more))
    }
    /// `else LABEL NAME...`, where a failure goes and what gets its values.
    fn other(
        &mut self,
        actor: &mut ActorDef,
        text: Option<&str>,
    ) -> Result<Option<(usize, Vec<usize>)>, String> {
        let Some(text) = text else { return Ok(None) };
        let (label, slots) = split(text.trim());
        let slots = actor.slots(slots)?;
        Ok(Some((self.goto(actor, label)?, slots)))
    }

    /// One line of code. `None` ends the code.
    fn op(&mut self, actor: &mut ActorDef, text: &str) -> Result<Option<()>, String> {
        let (word, rest) = split(text);
        let (first, more) = split(rest);
        let (before, other) = match rest.split_once("else ") {
            Some((before, other)) => (before.trim(), Some(other)),
            None => (rest, None),
        };
        let bare = ["drain", "may-fail", "else", "end", "quit"];
        if bare.contains(&word) && !rest.is_empty() {
            return Err(format!("{word} takes nothing after it"));
        }
        let scope = |text: &str| -> Result<u32, String> {
            match text {
                "" => Ok(0),
                n => n.parse().map_err(|_| format!("bad scope {n}")),
            }
        };
        let wait = |waits| {
            Op::Await(Await {
                waits,
                interrupt: Interrupt::Drop,
                stops: None,
                told: None,
            })
        };
        let op = match word {
            "let" => {
                let value = actor.expr(more)?;
                Op::Let(actor.slot(first)?, value)
            }
            "set" => {
                let slot = actor.vars.iter().position(|(v, _)| v == first);
                let slot = slot.ok_or(format!("{first} is not a state variable"))?;
                Op::Set(slot, actor.expr(more)?)
            }
            "new" => {
                let values = actor.exprs(more)?;
                Op::List(actor.place(first, true)?, Change::New(values))
            }
            "copy" => {
                let from = actor.place(more, false)?;
                Op::List(actor.place(first, true)?, Change::Copy(from))
            }
            "push" => {
                let value = actor.expr(more)?;
                Op::List(actor.place(first, false)?, Change::Push(value))
            }
            "put" => {
                let values = actor.exprs(more)?;
                let [at, value] = <[Expr; 2]>::try_from(values)
                    .map_err(|_| "expected: put LIST POSITION, VALUE")?;
                Op::List(actor.place(first, false)?, Change::Put(at, value))
            }
            "pop" => {
                let slot = actor.slot(more)?;
                Op::List(actor.place(first, false)?, Change::Pop(slot))
            }
            "send" | "try-send" => {
                let (answer, first, more) = match word {
                    "send" => (None, first, more),
                    _ => {
                        let (to, values) = split(more);
                        (Some(actor.slot(first)?), to, values)
                    }
                };
                let target = self.target(actor, first)?;
                let values = actor.exprs(more)?;
                let def = target.def.ok_or("a send needs the kind of its actor")?;
                self.sends.push((self.line, def, values.len()));
                Op::Send(target, values, answer)
            }
            "spawn" => {
                let (kind, values) = split(more);
                let (kind, values) = (self.id(kind)?, actor.exprs(values)?);
                self.spawns.push((self.line, kind, values.len()));
                Op::Spawn(actor.slot(first)?, kind, values)
            }
            "print" => Op::Print(actor.parts(rest)?),
            "join" => {
                let parts = actor.parts(more)?;
                Op::Join(actor.slot(first)?, parts)
            }
            "label" => {
                if self.labels.insert(name(rest)?, actor.code.len()).is_some() {
                    return Err(format!("label {rest} is declared twice"));
                }
                return Ok(Some(()));
            }
            "goto" => Op::Jump(self.goto(actor, rest)?),
            // Where an error of the arithmetic goes, and what is told which one.
            "handler" if rest == "none" => Op::Handler(None),
            "handler" => {
                let slot = actor.slot(more)?;
                Op::Handler(Some((self.goto(actor, first)?, slot)))
            }
            "if" => {
                self.open.push(Block::If(actor.code.len()));
                Op::UnlessJump(actor.expr(rest)?, HERE)
            }
            "task" => {
                let slot = actor.slot(first)?;
                let at = actor.code.len();
                let (scoped, stops) = split(more);
                let stops = match split(stops) {
                    ("", _) => None,
                    ("stops", place) => Some(self.stops(actor, place)?.0),
                    _ => return Err("expected: task X [SCOPE [stops DEPTH LABEL]]".into()),
                };
                (actor.code).push(Op::Fork(slot, at + 2, scope(scoped)?, stops));
                self.open.push(Block::Task(at + 1));
                Op::Jump(HERE)
            }
            "stop" => Op::Stop(self.target(actor, rest)?),
            "stop-newest" => Op::SealNewest(actor.slot(rest)?),
            "hand" => Op::Hand(actor.slot(first)?, scope(more)?),
            "open" => Op::Open(scope(first)?, scope(more)?),
            "close" => {
                let (last, value) = split(more);
                Op::Close(scope(first)?, actor.expr(value)?, scope(last)?)
            }
            "forget" => Op::Forget(scope(rest)?),
            "keep" => Op::Keep(actor.slot(first)?, scope(more)?),
            "cancel" => Op::CancelTask(actor.slot(rest)?),
            "cancel-tasks" => Op::CancelTasks(scope(rest)?),
            "done" => wait(Waits::Done(self.target(actor, rest)?)),
            "drain" => wait(Waits::Drain),
            "await" => {
                let (waits, kept) = match before.strip_suffix("kept") {
                    Some(waits) => (waits.trim(), true),
                    None => (before, false),
                };
                let (stops, waits) = match split(waits) {
                    ("stops", place) => {
                        let (stops, waits) = self.stops(actor, place)?;
                        (Some(stops), waits)
                    }
                    _ => (None, waits),
                };
                let (what, of) = split(waits);
                let (of, told) = match of.split_once(" told ") {
                    Some((of, slots)) => {
                        let slots = actor.slots(slots)?;
                        let [how, text] = slots[..] else {
                            return Err("expected: told X TEXT".into());
                        };
                        (of, Some((how, text)))
                    }
                    None => (of, None),
                };
                let waits = match what {
                    "" => Waits::Nothing,
                    "ready" => Waits::Ready(self.target(actor, of)?),
                    "done" => Waits::Done(self.target(actor, of)?),
                    "drain" if of.is_empty() => Waits::Drain,
                    "task" => Waits::Join(actor.slot(of)?),
                    "tasks" => Waits::Tasks(scope(of)?),
                    _ => return Err(format!("await takes no {waits}")),
                };
                let interrupt = match other {
                    Some(_) if kept => return Err("an await is kept or has an else".into()),
                    Some(label) => Interrupt::Goto(self.goto(actor, label)?),
                    None if kept => Interrupt::Keep,
                    None => Interrupt::Drop,
                };
                Op::Await(Await {
                    waits,
                    interrupt,
                    stops,
                    told,
                })
            }
            "take" => {
                let (task, slots) = split(before);
                let (task, slots) = (actor.slot(task)?, actor.slots(slots)?);
                Op::Take(task, slots, self.other(actor, other)?)
            }
            "hear" => Op::Hear(scope(before)?, self.other(actor, other)?),
            "give" => Op::Give(actor.exprs(rest)?),
            "throw" => Op::Throw(actor.exprs(rest)?),
            "quit" => Op::Quit,
            "fail" if rest.is_empty() => Op::Fail(None),
            "fail" => Op::Fail(Some(actor.expr(rest)?)),
            "may-fail" => Op::MayFail,
            "else" => {
                let here = actor.code.len();
                match self.open.pop() {
                    Some(Block::If(at)) => patch(&mut actor.code[at], here + 1),
                    Some(Block::Else(_)) => return Err("second else".into()),
                    _ => return Err("else without if".into()),
                }
                self.open.push(Block::Else(here));
                Op::Jump(HERE)
            }
            "end" => match self.open.pop() {
                Some(Block::If(at) | Block::Else(at)) => {
                    let here = actor.code.len();
                    patch(&mut actor.code[at], here);
                    return Ok(Some(()));
                }
                Some(Block::Task(at)) => {
                    let here = actor.code.len();
                    patch(&mut actor.code[at], here + 1);
                    Op::Give(vec![])
                }
                None => {
                    actor.code.push(Op::Give(vec![]));
                    for (line, at, label) in self.gotos.drain(..) {
                        let (stops, label) = match label.strip_prefix('?') {
                            Some(label) => (true, label),
                            None => (false, label.as_str()),
                        };
                        let to = self.labels.get(label);
                        let to = *to.ok_or(format!("line {line} goes to unknown label {label}"))?;
                        match &mut actor.code[at] {
                            Op::Await(Await { stops: edge, .. }) | Op::Fork(.., edge) if stops => {
                                edge.as_mut().expect("an edge").1 = to;
                            }
                            op => patch(op, to),
                        }
                    }
                    self.labels.clear();
                    return Ok(None);
                }
            },
            _ => return Err(format!("unknown instruction {word}")),
        };
        actor.code.push(op);
        Ok(Some(()))
    }
}

/// Completes the jump of an instruction.
fn patch(op: &mut Op, here: usize) {
    match op {
        Op::UnlessJump(_, to) | Op::Jump(to) => *to = here,
        Op::Handler(Some((to, _))) => *to = here,
        Op::Take(_, _, Some((to, _))) | Op::Hear(_, Some((to, _))) => *to = here,
        Op::Await(Await {
            interrupt: Interrupt::Goto(to),
            ..
        }) => *to = here,
        _ => unreachable!("an instruction without a jump"),
    }
}

const HEAD: &str = "expected: actor NAME serial|concurrent [mailbox N] [started|program]";

fn head(rest: &str) -> Result<ActorDef, String> {
    let fields: Vec<&str> = rest.split_whitespace().collect();
    let (name, mut more) = fields.split_first().ok_or(HEAD)?;
    let mut actor = ActorDef {
        name: (*name).into(),
        limit: 1,
        mailbox: 512,
        started: false,
        at_once: false,
        vars: vec![],
        lists: vec![],
        values: vec![],
        locals: vec![],
        local_lists: vec![],
        code: vec![],
        receive: HERE,
        starting: None,
        stopping: None,
    };
    actor.limit = match more.split_first() {
        Some((&"serial", rest)) => {
            more = rest;
            1
        }
        Some((&"concurrent", rest)) => {
            more = rest;
            64
        }
        _ => return Err(HEAD.into()),
    };
    if let ["mailbox", size, ..] = more {
        let size = size.parse().ok().filter(|n| *n > 0);
        actor.mailbox = size.ok_or("bad mailbox size")?;
        more = &more[2..];
    }
    match more {
        [] => {}
        ["started"] => actor.started = true,
        ["program"] => actor.at_once = true,
        _ => return Err(HEAD.into()),
    }
    Ok(actor)
}

pub(super) fn parse(input: &str) -> Result<Model, String> {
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
    let mut reader = Reader::default();
    // Names first, so a send can name an actor declared later.
    for (line, text) in &lines {
        if let ("actor", rest) = split(text) {
            let id = name(split(rest).0).map_err(|e| fail(*line, e))?;
            let next = reader.ids.len();
            if reader.ids.insert(id.clone(), next).is_some() {
                return Err(fail(*line, format!("actor {id} is declared twice")));
            }
        }
    }
    let mut model = Model {
        actors: Vec::new(),
        first: Vec::new(),
        mail: Vec::new(),
        texts: BTreeMap::new(),
        known: Default::default(),
        joined: Default::default(),
        outputs: false,
        invariants: Vec::new(),
        at_commit: true,
        commit_at_await: true,
        cancel: false,
        fewer: false,
        restarts: None,
        limited: false,
        causes: false,
        states: DEFAULT_STATES,
    };
    let mut pending = Vec::new();
    let mut inside = false;
    for &(line, text) in &lines[1..] {
        reader.line = line;
        let result = if inside {
            let actor = model.actors.last_mut().expect("the code of an actor");
            reader.op(actor, text).map(|more| inside = more.is_some())
        } else {
            record(&mut model, &mut reader, &mut pending, text).map(|code| inside = code)
        };
        result.map_err(|e| fail(line, e))?;
    }
    if inside {
        return Err("the last receive has no end".into());
    }
    if let Some(actor) = model.actors.iter().find(|a| a.receive == HERE) {
        return Err(format!("actor {} has no receive", actor.name));
    }
    if !model.commit_at_await && model.actors.iter().any(|a| a.limit != 1) {
        return Err(
            "commit at-end needs every actor to be serial: overlapping receives share one state"
                .into(),
        );
    }
    if model.fewer && (model.cancel || !model.commit_at_await) {
        return Err("fewer states needs commit at-await and no cancel".into());
    }
    let mut count = 0;
    for actor in &model.actors {
        model.first.push((!actor.started).then_some(count));
        count += usize::from(!actor.started);
    }
    for (line, target, count) in reader.sends {
        let (name, values) = (
            &model.actors[target].name,
            model.actors[target].values.len(),
        );
        if values != count {
            return Err(fail(
                line,
                format!("a message to {name} has {values} values"),
            ));
        }
    }
    for (line, target, count) in reader.spawns {
        let actor = &model.actors[target];
        let values = actor.starting.as_ref().map_or(0, |s| s.1.len() - 1);
        if !actor.started || values != count {
            let text = format!("{} is not an actor started with {count} values", actor.name);
            return Err(fail(line, text));
        }
    }
    if let Some(first) = model.actors.iter().find(|a| !a.started) {
        if first.starting.as_ref().is_some_and(|s| s.1.len() > 1) {
            return Err(format!(
                "nothing gives {} the values it starts with",
                first.name
            ));
        }
    }
    for (number, text) in &model.texts {
        let mut known = model.known.borrow_mut();
        known.entry(text.clone()).or_insert(*number);
    }
    if pending.is_empty() && !model.outputs {
        return Err("nothing to check: add an invariant or outputs".into());
    }
    for (line, text) in pending {
        let started = std::cell::Cell::new(None);
        let resolve = |n: &str| {
            let (actor, var) = n.split_once('.')?;
            let id = *reader.ids.get(actor)?;
            if model.actors[id].started && started.replace(Some(id)).is_some_and(|was| was != id) {
                return None;
            }
            model.actors[id].state(id, var)
        };
        let expr = expression(&text, &resolve).map_err(|e| fail(line, e))?;
        let each = started.get();
        model.invariants.push(Invariant { text, expr, each });
    }
    for (id, actor) in model.actors.iter().enumerate() {
        let mail = model.mail.iter().filter(|(t, _)| *t == id).count();
        if mail > actor.mailbox || (mail > 0 && actor.started) {
            return Err(format!(
                "more starting mail than the mailbox of {} holds",
                actor.name
            ));
        }
    }
    let mut code = model.actors.iter().flat_map(|actor| &actor.code);
    model.causes = code.any(|op| matches!(op, Op::Await(Await { told: Some(_), .. })));
    Ok(model)
}

/// A line outside code. True if it opens code.
fn record(
    model: &mut Model,
    reader: &mut Reader,
    pending: &mut Vec<(usize, String)>,
    text: &str,
) -> Result<bool, String> {
    let (word, rest) = split(text);
    match word {
        "actor" => model.actors.push(head(rest)?),
        "var" | "list" => {
            let (var, value) = split(rest);
            let var = name(var)?;
            let values = numbers(value).filter(|v| word == "list" || v.len() == 1);
            let values = values.ok_or(format!("expected: {word} NAME NUMBER"))?;
            let actor = model.actors.last_mut();
            let actor = actor.ok_or(format!("{word} outside an actor"))?;
            if !actor.code.is_empty() {
                return Err(format!("{word} after receive"));
            }
            if actor.named(&var).is_some() {
                return Err(format!("{var} is declared twice"));
            }
            if word == "list" {
                actor.lists.push((var, values));
            } else {
                actor.vars.push((var, values[0]));
            }
        }
        "starting" | "receive" => {
            let actor = model.actors.last_mut();
            let actor = actor.ok_or(format!("{word} outside an actor"))?;
            let before = actor.locals.len();
            let mut slots = vec![];
            for value in rest.split_whitespace() {
                let slot = actor.slot(value)?;
                if slots.contains(&slot) || (word == "starting" && slot < before) {
                    return Err(format!("{value} is declared twice"));
                }
                slots.push(slot);
            }
            if slots.is_empty() {
                return Err(format!("expected: {word} NAME..."));
            }
            if word == "starting" {
                if !actor.code.is_empty() {
                    return Err("starting comes once, before receive".into());
                }
                actor.starting = Some((0, slots));
            } else {
                if actor.receive != HERE {
                    return Err("an actor has one receive".into());
                }
                actor.receive = actor.code.len();
                actor.values = slots;
            }
            return Ok(true);
        }
        "stopping" if rest.is_empty() => {
            let actor = model.actors.last_mut().ok_or("stopping outside an actor")?;
            if actor.receive == HERE || actor.stopping.is_some() {
                return Err("stopping comes once, after receive".into());
            }
            actor.stopping = Some(actor.code.len());
            return Ok(true);
        }
        "mail" => {
            let (target, value) = split(rest);
            let target = reader.id(target)?;
            let value = numbers(value).ok_or("expected: mail ACTOR NUMBER, ...")?;
            reader.sends.push((reader.line, target, value.len()));
            model.mail.push((target, value));
        }
        "invariant" => pending.push((reader.line, rest.to_string())),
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
        "fewer" if rest == "states" => model.fewer = true,
        "text" => {
            let (number, text) = split(rest);
            let number = number.parse();
            let number = number.map_err(|_| "expected: text NUMBER \"...\"")?;
            if model.texts.insert(number, quoted(text)?).is_some() {
                return Err(format!("text {number} is declared twice"));
            }
        }
        "cleanup" if rest == "limit" => model.limited = true,
        "restarts" => {
            model.restarts = Some(rest.parse().map_err(|_| "expected: restarts NUMBER")?);
        }
        "outputs" if rest.is_empty() => model.outputs = true,
        "states" => {
            let states = rest.parse().ok();
            let states = states.filter(|n| (1..=MAX_STATES).contains(n));
            model.states = states.ok_or(format!("states must be 1 to {MAX_STATES}"))?;
        }
        _ => return Err(format!("unknown record {word}")),
    }
    Ok(false)
}
