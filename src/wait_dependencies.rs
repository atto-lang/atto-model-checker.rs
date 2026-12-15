//! Bounded monotone one-shot AND/OR completion abstraction.
//! A clause is a conjunction; clauses for one node are alternatives.
//! Not a runtime wait graph, fairness proof, or compiler-effect attestation.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_NODES: usize = 4096;
const MAX_CLAUSES: usize = 16384;
const MAX_REFERENCES: usize = 65536;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind { Wait, External, Settled }

fn valid_id(id: &str) -> bool {
    !id.is_empty() && id.len() <= 128
        && id.bytes().all(|b| b.is_ascii_alphanumeric() || b"_.:-".contains(&b))
}

fn closure(kinds: &[Kind], clauses: &[(usize, Vec<usize>)], optimistic: bool) -> Vec<bool> {
    let mut reverse = vec![Vec::<usize>::new(); kinds.len()];
    let mut remaining = Vec::with_capacity(clauses.len());
    let mut done = vec![false; kinds.len()];
    let mut queue = VecDeque::new();
    fn mark(id: usize, done: &mut [bool], queue: &mut VecDeque<usize>) {
        if !done[id] {
            done[id] = true;
            queue.push_back(id);
        }
    }
    for (id, kind) in kinds.iter().enumerate() {
        if *kind == Kind::Settled || (optimistic && *kind == Kind::External) {
            mark(id, &mut done, &mut queue);
        }
    }
    for (index, (owner, deps)) in clauses.iter().enumerate() {
        remaining.push(deps.len());
        for &dep in deps {
            reverse[dep].push(index);
        }
        if deps.is_empty() {
            mark(*owner, &mut done, &mut queue);
        }
    }
    // Each node is enqueued once and each prerequisite occurrence is
    // discharged once. No recursion or graph-size-dependent stack usage.
    while let Some(id) = queue.pop_front() {
        for &clause in &reverse[id] {
            remaining[clause] -= 1;
            if remaining[clause] == 0 {
                mark(clauses[clause].0, &mut done, &mut queue);
            }
        }
    }
    done
}

/// Returns an explicit classification and whether any dependency is
/// conditional or unresolved. Even all-possible is not inevitable completion.
pub(super) fn analyze(input: &str) -> Result<(String, bool), String> {
    let mut nodes = BTreeMap::new();
    let mut raw = Vec::new();
    let mut references = 0usize;
    for (line, row) in super::rows(input) {
        let bad = || format!("line {line}: invalid wait-dependency record");
        match row.as_slice() {
            [kind @ ("node" | "external" | "settled"), id] if valid_id(id) => {
                let kind = match *kind {
                    "node" => Kind::Wait,
                    "external" => Kind::External,
                    _ => Kind::Settled,
                };
                if nodes.len() >= MAX_NODES || nodes.insert(*id, kind).is_some() {
                    return Err(bad());
                }
            }
            ["alt", owner, deps @ ..] if valid_id(owner) => {
                if raw.len() >= MAX_CLAUSES || deps.len() > MAX_REFERENCES - references {
                    return Err(bad());
                }
                references += deps.len();
                let unique: BTreeSet<_> = deps.iter().copied().collect();
                if unique.len() != deps.len() || !deps.iter().all(|x| valid_id(x)) {
                    return Err(bad());
                }
                raw.push((*owner, unique));
            }
            _ => return Err(bad()),
        }
    }
    if nodes.is_empty() {
        return Err("missing declared participants".into());
    }
    let ids: BTreeMap<_, _> = nodes.keys().enumerate().map(|(i, &name)| (name, i)).collect();
    let kinds: Vec<_> = nodes.values().copied().collect();
    let mut unique = BTreeSet::new();
    let mut clauses = Vec::new();
    for (owner, deps) in raw {
        let &index = ids.get(owner).ok_or("undeclared alternative owner")?;
        if kinds[index] != Kind::Wait {
            return Err("alternative owner must be a wait node".into());
        }
        let dependencies = deps.iter().map(|&id| ids.get(id).copied()
            .ok_or("undeclared prerequisite")).collect::<Result<Vec<_>, _>>()?;
        if !unique.insert((index, dependencies.clone())) {
            return Err("duplicate alternative".into());
        }
        clauses.push((index, dependencies));
    }
    let known = closure(&kinds, &clauses, false);
    let optimistic = closure(&kinds, &clauses, true);
    let mut out = String::from("monotone possible completion only; no fairness or runtime proof\n");
    let mut finding = false;
    for (name, id) in ids {
        let status = if known[id] {
            "possible"
        } else if optimistic[id] {
            finding = true;
            "external-dependent"
        } else {
            finding = true;
            "unresolved-even-if-external-settles"
        };
        out.push_str(&format!("{name}: {status}\n"));
    }
    Ok((out, finding))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_alternatives_and_unknown_environment() {
        let (out, finding) = analyze(
            "node a\nnode b\nnode c\nnode d\nexternal e\nsettled f\nalt a b\nalt a e\nalt b a\nalt c c f\nalt d\n"
        ).unwrap();
        assert!(finding);
        for line in [
            "a: external-dependent", "b: external-dependent",
            "c: unresolved-even-if-external-settles", "d: possible",
            "e: external-dependent", "f: possible",
        ] {
            assert!(out.lines().any(|x| x == line), "{out}");
        }
        let (_, finding) = analyze("node a\nnode b\nalt a b\nalt a\nalt b a").unwrap();
        assert!(!finding);
    }

    #[test]
    fn malformed_and_duplicate_inputs_fail_closed() {
        for text in [
            "", "node a\nnode a", "node a\nalt a b",
            "node a\nalt b a", "external a\nalt a",
            "node a\nalt a a a", "node a\nalt a\nalt a",
            "node a\nunknown a", "node invalid/id",
        ] {
            assert!(analyze(text).is_err(), "{text}");
        }
        let oversized = (0..=MAX_NODES).map(|i| format!("node n{i}\n")).collect::<String>();
        assert!(analyze(&oversized).is_err());
    }

    #[test]
    fn all_three_node_graphs_agree_with_independent_round_oracle() {
        // Up to two distinct alternatives per node, all subsets of 3 nodes.
        let mut choices = vec![Vec::<usize>::new()];
        for a in 0..8 {
            choices.push(vec![a]);
            for b in a+1..8 { choices.push(vec![a, b]); }
        }
        let mut count = 0;
        for a in &choices {
            for b in &choices {
                for c in &choices {
                    let clauses: Vec<_> = [a,b,c].into_iter().enumerate().flat_map(|(i, xs)|
                        xs.iter().map(move |&mask| (i, (0..3).filter(|j| mask & (1 << *j) != 0).collect::<Vec<_>>()))
                    ).collect();
                    for seed in 0..8 {
                        let kinds: Vec<_> = (0..3).map(|i|
                            if seed & (1 << i) != 0 { Kind::External } else { Kind::Wait }).collect();
                        // External nodes are not allowed alternatives by the parser.
                        let valid: Vec<_> = clauses.iter().filter(|(i, _)| kinds[*i] == Kind::Wait).cloned().collect();
                        for optimistic in [false,true] {
                            let mut expected = if optimistic { seed } else { 0 };
                            loop {
                                let mut next = expected;
                                for (owner, deps) in &valid {
                                    if deps.iter().all(|j| expected & (1 << *j) != 0) {
                                        next |= 1 << *owner;
                                    }
                                }
                                if next == expected { break; }
                                expected = next;
                            }
                            let got = closure(&kinds, &valid, optimistic);
                            assert_eq!(got, (0..3).map(|i| expected & (1 << i) != 0).collect::<Vec<_>>());
                            count += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(count, 810448);
    }
}
