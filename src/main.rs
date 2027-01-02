mod actors;
mod input;
mod mail_queues;
mod wait_dependencies;
use std::io;
use std::process::ExitCode;

fn rows(input: &str) -> impl Iterator<Item = (usize, Vec<&str>)> {
    input.lines().enumerate().filter_map(|(i, line)| {
        let line = line.trim();
        (!line.is_empty() && !line.starts_with('#'))
            .then(|| (i + 1, line.split_ascii_whitespace().collect()))
    })
}

use std::collections::{BTreeMap, BTreeSet, VecDeque};
fn run(input: &str, _args: &[String]) -> Result<String, String> {
    let mut root = None;
    let mut edges = BTreeMap::<&str, BTreeSet<&str>>::new();
    let mut unsafe_states = BTreeSet::new();
    for (line, f) in rows(input) {
        match f.as_slice() {
            ["start", name] if root.is_none() => root = Some(*name),
            ["edge", a, b] => {
                edges.entry(a).or_default().insert(b);
            }
            ["unsafe", name] => {
                unsafe_states.insert(*name);
            }
            _ => return Err(format!("line {line}: invalid state graph record")),
        }
    }
    let root = root.ok_or("missing start")?;
    let mut seen = BTreeMap::from([(root, root)]);
    let mut queue = VecDeque::from([root]);
    while let Some(mut current) = queue.pop_front() {
        if unsafe_states.contains(current) {
            let mut path = vec![current];
            while current != root {
                current = seen[current];
                path.push(current)
            }
            path.reverse();
            return Ok(format!("unsafe: {}\n", path.join(" -> ")));
        }
        if let Some(next) = edges.get(current) {
            for &child in next {
                if let std::collections::btree_map::Entry::Vacant(place) = seen.entry(child) {
                    place.insert(current);
                    queue.push_back(child);
                }
            }
        }
    }
    Ok(format!(
        "safe within supplied graph: {} reachable states\n",
        seen.len()
    ))
}


 // A progress-free reachable cycle is a possible infinite non-progress
 // execution under unrestricted scheduling, not a fairness-aware proof.
 fn liveness(input: &str) -> Result<String, String> {
     let mut root = None;
     let mut edges = BTreeMap::<&str, BTreeSet<&str>>::new();
     let mut terminal = BTreeSet::new();
     let mut progress = BTreeSet::new();
     let mut unsafe_states = BTreeSet::new();
     for (line, f) in rows(input) {
         match f.as_slice() {
             ["start", name] if root.is_none() => root = Some(*name),
             ["edge", a, b] => { edges.entry(a).or_default().insert(b); }
             ["terminal", name] => { terminal.insert(*name); }
             ["progress", name] => { progress.insert(*name); }
             ["unsafe", name] => { unsafe_states.insert(*name); }
             _ => return Err(format!("line {line}: invalid liveness record")),
         }
     }
     let root = root.ok_or("missing start")?;
     if terminal.iter().any(|s| edges.contains_key(s)) {
         return Err("terminal states must not have outgoing edges".into());
     }
     let mut parent = BTreeMap::from([(root, root)]);
     let mut queue = VecDeque::from([root]);
     let mut deadlock = None;
     while let Some(state) = queue.pop_front() {
         if unsafe_states.contains(state) {
             return Ok(format!("unsafe: {}\n", path_to(root, state, &parent).join(" -> ")));
         }
         if let Some(next) = edges.get(state) {
             for &child in next {
                 if let std::collections::btree_map::Entry::Vacant(place) = parent.entry(child) {
                     place.insert(state);
                     queue.push_back(child);
                 }
             }
         } else if !terminal.contains(state) && deadlock.is_none() {
             deadlock = Some(state);
         }
     }
     if let Some(state) = deadlock {
         return Ok(format!("deadlock: {}\n", path_to(root, state, &parent).join(" -> ")));
     }

     // Iterative DFS on the reachable induced graph excluding progress states.
     // Gray nodes are exactly the active stack; a gray edge closes a cycle.
     let mut color = BTreeMap::<&str, u8>::new();
     for &start in parent.keys() {
         if progress.contains(start) || color.contains_key(start) {
             continue;
         }
         color.insert(start, 1);
         let children = |s: &str| {
             edges.get(s).into_iter().flatten().copied()
                 .filter(|n| !progress.contains(n)).collect::<Vec<_>>()
         };
         let mut stack = vec![(start, children(start).into_iter())];
         while let Some((state, next)) = stack.last_mut() {
             let Some(child) = next.next() else {
                 color.insert(*state, 2);
                 stack.pop();
                 continue;
             };
             match color.get(child).copied() {
                 Some(1) => {
                     let mut cycle: Vec<_> = stack.iter().skip_while(|(s, _)| *s != child)
                         .map(|(s, _)| *s).collect();
                     cycle.push(child);
                     return Ok(format!("non-progress cycle: prefix {}; cycle {}\n",
                         path_to(root, child, &parent).join(" -> "), cycle.join(" -> ")));
                 }
                 Some(_) => {}
                 None => {
                     color.insert(child, 1);
                     stack.push((child, children(child).into_iter()));
                 }
             }
         }
     }
     Ok(format!("no unsafe state, nonterminal sink or non-progress cycle within supplied graph: {} reachable states\n", parent.len()))
 }

 fn path_to<'a>(root: &'a str, mut state: &'a str, parent: &BTreeMap<&'a str, &'a str>) -> Vec<&'a str> {
     let mut path = vec![state];
     while state != root {
         state = parent[state];
         path.push(state);
     }
     path.reverse();
     path
 }

fn main() -> ExitCode {
    let args = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().map_err(|_| "arguments must be UTF-8"))
        .collect::<Result<Vec<_>, _>>();
    let args = match args {
        Ok(args) => args,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    if args.first().is_some_and(|arg| arg == "--mail-queues") {
        return match mail_queues::report(&args[1..]) {
            Ok((output, finding)) => {
                print!("{output}");
                ExitCode::from(finding as u8)
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::from(2)
            }
        };
    }
    if !args.is_empty() && args != ["--liveness"] && args != ["--wait-dependencies"]
        && args != ["--actors"] && args != ["--actors", "--check-swaps"]
        && !matches!(args.as_slice(), [a, b, _] if a == "--actors" && b == "--printed") {
        eprintln!("unexpected arguments");
        return ExitCode::from(2);
    }
    let result = input::text(io::stdin().lock(), 1024 * 1024)
        .map_err(|error| format!("stdin: {error}"))
        .and_then(|input| {
            if args.is_empty() {
                run(&input, &args).map(|output| (output, false))
            } else if args == ["--wait-dependencies"] {
                wait_dependencies::analyze(&input)
            } else if args[0] == "--actors" && args.len() == 3 {
                let printed = std::fs::read_to_string(&args[2])
                    .map_err(|error| format!("{}: {error}", args[2]))?;
                actors::check_printed(&input, &printed)
            } else if args[0] == "--actors" {
                actors::check(&input, args.len() == 2)
            } else {
                liveness(&input).map(|output| {
                    let finding = !output.starts_with("no unsafe state,");
                    (output, finding)
                })
            }
        });
    match result {
        Ok((output, finding)) => {
            use std::io::Write;
            match std::io::stdout().lock().write_all(output.as_bytes()) {
                Ok(()) => { if finding { ExitCode::from(1) } else { ExitCode::SUCCESS } },
                Err(error) if error.kind() == std::io::ErrorKind::BrokenPipe => {
                    if args.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(2) }
                },
                Err(error) => {
                    eprintln!("stdout: {error}");
                    ExitCode::from(2)
                }
            }
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn example() {
        assert_eq!(
            run(include_str!("../examples/input.txt"), &[]).unwrap(),
            "unsafe: idle -> waiting -> corrupt\n"
        );
    }
    #[test]
    fn liveness_cases() {
        assert_eq!(liveness("start a\nedge a b\nterminal b").unwrap(),
            "no unsafe state, nonterminal sink or non-progress cycle within supplied graph: 2 reachable states\n");
        assert_eq!(liveness("start a\nedge a b").unwrap(), "deadlock: a -> b\n");
        assert_eq!(liveness("start a\nedge a b\nedge b b\nprogress a").unwrap(),
            "non-progress cycle: prefix a -> b; cycle b -> b\n");
        assert!(liveness("start a\nedge a b\nedge b a\nprogress a").unwrap().starts_with("no unsafe state,"));
        assert!(liveness("start a\nterminal a\nedge x x").unwrap().starts_with("no unsafe state,"));
        assert!(liveness("start a\nterminal a\nedge a a").is_err());
        assert_eq!(liveness("start a\nedge a b\nunsafe b").unwrap(), "unsafe: a -> b\n");
        assert!(liveness("start a\nedge a b\nedge b c\nedge c b\nedge c d\nterminal d").unwrap().contains("cycle b -> c -> b"));
    }

    // Exhaust all three-state directed graphs, progress masks and sink policies.
    // Independent oracle uses transitive closure rather than DFS.
    #[test]
    fn exhaustive_three_state_oracle() {
        let names = ["a", "b", "c"];
        for mask in 0u16..512 {
            let mut edge = [[false; 3]; 3];
            for i in 0..3 {
                for j in 0..3 {
                    edge[i][j] = mask & (1 << (i * 3 + j)) != 0;
                }
            }
            let mut reach = edge;
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        let via = reach[i][k] && reach[k][j];
                        reach[i][j] |= via;
                    }
                }
            }
            for progress_mask in 0u8..8 {
                for allow_sinks in [false, true] {
                    let mut input = String::from("start a\n");
                    let mut deadlock = false;
                    let mut cycle = edge;
                    for i in 0..3 {
                        let p = progress_mask & (1 << i) != 0;
                        if p {
                            input.push_str(&format!("progress {}\n", names[i]));
                        }
                        if !edge[i].iter().any(|&v| v) {
                            if allow_sinks {
                                input.push_str(&format!("terminal {}\n", names[i]));
                            } else if i == 0 || reach[0][i] {
                                deadlock = true;
                            }
                        }
                        for j in 0..3 {
                            if edge[i][j] {
                                input.push_str(&format!("edge {} {}\n", names[i], names[j]));
                            }
                            if p || progress_mask & (1 << j) != 0 {
                                cycle[i][j] = false;
                            }
                        }
                    }
                    for k in 0..3 {
                        for i in 0..3 {
                            for j in 0..3 {
                                let via = cycle[i][k] && cycle[k][j];
                                cycle[i][j] |= via;
                            }
                        }
                    }
                    let cyclic = (0..3).any(|i| (i == 0 || reach[0][i]) && cycle[i][i]);
                    let result = liveness(&input).unwrap();
                    let expected = if deadlock { "deadlock:" } else if cyclic {
                        "non-progress cycle:"
                    } else { "no unsafe state," };
                    assert!(result.starts_with(expected), "{input}: {result}");
                }
            }
        }
    }

    // Validate witness content, not merely the result category. Enumerate
    // all graphs, every valid subset of terminal sinks, progress and unsafe masks.
    #[test]
    fn exhaustive_three_state_witnesses() {
        let names = ["a", "b", "c"];
        let mut cases = 0;
        for mask in 0u16..512 {
            let edge: [[bool; 3]; 3] = std::array::from_fn(|i|
                std::array::from_fn(|j| mask & (1 << (i * 3 + j)) != 0));
            let sinks = (0..3).fold(0u8, |m, i|
                if edge[i].iter().any(|&x| x) { m } else { m | (1 << i) });
            let mut reach = edge;
            for k in 0..3 { for i in 0..3 { for j in 0..3 {
                let via = reach[i][k] && reach[k][j];
                reach[i][j] |= via;
            }}}
            let reachable = |i: usize| i == 0 || reach[0][i];
            for terminal in 0u8..8 {
                if terminal & !sinks != 0 { continue; }
                for progress in 0u8..8 {
                    let mut cycle = edge;
                    for i in 0..3 { for j in 0..3 {
                        if progress & ((1 << i) | (1 << j)) != 0 {
                            cycle[i][j] = false;
                        }
                    }}
                    for k in 0..3 { for i in 0..3 { for j in 0..3 {
                        let via = cycle[i][k] && cycle[k][j];
                        cycle[i][j] |= via;
                    }}}
                    for unsafe_mask in 0u8..8 {
                        let mut input = String::from("start a\n");
                        for i in 0..3 {
                            for (label, bits) in [("terminal", terminal), ("progress", progress), ("unsafe", unsafe_mask)] {
                                if bits & (1 << i) != 0 {
                                    input.push_str(&format!("{label} {}\n", names[i]));
                                }
                            }
                            for j in 0..3 {
                                if edge[i][j] { input.push_str(&format!("edge {} {}\n", names[i], names[j])); }
                            }
                        }
                        let unsafe_reachable = (0..3).any(|i| reachable(i) && unsafe_mask & (1 << i) != 0);
                        let deadlock = (0..3).any(|i| reachable(i) && sinks & (1 << i) != 0 && terminal & (1 << i) == 0);
                        let cyclic = (0..3).any(|i| reachable(i) && cycle[i][i]);
                        let result = liveness(&input).unwrap();
                        let path = |s: &str| -> Vec<usize> {
                            let p: Vec<_> = s.trim_end().split(" -> ").map(|name|
                                names.iter().position(|&n| n == name).expect("unknown witness vertex")).collect();
                            assert!(!p.is_empty());
                            assert!(p.windows(2).all(|w| edge[w[0]][w[1]]), "{input}: {result}");
                            p
                        };
                        if unsafe_reachable {
                            let p = path(result.strip_prefix("unsafe: ").expect("unsafe witness"));
                            assert_eq!(p[0], 0);
                            assert_ne!(unsafe_mask & (1 << *p.last().unwrap()), 0);
                        } else if deadlock {
                            let p = path(result.strip_prefix("deadlock: ").expect("deadlock witness"));
                            assert_eq!(p[0], 0);
                            let end = 1 << *p.last().unwrap();
                            assert_ne!(sinks & end, 0);
                            assert_eq!(terminal & end, 0);
                        } else if cyclic {
                            let (prefix, loop_text) = result.strip_prefix("non-progress cycle: prefix ")
                                .expect("cycle witness").split_once("; cycle ").expect("cycle separator");
                            let p = path(prefix);
                            let c = path(loop_text);
                            assert_eq!(p[0], 0);
                            assert_eq!(p.last(), c.first());
                            assert!(c.len() >= 2 && c.first() == c.last());
                            assert!(c.iter().all(|&i| progress & (1 << i) == 0));
                        } else {
                            let count = (0..3).filter(|&i| reachable(i)).count();
                            assert_eq!(result, format!("no unsafe state, nonterminal sink or non-progress cycle within supplied graph: {count} reachable states\n"));
                        }
                        cases += 1;
                    }
                }
            }
        }
        assert_eq!(cases, 46_656);
    }

    // Model two actors incrementing a shared counter. Each actor has a
    // program counter and private snapshot. No simultaneous memory access
    // is required: a stale snapshot can violate the application invariant.
    #[test]
    fn logical_race_in_serialized_read_modify_write() {
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
        struct State {
            pc: [u8; 2],
            snapshot: [u8; 2],
            value: u8,
        }
        fn graph(atomic: bool) -> String {
            let initial = State { pc: [0, 0], snapshot: [0, 0], value: 0 };
            let mut ids = BTreeMap::from([(initial, 0usize)]);
            let mut queue = VecDeque::from([initial]);
            let mut graph = String::from("start s0\n");
            while let Some(state) = queue.pop_front() {
                let id = ids[&state];
                if state.pc == [2, 2] {
                    graph.push_str(&format!("terminal s{id}\n"));
                    if state.value != 2 {
                        graph.push_str(&format!("unsafe s{id}\n"));
                    }
                }
                for actor in 0..2 {
                    if state.pc[actor] == 2 { continue; }
                    let mut next = state;
                    if atomic {
                        next.value += 1;
                        next.pc[actor] = 2;
                    } else if state.pc[actor] == 0 {
                        next.snapshot[actor] = state.value;
                        next.pc[actor] = 1;
                    } else {
                        next.value = state.snapshot[actor] + 1;
                        next.pc[actor] = 2;
                    }
                    let next_id = ids.len();
                    let child = *ids.entry(next).or_insert_with(|| {
                        queue.push_back(next);
                        next_id
                    });
                    graph.push_str(&format!("edge s{id} s{child}\n"));
                }
            }
            graph
        }
        assert!(liveness(&graph(false)).unwrap().starts_with("unsafe:"));
        assert!(liveness(&graph(true)).unwrap().starts_with("no unsafe state,"));
    }
    #[test]
    fn rejects_bad_input() {
        assert!(run("edge a b", &[]).is_err());
    }
}
