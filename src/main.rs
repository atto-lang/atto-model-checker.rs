use std::io::{self, Read};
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

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut input = String::new();
    let result = io::stdin()
        .read_to_string(&mut input)
        .map_err(|error| format!("stdin: {error}"))
        .and_then(|_| run(&input, &args));
    match result {
        Ok(output) => {
            print!("{output}");
            ExitCode::SUCCESS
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
    fn rejects_bad_input() {
        assert!(run("edge a b", &[]).is_err());
    }
}
