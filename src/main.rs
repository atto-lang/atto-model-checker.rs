mod input;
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
    if !args.is_empty() {
        eprintln!("unexpected arguments");
        return ExitCode::from(2);
    }
    let result = input::text(io::stdin().lock(), 1024 * 1024)
        .map_err(|error| format!("stdin: {error}"))
        .and_then(|input| run(&input, &args));
    match result {
        Ok(output) => {
            use std::io::Write;
            match std::io::stdout().lock().write_all(output.as_bytes()) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) if error.kind() == std::io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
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
    fn rejects_bad_input() {
        assert!(run("edge a b", &[]).is_err());
    }
}
