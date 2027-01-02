use std::io::Write;
use std::process::{Command, Output, Stdio};

fn invoke(args: &[&str], input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_atto-model-checker"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch tool");
    if let Err(error) = child
        .stdin
        .take()
        .expect("pipe stdin")
        .write_all(input.as_bytes())
    {
        assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
    }
    child.wait_with_output().expect("collect output")
}

fn check(args: &[&str], input: &str, code: i32, expected: &str) {
    let result = invoke(args, input);
    let stderr = String::from_utf8(result.stderr).expect("UTF-8 diagnostics");
    assert_eq!(result.status.code(), Some(code), "{stderr}");
    if code == 2 {
        assert!(
            result.stdout.is_empty(),
            "invalid input published partial stdout"
        );
        assert!(
            stderr.contains(expected),
            "expected {expected:?} in {stderr:?}"
        );
    } else {
        assert!(stderr.is_empty(), "{stderr}");
        assert_eq!(String::from_utf8(result.stdout).unwrap(), expected);
    }
}

#[test]
fn reports_unsafe_start_without_traversal() {
    check(
        &[],
        "start root\nedge root target\nunsafe root\n",
        0,
        "unsafe: root\n",
    );
}

#[test]
fn does_not_report_unreachable_unsafe_state() {
    check(
        &[],
        "start a\nedge a b\nedge b a\nunsafe ghost\n",
        0,
        "safe within supplied graph: 2 reachable states\n",
    );
}

#[test]
fn rejects_oversized_standard_input_before_parsing() {
    check(
        &[],
        &" ".repeat(1024 * 1024 + 1),
        2,
        "input exceeds 1048576 bytes",
    );
}

#[test]
fn actor_models() {
    let broken = include_str!("../examples/actors/split-transfer.actors");
    check(
        &["--actors"],
        broken,
        1,
        "BROKEN: Bank.a + Bank.b == 10\nshortest schedule, 3 steps:\n  1. Bank starts message 10\n  2. Bank sets a = 0\n  3. Bank awaits as receive #0 (state and mail commit)\n",
    );
    check(
        &["--actors"],
        include_str!("../examples/actors/serial-till.actors"),
        0,
        "HOLDS in every schedule of this model: 11 states\n",
    );
    check(
        &["--actors"],
        "actors 1\nnope",
        2,
        "line 2: unknown record nope",
    );
    // Printed by atto-source.cranelift from tests/fixtures/actor-models/till.atto.
    let compiled = include_str!("../examples/actors/compiled-till.actors");
    check(
        &["--actors"],
        compiled,
        0,
        r#"HOLDS in every schedule of this model: 476 states
6 different outputs:
  "cake: 6\nclosing: 6\nlast: closing\nclosed\n"
  "cake: 6\ntea #1: 7\nclosing: 7\nlast: closing\nclosed\n"
  "closing: 10\nlast: closing\nclosed\n"
  "tea #1: 7\ncake: 3\nclosing: 3\nlast: closing\nclosed\n"
  "tea #1: 7\ncake: 6\nclosing: 6\nlast: closing\nclosed\n"
  "tea #1: 7\nclosing: 7\nlast: closing\nclosed\n"
"#,
    );
    let file = std::env::temp_dir().join(format!("atto-printed-{}", std::process::id()));
    let args = ["--actors", "--printed", file.to_str().unwrap()];
    std::fs::write(
        &file,
        "tea #1: 7\ncake: 6\nclosing: 6\nlast: closing\nclosed\n",
    )
    .unwrap();
    check(&args, compiled, 0, "POSSIBLE: one of 6 outputs\n");
    std::fs::write(&file, "cake: 4\n").unwrap();
    let answer = "NOT POSSIBLE: no schedule of this model prints \"cake: 4\\n\"\n";
    check(&args, compiled, 1, answer);
    std::fs::remove_file(&file).unwrap();
}

#[test]
fn mail_queues() {
    check(
        &["--mail-queues", "sort-by-queue"],
        "",
        1,
        "broken: upgrade, other queues: message 1 started before older mail of its queue
  send urgent
  deliver urgent as message 0
  send becomes-urgent
  deliver becomes-urgent as message 1
  upgrade
  switch
  start
",
    );
    check(
        &["--mail-queues", "no-such-rule"],
        "",
        2,
        "unknown rule to break",
    );
    check(
        &["--mail-queues", "shared-room", "x"],
        "",
        2,
        "at most one rule",
    );
}
