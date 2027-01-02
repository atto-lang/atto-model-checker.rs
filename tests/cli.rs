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
    check(&["--actors"], "actors 1\nnope", 2, "line 2: unknown record nope");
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
    check(&["--mail-queues", "no-such-rule"], "", 2, "unknown rule to break");
    check(&["--mail-queues", "shared-room", "x"], "", 2, "at most one rule");
}

#[test]
fn supervision() {
    check(
        &["--supervision", "stop-leaves-children"],
        "",
        1,
        "broken: nested, one_for_all over one_for_one: root ended and left c behind
  root starts c
  shutdown begins
  root takes its next step, which breaks the rule
",
    );
    check(
        &["--supervision", "crash-loops"],
        "",
        0,
        "3 restarts in 10000 ms, backoff from 10 ms, each window 4 times the one below:
  1 nested: stopped only if the actor fails within 3309 ms
  2 nested: stopped only if the actor fails within 3309 ms
  3 nested: stopped only if the actor fails within 3309 ms
  4 nested: stopped only if the actor fails within 3309 ms
  5 nested: stopped only if the actor fails within 3309 ms
  6 nested: stopped only if the actor fails within 3309 ms
3 restarts in 10000 ms, backoff from 10 ms, the same window at every level:
  1 nested: stopped only if the actor fails within 3309 ms
  2 nested: stopped only if the actor fails within 809 ms
  3 nested: stopped only if the actor fails within 184 ms
  4 nested: stopped only if the actor fails within 28 ms
  5 nested: never stopped, even if the actor fails at once
  6 nested: never stopped, even if the actor fails at once
",
    );
    check(&["--supervision", "no-such-rule"], "", 2, "unknown rule to break");
    check(&["--supervision", "stop-forwards", "x"], "", 2, "at most one rule");
}
