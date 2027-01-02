# Find a shortest unsafe state trace

Breadth-first exploration over an explicitly supplied finite transition graph reports a shortest path from the start state to a marked unsafe state. Cycles terminate through visited-state tracking.

## Input

Provide one `start STATE` record, `edge FROM TO` records, and `unsafe STATE` markers. State IDs are single tokens.

## Run

```sh
cargo run --locked < examples/input.txt
```

Expected stdout:

```text
unsafe: idle -> waiting -> corrupt
```

Run the tests with `cargo test --locked`.

## Current scope

This is reachability checking of a finite graph. Temporal logic is future work.

This project covers the scope proposed under `atto-model-check.rs`.

## Input limits

Standard input is limited to 1 MiB.


## Explicit finite-state liveness mode (experimental)

`cargo run --locked -- --liveness < model.txt` accepts the existing start,
edge and unsafe records plus `terminal STATE` and `progress STATE`.

A terminal state is an allowed sink and must have no outgoing edge. An
unmarked reachable sink is a modeled deadlock. A reachable cycle avoiding
all progress states is a possible infinite execution without further progress,
even if the cycle has an exit. The checker reports a reachable prefix and
a closed cycle, without assuming fair scheduling. An actor blocked on an
external event must be modeled with its environment transitions: a missing
transition can create a spurious modeled deadlock.

The liveness mode returns 1 for a finding, 0 for none within the supplied
graph, and 2 for invalid input; the legacy reachability mode is unchanged.
The search uses iterative graph traversal, not recursive host calls.
This does not extract a graph from a guest, prove unbounded termination,
or distinguish recursion from looping. A graph with missing states or
transitions is not a complete proof of runtime correctness.

## Repository-specific AI execution handoff (proposed)

### Scope and ownership

Own bounded explicit-state safety and liveness checking; distinguish reachable unsafe states, nonterminal deadlocks and progress-free cycles. PR #4 extends this branch with pooled actor retirement.

### Architecture and integration

Proposed graph, reachability, liveness, witness and bounds modules; retain formal/ models. Coordinate atto-formal-verification, atto-protocol-verification, simulator and runtime refinement work. Proposed paths are not assertions about the current tree. Inspect existing source and reuse existing code before introducing new modules.

### Phased delivery

- [ ] Preserve shortest safety traces and opt-in liveness semantics.
- [ ] Pin finite graph and explicit progress/terminal policy.
- [ ] Add independent SCC/reachability oracle and counterexample replay.
- [ ] Qualify actor state abstractions, generation fencing and cancellation.
- [ ] Connect compiler/runtime trace evidence.

### Acceptance and verification

Bounds and fairness assumptions must be explicit. Reject unknown or exhausted exploration as inconclusive. Include unreachable cycles, terminal sinks, progress-free cycles with exits and mutant policies. #4 must requalify against updated #3.

Run applicable locked Rust tests, formatting and strict lint checks; record actual commands, toolchain, exact head/tree, test counts, negative controls and results. Record compiler parity separately for Java, Rust, LLVM, .NET, Cranelift, Wasm, JS, Forge and Wasmtime when applicable. Use [atto-spec](https://github.com/atto-lang/atto-spec), [compiler parity](https://github.com/atto-lang/atto-compilers-parity-testing) and [platform conformance](https://github.com/atto-lang/atto-platform-conformance). Host tests, bounded models, solver proofs and compiled guest tests are different evidence classes. UNKNOWN and zero-step CI are not PASS.

### AI agent instructions

Read [organization AGENTS.md](https://github.com/atto-lang/.github/blob/main/AGENTS.md) and local instructions; inspect current main and competing/legacy PRs. Stack dependent work, resolve conflicts semantically, and requalify changed trees. Use scoped draft PRs with evidence and explicit blockers. Alternate private CI requires independently authorized exact source/destination transfer and verified tree identity, never cross-org credentials. Do not bypass review or branch protections. Update this plan with exact evidence and next smallest independently testable slice.

## Actor models

`cargo run --locked -- --actors < examples/actors/stale-till.actors` runs a small
actor model through every possible schedule and prints the shortest one that
breaks an invariant.

```text
actors 1
actor Till concurrent        # or serial; optional: mailbox N (512)
  var balance 1              # sealed state, whole numbers
  var paid 0
  receive customer           # the message
    let seen balance         # a local; it survives an await
    await                    # other receives may run here
    if seen > 0
      set balance seen - 1
      set paid paid + 1
    end
  end
mail Till 1                  # waiting when the model starts
mail Till 2
invariant Till.balance + Till.paid == 1
```

A message of several values is `receive a b`. `starting again a b` ... `end` before
`receive` runs when the actor starts and after each restart (then `again` is 1).
`stopping` ... `end` runs before it ends. Invariants see committed state only.

| Instruction | Meaning |
|---|---|
| `let X VALUE`, `set VAR VALUE` | A local, and state |
| `send A VALUE, VALUE` | A refused send does nothing |
| `try-send X A VALUE, VALUE` | X says why it was refused: 1 full, 2 stopping, 3 ended, or else 0 |
| `if`, `else`, `end`, `label L`, `goto L` | Branches and loops |
| `await` | Other receives may run here. `await ready A`, `await done A`, `await task X` and `await tasks SCOPE` wait for something, `await drain` until no other actor has anything left to do |
| `await ... else L`, `await ... kept` | Where a cancelled receive or task goes on with its cleanup, and a wait in that cleanup |
| `fail VALUE`, `may-fail`, `throw VALUE, VALUE` | A panic runs no cleanup. An error does |
| `quit` | The end of a cleanup after a cancellation |
| `handler L X` | An error of the arithmetic goes to L. X is 1 for an overflow, 2 for a division by zero |
| `print "text", VALUE, bool VALUE, text VALUE` | |
| `join X "text", VALUE` | The number of the text put together, for `text X` |
| `stop A`, `done A`, `drain` | End an actor, and short forms of two waits |
| `stop-newest X` | Stop the newest actor that has not ended. X is its number, or -1 if there is none |

**Lists.** `list N` is state, `new L VALUE, VALUE` a local one. `push L VALUE`,
`put L POSITION, VALUE`, `pop L X`, `copy L FROM`, `L[POSITION]` and `L.size` work on both.

**Tasks.** `task X SCOPE` ... `end` starts a task of this receive. It has copies of
all locals. `give VALUES` or `throw VALUES` ends it. `take X a b else L c d` gets the result
after `await task X`, or the error; for a cancelled task `c` is 2. `cancel X` and
`cancel-tasks SCOPE` cancel, and `hear SCOPE else L c d` gets an error that nobody took.
`hand X SCOPE` moves a task to another scope, and `keep X SCOPE` also lets its result
outlive that scope.

**Blocks.** `open SCOPE DEPTH` begins a `task scope`. DEPTH is the number of cleanups that
are running there, one inside the other. The first task that fails cancels the others and
stops the code of the block. That happens only where the code names an edge for it,
`await stops DEPTH L task X` or `task X SCOPE stops DEPTH L`, and never in a cleanup that
the block is not in. A result that was there before comes first. `close SCOPE LAST CANCEL` is the
end of its code: tasks of the scopes up to LAST are its own now, and are cancelled if
CANCEL is not 0. After `await tasks SCOPE`, `hear SCOPE else L c d` ends the block and gets
the error of the first failed task, unless the code had failed by itself. `forget SCOPE`
ends the block without that.

**Actors that are started.** With `actor NAME serial started` there is none at first.
`spawn X NAME VALUE, VALUE` starts one and X is its number. `NAME@X` is that actor, for
example in `send NAME@X 1`. `actor NAME serial program` is the code of `main`: it
sends at once, and its failure ends the search as unfinished. `await ready A told X T`, and
the same with `done`, sets X to 1 if A failed in its first start, to 2 if it failed for good later,
and to 0 otherwise. T is then the text of the error: the name of the actor, and the last
value that it had thrown, or the value of its `fail`. When an actor ends, also
after a failure, the actors it started are told to stop. A restart keeps them.

| Setting | Meaning |
|---|---|
| `publish at-commit` | Default, the rule in atto-spec chapter 18. `publish immediate` shows what goes wrong otherwise |
| `commit at-await` | Default: an `await` commits state and mail. `commit at-end` is an alternative for serial actors only |
| `cancel any` | Any suspended receive may be cancelled at any time |
| `restarts N` | After more than N failures of an actor the search looks at both: it ends for good, or its failures were far apart and it goes on. Without this setting it always goes on |
| `cleanup limit` | The time for the cleanup before a restart can run out. What still waits is then dropped |
| `fewer states` | Skip orders of steps that no other actor can notice. The outputs stay the same |
| `outputs` | List every text that a finished run can have printed. May replace the invariant |
| `text N "..."` | What `print text N` prints |
| `states N` | Stop after N states (200,000). An unfinished search is an error, never a pass |

`--check-swaps` also runs every pair of independent steps in both orders and
stops if they disagree. Two steps are independent when no actor is touched by
both; a send touches its target.

The rules are those proved about in `formal/verification/lean/actors` in atto-spec.
A result covers only the starting mail given. A refused send continues with the
next instruction. Tasks, cleanup, start hooks and restarts are not in that proof: tests
compare them with compiled programs. How long something takes, and copies versus moves are
not modelled.

### From a program

atto-source.cranelift makes such a model from a program, so nothing is written by
hand:

```bash
orescranelift print-actor-model-v1 till.atto | atto-model-checker --actors
```

It refuses a program that the model cannot express. Its `docs/ACTOR_MODEL_V1.md`
says what is covered. `examples/actors/compiled-till.actors` is such a model.

`--actors --printed FILE` checks a real run instead: it exits with 0 if some
schedule prints exactly the text in FILE, and with 1 if none does. That is how
compiled programs are compared with their models.

Exit codes: 0 holds, 1 broken, 2 bad input or unfinished.

## Mailbox model: batch receive and urgent mail

`cargo run --locked --release -- --mail-queues` tries every order of sends, receives,
batches, failures and one hot upgrade for one actor with urgent mail. It reads no input. The
rules are in atto-spec: batch receive and urgent mail v1, and chapters 18 and 27.

It checks that:

- each queue keeps its order, and no accepted message is lost without a report or starts twice;
- normal mail starts after at most the allowed number of urgent messages in a row, also across
  restarts and upgrades;
- each message runs on code that can read it, and old and new code never overlap;
- the actor never gets stuck while mail or an upgrade waits.

Add the name of a rule to break it and see the fewest steps that go wrong, for example
`--mail-queues restart-resets-count`. Any unknown name lists them all. A test requires all 16
to be noticed.

Each setting is small: at most 6 messages and 2 overlapping receives, with a limit of 1 or 2
urgent messages in a row. One setting uses the real limit of 8 with 13 messages. This is a
bounded search, not a proof, and it does not check any compiler or runtime. Tasks, timers,
`durable` actors and the contents of state are not modelled.

Exit codes: 0 holds, 1 broken, 2 bad arguments or unfinished.

<!-- atto-cli-bootstrap:begin -->

## AttoLang CLI component

AttoLang protocol and state-machine model checking CLI.

### Responsibilities

Validate bounded actor protocols, lifecycle and concurrency properties.

### Command-line interface

Target launcher interface:

```bash
atto model-check --help
```

Command availability depends on implementation,
launcher registration and release qualification.

### Architecture requirements

- All user-facing executables must be written in Rust.
- Use flags-2-env for command-line argument parsing.
- Maintain a versioned .cli-flags.toml.
- Use atto-cli-core.rs for shared CLI infrastructure.
- Support independent installation and versioning.
- Support delegation from the canonical atto launcher.
- Preserve argument ordering, boundaries and exit codes.
- Do not require Python for CLI execution.
- Preserve explicit error handling.
- Reject unsupported operations instead of silently succeeding.

### Installation and distribution

Qualified components should support:

- Atto managed component catalogs.
- Versioned HTTPS release archives.
- Homebrew, where an approved package exists.
- Local Rust source builds.

Installation instructions must distinguish available
release channels from planned distribution methods.

### Testing and conformance

Maintain appropriate:

- Rust unit tests.
- Integration tests.
- CLI argument parsing tests.
- Positive and negative acceptance tests.
- Property-based tests.
- Direct executable conformance tests.
- Launcher-mediated conformance tests.
- Cross-backend equivalence tests.
- Formal models and verification where applicable.

Tests must distinguish:

- PASSED
- FAILED
- UNSUPPORTED
- NOT_EXECUTED
- INCONCLUSIVE

A source-only check, skipped test or zero-step CI
workflow does not establish executable conformance.

### Repository metadata

| Property | Desired value |
| --- | --- |
| Repository | atto-lang/atto-model-checker.rs |
| Language | Rust |
| Category | formal-verification |
| Homepage | https://atto-lang.github.io |
| Topics | atto-lang, rust, cli, developer-tools, formal-verification |

### Related repositories

- [AttoLang](https://github.com/atto-lang)
- [atto-cli](https://github.com/atto-lang/atto-cli)
- [atto-cli-core.rs](https://github.com/atto-lang/atto-cli-core.rs)
- [atto-spec](https://github.com/atto-lang/atto-spec)
- [atto-cli-spec.md](https://github.com/atto-lang/atto-cli-spec.md)
- [atto-cli-conformance](https://github.com/atto-lang/atto-cli-conformance)
- [atto-platform-conformance](https://github.com/atto-lang/atto-platform-conformance)
- [atto-tooling-conformance](https://github.com/atto-lang/atto-tooling-conformance)
- [atto-formal-verification](https://github.com/atto-lang/atto-formal-verification)
- [flags-2-env](https://github.com/flags-2-env/flags-2-env)

### Implementation status

Consult the repository implementation, exact-commit
test evidence and qualified release catalog.

This documentation does not independently establish
feature availability or backend parity.

<!-- atto-cli-bootstrap:end -->

## Explicit monotone wait dependencies (experimental)

Use `cargo run --locked -- --wait-dependencies`. Declare each participant
exactly once with `node ID` (waiter), `external ID` (unverified environment
completion), or `settled ID` (already complete). Each `alt OWNER DEP ...`
is one conjunction of prerequisites; repeated distinct alternatives for an
owner are OR choices. An empty alternative is an independently enabled
completion. An undeclared identity, duplicate record, or exceeded bound is
invalid. Waiters without alternatives have no modeled completion.

The analyzer reports possible completion using known modeled transitions,
external-dependent completion, or unresolved even if all external nodes
settle. Exit 0 means all nodes have possible completion in the known model,
1 means at least one conditional/unresolved dependency, 2 means invalid
input or I/O error. These are monotone one-shot abstractions: no scheduler
fairness, recurring capacity, cancellation retirement, source completeness,
or actual runtime deadlock claim. Bound: 4096 nodes, 16384 alternatives,
65536 prerequisite occurrences, and the existing 1 MiB input cap.
