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

This is reachability checking of a finite graph. Generating schedules from Atto actors and temporal logic are future work.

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
