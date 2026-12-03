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
