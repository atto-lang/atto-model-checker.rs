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
