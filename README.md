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
