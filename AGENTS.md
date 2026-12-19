# Runtara Compiler Agent Guide

This file is the shared source of truth for coding assistants working in this
repository. When documentation and the code disagree, the code is what exists;
update the documentation in the same change.

## Layout

- A Cargo workspace. Every directory under `crates/` is a member.
- `crates/repo-checks` holds no product code. Its tests check the
  conventions below that can be checked mechanically.
- `crates/runtara-lisp-rt` is the runtime: values, one function per
  operator (`ops.rs`), JSON, handle scopes, the hook trait, and the
  functions a wasm runtime module exports (`abi.rs`), the plug slot, the
  site, group and fail tables, the required-input check, and the encoding
  of the values a snapshot holds (`snapshot.rs`): the exact encoding, with
  a deferred error carried once and shared where it was held, and NaN and
  the infinities refused rather than written as `null`. It reads no
  clock, no random source and no environment, and must stay so: the plain
  runtime module has no imports, and a plug's are its own crate's.
- `crates/runtara-rt-plain` is that runtime as a wasm module with no plug.
  Its tests build it for `wasm32-unknown-unknown` and run it in wasmtime, so
  `cargo test` needs that target installed (`rust-toolchain.toml` names it).
- `runtara-durable-keys` (`https://github.com/runtarahq/runtara-durable-keys`)
  is the one implementation of durability keys: the grammar, the record kinds,
  keys built from a place and the tables, parsing and the prefix ranges, and
  the step ID rule (`[a-z0-9-]`, 1 to 64 characters) with its normalization.
  It has no dependencies: this workspace, Runtara's store and server all use
  it as it is. No other code joins or splits a key. Until its branch
  `run-key` (the run's key, `_c`) is pushed, a `[patch]` in the workspace's
  and the examples' `Cargo.toml` builds it from the checkout beside this
  one, `../runtara-durable-keys`.
- `crates/runtara-plug-durable` is the durable plug, a `Hook` over a store.
  It keeps each capture under the run's key `_c`, and restores from it
  where no step around its site has ended since.
  `crates/runtara-rt-durable` is the runtime with that plug as a wasm
  module; its store is two imports.
- `crates/runtara-lisp-forms` holds the general kernel (`GExpr`), which is
  all the compiler compiles, and the lowering of a workflow into it
  (`lower.rs`). `forms.rs` is the way in for an embedder's forms: calls that
  are more than one call of an effect. No such form lives outside tests and
  examples; `crates/runtara-test-host/src/forms.rs` has the ones the effect
  cases use.
- **The language knows no effect by name.** A call `(ns/member ...)` is
  one kind of node, and what it means is the embedder's declaration. Do not
  add a form, a node, a parse function or a validation rule for one
  effect, and do not name one outside tests and examples. `try` and `fail`
  are the language's; `runtara.core` is an embedder's namespace.
- `crates/runtara-test-host` is the fake host: it runs a compiled workflow
  in wasmtime with scripted effects and an in-memory store.
- `crates/runtara-lisp-run` is a binary for working on the language itself:
  it compiles a workflow or a pure expression with the plain runtime module
  and no effects declared, and runs it in wasmtime
  (`cargo run -p runtara-lisp-run -- -e '(+ 1 (:a data))' --data '{"a": 41}'`,
  or a `.rt` file in place of `-e`). It builds the runtime module from the
  checkout on each run. `examples/plain/*.rt` are workflows it runs: each
  calls no effect, and its header gives the command and the result.
  `examples/plain/cases.json` holds inputs and results for each, and the
  crate's test runs them: a new example comes with its cases there.
- `examples/embedder` is an embedder as a project of its own, outside the
  workspace, with its own lock file. `docs/embedding.md` is the interface
  it uses; change the two together. A test in `repo-checks` builds and runs
  it.
- `crates/runtara-compiler` is the compiler. `workflow.rs` compiles a
  workflow and describes the module; `settle.rs` binds every effect that is
  an argument, and the arguments before it, in a `let`, so that nothing is
  held on the stack of handles while an effect runs or suspends; `emit.rs`
  emits the general kernel as wasm. The description gives each site its live
  map (`Live`): what the program holds there, `None` inside a parallel form
  or a `:keys` default. Under a plug, a site with a map takes those values
  where the program suspends, and offers them to the plug (`Hook::captured`),
  and keeps them for `rt_snapshot_taken`. A run under a plug asks it for a
  capture to resume from (`Hook::restore`), and its code goes straight down
  to the capture's site, taking what the capture holds in place of what made
  it (`docs/restore-plan.md`); with none, or one it cannot use, it replays
  from the start. A capture names the
  build it is good for (`Description::build`: the emitted code and
  constants, tables and live maps, where `fingerprint` is the inputs; a
  source laid out otherwise has the same build), and is refused where the
  runtime holds what it does not take: a parallel form's state, or other
  deadlines than the compiler saw. Where a parallel form that no other is
  around suspends, the capture is around the form (`Description::forms`),
  with the value of each body that ended and, for each that waits, what
  it held from its start where it suspended (`Description::frames`); a
  restore goes down into each waiting body. Run ahead in waves, a body
  keeps where it stops the same way, and the next wave goes down to it.
  `tests/capture.rs` checks what is taken; `tests/restore.rs` checks a
  restored run against a replay, with a fuzz, and `tests/recovery.rs` runs
  the workflows in `tests/recovery/` through a crash at each of their calls.
  `pure.rs` compiles pure expressions (`PureExprIr`) on their own;
  `link.rs` makes one module of a runtime module and emitted functions, and
  joins the two where one gives what the other would import (an effect the
  runtime module answers, a runtime module's own entry) and where the
  runtime module is to call an import it was not built with (a function an
  effect's call is handed, by its place in the function table). An effect's
  declaration says which (`EffectImports`); no effect is named for it.
  `docs/linking.md` has the
  linking method and its measurements; the examples `linking_measure` and
  `pure_measure` (`cargo run --release -p runtara-compiler --example ...`)
  repeat the measurements. `docs/replay.md` has what a resume costs under
  the durable plug as a run's history grows; `replay_measure` repeats it.
- `crates/runtara-compiler/tests/language_cases.rs` runs every row of
  `cases.tsv` and of `cases_with_input.tsv` through compiled wasm. That is
  the one place a pure expression is evaluated: there is no interpreter, and
  nothing in `runtara-lisp` or `runtara-lisp-analysis` evaluates. Validation
  folds a constant of scalars and no more.
- `crates/runtara-lisp/tests/language_cases/effect_cases.txt` holds the
  effect cases; its header gives the format.
  `crates/runtara-compiler/tests/effect_cases.rs` runs each with no plug,
  with the durable plug, and replayed, over the fake host (`runtara-test-host`).
- A new operator is a variant in `PureExprOp` (`runtara-lisp`), a line in
  `for_each_operator!` and a function in `ops.rs` (`runtara-lisp-rt`), and
  rows in `cases.tsv`.
- A vector, a map and a set share what they hold with their copies
  (`RVector`, `RMap` and `RSet` in `value.rs`). An operator may change one
  it was given only through its own methods, which keep every other value
  that shares with it as it was.
- `crates/runtara-lisp` is the language: lexer, parser, surface tree,
  kernel, the pure IR the compiler compiles, and the effect
  declaration type. It was derived from Runtara's `crates/runtara-dsl`.
- `crates/runtara-lisp/tests/language_cases/cases.tsv` is the language's
  specification for pure expressions, all against one input;
  `cases_with_input.tsv` beside it holds the cases that need an input of
  their own. After a deliberate change of behaviour,
  `UPDATE_LANGUAGE_CASES=1 cargo test -p runtara-compiler --test
  language_cases` rewrites the changed results; review the diff.
- `crates/runtara-lisp-analysis` is what an editor and an embedder need
  beyond the language: the formatter, comments as notes, splice, validation
  against effect declarations, data flow, lints and the reference text.
  It checks what is the language's. A setting of the embedder's, in the
  header or in a call's options, is the embedder's to check. Its
  `parse_workflow` attaches comments as notes; `runtara-lisp`'s does not.
- The test corpus is `crates/runtara-lisp/tests/corpus/*.rt`.
- The source the language is drawn from is the sibling checkout `../runtara`.
  Do not change it from a session in this repository unless asked.

## Checks

Run all of them before saying a change is done. CI runs the same commands.

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo test --workspace
```

## Conventions

- Rust edition 2024, on the toolchain pinned in `rust-toolchain.toml`. Its
  channel matches Runtara's; change both together.
- Licence `AGPL-3.0-or-later`. Every Rust source file starts with these two
  lines, with the year the file was written:

  ```rust
  // Copyright (C) 2026 SyncMyOrders Sp. z o.o.
  // SPDX-License-Identifier: AGPL-3.0-or-later
  ```

- A crate takes `edition`, `rust-version`, `version` and `license` from the
  workspace (`edition.workspace = true`, and so on).
- Describe the language in its own terms: Runtara Lisp, `.rt` files,
  `runtara.*` namespaces. Do not describe it by comparison with another
  language or its libraries.
- Examples are generic. No vendor or product names.
- No committed generated bindings. No external build tools beyond Cargo.
- The compiler stays pure Rust with no subprocesses: it runs in a sandbox.
- No WIT lives here. Runtara keeps all of it.
- A new or changed pure function or form comes with its rows in
  `cases.tsv`; a new or changed effectful form, with its effect cases.
- Make the smallest correct change. Do not claim a check that was not run.
- Commit, tag or push only when asked. Commit messages carry no tool
  attribution lines.
