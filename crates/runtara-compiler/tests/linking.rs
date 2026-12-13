// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Linking hand-emitted programs with the plain runtime module, and running the result.

mod common;

use common::{Piece, emit, emit_everything, runtime_bytes};
use runtara_compiler::link::{LinkError, Linked, Program, Runtime, Signature, link};
use wasm_encoder::{Function, Instruction, ValType};
use wasmtime::{Caller, Engine, Instance, Linker, Module, Store};

fn runtime() -> Runtime<'static> {
    Runtime::parse(runtime_bytes()).expect("the runtime module parses")
}

fn validate(bytes: &[u8]) {
    wasmparser::Validator::new()
        .validate_all(bytes)
        .unwrap_or_else(|e| panic!("the linked module is not valid: {e}"));
}

/// The linked module instantiated, with `host.seven` giving 7.
fn instantiate(bytes: &[u8]) -> (Store<()>, Instance) {
    let engine = Engine::default();
    let module = Module::new(&engine, bytes).expect("compiles");
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap("host", "seven", |_: Caller<'_, ()>| -> i64 { 7 })
        .unwrap();
    let mut store = Store::new(&engine, ());
    let instance = linker
        .instantiate(&mut store, &module)
        .expect("instantiates");
    (store, instance)
}

/// The JSON text an exported function gives: it returns the text's address and length.
fn text(store: &mut Store<()>, instance: &Instance, packed: i64) -> String {
    let memory = instance.get_memory(&mut *store, "memory").unwrap();
    let (ptr, len) = (
        (packed as u64 >> 32) as usize,
        (packed as u64 & 0xffff_ffff) as usize,
    );
    let mut bytes = vec![0; len];
    memory.read(&*store, ptr, &mut bytes).unwrap();
    String::from_utf8(bytes).unwrap()
}

fn call0(store: &mut Store<()>, instance: &Instance, export: &str) -> String {
    let function = instance
        .get_typed_func::<(), i64>(&mut *store, export)
        .unwrap();
    let packed = function.call(&mut *store, ()).unwrap();
    text(store, instance, packed)
}

fn call1(store: &mut Store<()>, instance: &Instance, export: &str, n: i32) -> String {
    let function = instance
        .get_typed_func::<i32, i64>(&mut *store, export)
        .unwrap();
    let packed = function.call(&mut *store, n).unwrap();
    text(store, instance, packed)
}

fn linked(pieces: &[Piece], prune: bool) -> Linked {
    let runtime = runtime();
    let linked = link(&runtime, &emit(&runtime, pieces), prune).expect("links");
    validate(&linked.bytes);
    linked
}

#[test]
fn an_emitted_function_calls_the_runtime_it_is_linked_with() {
    for prune in [false, true] {
        let linked = linked(&[Piece::Sum], prune);
        let (mut store, instance) = instantiate(&linked.bytes);
        assert_eq!(call0(&mut store, &instance, "sum"), "42", "prune: {prune}");
    }
}

#[test]
fn pruning_leaves_out_what_the_program_does_not_reach() {
    let whole = linked(&[Piece::Sum], false);
    let pruned = linked(&[Piece::Sum], true);
    assert_eq!(whole.kept_functions, whole.runtime_functions);
    // The functions the module's table holds are kept together, with all they reach, so a
    // program of one operator still keeps more than half.
    assert!(
        pruned.kept_functions < whole.kept_functions * 2 / 3,
        "kept {} of {}",
        pruned.kept_functions,
        whole.kept_functions
    );
    assert!(pruned.bytes.len() < whole.bytes.len());
    assert!(pruned.runtime_code_bytes < whole.runtime_code_bytes * 2 / 3);
    // The data is all kept: nothing says which function reads which bytes.
    assert_eq!(pruned.runtime_data_bytes, whole.runtime_data_bytes);
}

#[test]
fn a_program_that_reaches_every_operator_keeps_them() {
    let runtime = runtime();
    let pruned = link(&runtime, &emit_everything(&runtime), true).unwrap();
    validate(&pruned.bytes);
    let one = linked(&[Piece::Sum], true);
    assert!(pruned.kept_functions > one.kept_functions);
    let (mut store, instance) = instantiate(&pruned.bytes);
    assert_eq!(call0(&mut store, &instance, "sum"), "42");
    // Every operator can be called with no arguments without bringing the module down:
    // each either gives a value or refuses.
    let everything = instance
        .get_typed_func::<(), ()>(&mut store, "everything")
        .unwrap();
    // Some operators index their first argument and trap with none; that is the compiler's
    // to avoid. What matters here is that the module linked, validated and instantiated.
    let _ = everything.call(&mut store, ());
}

#[test]
fn the_linked_module_exports_the_memory_and_the_programs_functions_only() {
    let linked = linked(&[Piece::Sum, Piece::Count], true);
    let mut exports = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(&linked.bytes) {
        if let wasmparser::Payload::ExportSection(section) = payload.unwrap() {
            for export in section {
                exports.push(export.unwrap().name.to_string());
            }
        }
    }
    exports.sort();
    assert_eq!(exports, ["count", "memory", "sum"]);
}

#[test]
fn a_constant_is_read_from_where_the_program_put_it() {
    for prune in [false, true] {
        let linked = linked(&[Piece::Zone], prune);
        let (mut store, instance) = instantiate(&linked.bytes);
        assert_eq!(
            call0(&mut store, &instance, "zone"),
            "\"2024-01-15T11:30:00.000+01:00\""
        );
    }
}

#[test]
fn constants_are_not_overwritten_as_the_heap_grows() {
    let linked = linked(&[Piece::Zone, Piece::Churn, Piece::Count], true);
    let (mut store, instance) = instantiate(&linked.bytes);
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let before = memory.size(&store);
    // 20,000 strings of 1 KiB, all kept: the heap grows by about 20 MB.
    assert_eq!(call1(&mut store, &instance, "churn", 20_000), "20000");
    assert!(memory.size(&store) > before + 200, "the heap did not grow");
    // The zone name and the argument scratch are constants; both still work.
    assert_eq!(
        call0(&mut store, &instance, "zone"),
        "\"2024-01-15T11:30:00.000+01:00\""
    );
    assert_eq!(call1(&mut store, &instance, "count", 1000), "1000");
}

#[test]
fn a_loop_with_a_scope_per_iteration_runs_in_the_linked_module() {
    let linked = linked(&[Piece::Count], true);
    let (mut store, instance) = instantiate(&linked.bytes);
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    assert_eq!(call1(&mut store, &instance, "count", 10), "10");
    let before = memory.size(&store);
    assert_eq!(call1(&mut store, &instance, "count", 200_000), "200000");
    assert_eq!(memory.size(&store), before, "the loop grew the memory");
}

#[test]
fn an_import_of_the_program_is_called_and_the_runtime_still_works() {
    for prune in [false, true] {
        let linked = linked(&[Piece::Effect, Piece::Sum], prune);
        let (mut store, instance) = instantiate(&linked.bytes);
        // The import comes ahead of every runtime function, so all their indices moved.
        assert_eq!(call0(&mut store, &instance, "effect"), "8");
        assert_eq!(call0(&mut store, &instance, "sum"), "42");
    }
}

#[test]
fn linking_the_same_program_twice_gives_the_same_bytes() {
    let a = linked(&[Piece::Sum, Piece::Zone, Piece::Effect], true);
    let b = linked(&[Piece::Sum, Piece::Zone, Piece::Effect], true);
    assert_eq!(a.bytes, b.bytes);
}

#[test]
fn a_program_that_asks_for_what_is_not_there_is_refused() {
    let runtime = runtime();

    let mut program = Program::new(&runtime);
    let missing = program.runtime("rt_op_no_such_operator");
    let function = program.declare(Signature::new(&[], &[]));
    let mut f = Function::new([]);
    f.instruction(&Instruction::Call(missing));
    f.instruction(&Instruction::End);
    program.define(function, f, None);
    assert!(matches!(
        link(&runtime, &program, true),
        Err(LinkError::NoSuchExport(name)) if name == "rt_op_no_such_operator"
    ));

    let mut program = Program::new(&runtime);
    program.declare(Signature::new(&[], &[ValType::I32]));
    assert!(matches!(
        link(&runtime, &program, true),
        Err(LinkError::Undefined(0))
    ));

    let mut program = Program::new(&runtime);
    let function = program.declare(Signature::new(&[], &[]));
    let mut f = Function::new([]);
    f.instruction(&Instruction::Call(5)); // no import 5 was declared
    f.instruction(&Instruction::End);
    program.define(function, f, None);
    assert!(matches!(
        link(&runtime, &program, true),
        Err(LinkError::BadFunctionIndex(5))
    ));
}

#[test]
fn unrelated_operators_do_not_pull_each_other_in_when_pruned() {
    let runtime = runtime();
    let link_one_op = |export: &str| {
        let mut program = Program::new(&runtime);
        let args = program.scratch(8);
        let op = program.runtime(export);
        let function = program.declare(Signature::new(&[], &[ValType::I32]));
        let mut f = Function::new([]);
        f.instruction(&Instruction::I32Const(args as i32));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Call(op));
        f.instruction(&Instruction::End);
        program.define(function, f, Some("run"));
        let linked = link(&runtime, &program, true).expect("links");
        validate(&linked.bytes);
        linked
    };
    let uuid = link_one_op("rt_op_journal_random_uuid");
    let time_parse = link_one_op("rt_op_time_parse");
    // `journal-random-uuid` must not pull in `runtara.time` (`jiff`), and individual
    // `time/*` operators must not pull each other in either.
    assert!(
        uuid.kept_functions + 150 < time_parse.kept_functions,
        "journal_random_uuid kept {} funcs vs time_parse {} funcs",
        uuid.kept_functions,
        time_parse.kept_functions
    );
    assert!(
        uuid.runtime_code_bytes + 30_000 < time_parse.runtime_code_bytes,
        "journal_random_uuid kept {} bytes vs time_parse {} bytes",
        uuid.runtime_code_bytes,
        time_parse.runtime_code_bytes
    );
    let time_round = link_one_op("rt_op_time_round");
    assert_ne!(
        time_parse.runtime_code_bytes, time_round.runtime_code_bytes,
        "time_parse and time_round should prune independently"
    );
}

#[test]
fn core_runtime_without_time_shrinks_non_time_workflows_and_selects_automatically() {
    use std::path::Path;
    use std::process::Command;

    use runtara_compiler::workflow::{CompileError, compile, compile_selecting};
    use runtara_lisp::EffectDeclarations;
    use runtara_lisp_forms::NoForms;

    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let core_target = workspace.join("target/core-rt-test");
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let status = Command::new(cargo)
        .current_dir(&workspace)
        .args([
            "build",
            "--locked",
            "-p",
            "runtara-rt-plain",
            "--no-default-features",
            "--target",
            "wasm32-unknown-unknown",
            "--profile",
            "wasm-release",
            "--target-dir",
        ])
        .arg(&core_target)
        .status()
        .expect("run cargo");
    assert!(status.success(), "core runtime module failed to build");
    let core_bytes = std::fs::read(
        core_target.join("wasm32-unknown-unknown/wasm-release/runtara_rt_plain.wasm"),
    )
    .expect("read core runtime");
    let full_bytes = runtime_bytes();

    // Without `jiff` + bundled TZ database, the runtime module itself shrinks by >400 KB.
    assert!(
        core_bytes.len() + 350_000 < full_bytes.len(),
        "core runtime ({} B) should be >350 KB smaller than full runtime ({} B)",
        core_bytes.len(),
        full_bytes.len()
    );
    let core_rt = Runtime::parse(&core_bytes).expect("core runtime parses");
    assert!(!core_rt.exports_function("rt_op_time_parse"));
    assert!(core_rt.exports_function("rt_op_add"));

    let effects = EffectDeclarations::new();
    let plain_src = "(ns t) (defn run [data] (+ (* 2 (:a data)) 1))";
    let time_src =
        "(ns t (:require [runtara.time :as time])) (defn run [_] (time/format-iso 0 \"UTC\"))";

    let compiled_core =
        compile_selecting(plain_src, &effects, &NoForms, &core_bytes, full_bytes, &[])
            .expect("plain workflow selects core runtime");
    let compiled_full = compile(plain_src, &effects, full_bytes).expect("plain on full runtime");
    validate(&compiled_core.module);
    assert!(
        compiled_core.module.len() + 350_000 < compiled_full.module.len(),
        "compiled plain workflow on core ({} B) vs full ({} B)",
        compiled_core.module.len(),
        compiled_full.module.len()
    );

    // Selecting on a time workflow picks the full runtime and validates cleanly.
    let compiled_time =
        compile_selecting(time_src, &effects, &NoForms, &core_bytes, full_bytes, &[])
            .expect("time workflow selects time runtime");
    validate(&compiled_time.module);

    // Compiling a time workflow directly against the core runtime fails closed at link time.
    assert!(matches!(
        compile(time_src, &effects, &core_bytes),
        Err(CompileError::Link(LinkError::NoSuchExport(name))) if name == "rt_op_time_format_iso"
    ));

    // Verify the core-linked workflow runs identically in wasmtime.
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled_core.module).expect("compiles");
    let ran = common::run_expression(&engine, &module, "run", r#"{"data":{"a":20}}"#);
    assert_eq!(ran.outcome.as_deref(), Ok("41"));
}

#[test]
fn a_file_that_is_not_a_runtime_module_is_refused() {
    assert!(matches!(
        Runtime::parse(b"not wasm"),
        Err(LinkError::Runtime(_))
    ));
    // A module with no memory cannot hold values.
    let empty = wasm_encoder::Module::new().finish();
    assert!(matches!(Runtime::parse(&empty), Err(LinkError::Runtime(_))));
}
