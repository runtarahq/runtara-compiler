// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! A workflow compiled to one wasm module.
//!
//! [`compile`] is a pure function of a workflow's source, the effect declarations and a
//! runtime module's bytes. It gives the module and its [`Description`].
//!
//! Not yet stable: the embedding interface may change across pre-1.0 releases.
//!
//! # The module
//!
//! It exports its memory and two functions:
//!
//! - `alloc(len: i32) -> i32`: memory for the embedder to write into, here and from inside
//!   an import;
//! - `run(input: i32, len: i32) -> i32`. The input is JSON text, an object with `data`,
//!   `variables` and `run`, which the workflow's parameters read. The function gives the
//!   address of three 32-bit integers: a status, then the address and the length of a text.
//!
//! | Status | The text |
//! |---|---|
//! | 1, a value | The workflow's result as JSON |
//! | 0, an error | The error as JSON: what an effect returned, or `code`, `message`, `category` and `severity` for one the program raised itself |
//! | 2, suspended | A JSON array of what would wake the program, as the effects' imports gave it |
//!
//! It imports one function for each effect the workflow calls, under the name the effect's
//! declaration gives, with the shape `crate::emit` documents; and whatever the runtime
//! module imports for its plug. An effect the runtime module answers itself is not imported:
//! see [`compile_keeping`] and `docs/embedding.md`.
//!
//! An instance runs a workflow once. To resume a suspended workflow, run it again in a new
//! instance over the same store: the plug replays what was recorded.

use std::fmt;

use runtara_lisp::pure_expr::PureExprOp;
use runtara_lisp::span::Diagnostic;
use runtara_lisp::{EffectDeclarations, EffectName, parse_workflow};
use runtara_lisp_forms::{Forms, GExpr, LowerError, NoForms, lower_workflow_with};
use runtara_lisp_rt::tables::{Group, Site};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use wasm_encoder::{BlockType, Function, Instruction as I};

use crate::emit::{I32, Module, store};
pub use crate::emit::{RUNTARA, Role};
use crate::link::{LinkError, Program, Runtime, Signature, link};
use crate::pure::{emit_alloc, emit_body};

/// Why a workflow did not compile.
#[derive(Debug)]
pub enum CompileError {
    /// The source does not parse.
    Parse(Box<Diagnostic>),
    /// A form has no pass yet, or cannot be compiled.
    Lower(LowerError),
    /// The workflow calls effects that are not declared.
    Undeclared(Vec<EffectName>),
    /// The program has a deadline, and no effect is declared as the clock.
    NoClock,
    /// A step's id is no step ID (`runtara_durable_keys::validate_step_id`): a kernel an
    /// embedder made, or a form of its own, named it so.
    StepId(String),
    /// Two sibling branches of a `GExpr::Parallel` introduce the same direct-child step ID
    /// under the same enclosing step, which would collide on durability keys.
    DuplicateParallelStep(String),
    /// The runtime module cannot be linked with, or the emitted code did not link.
    Link(LinkError),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(diagnostic) => write!(f, "{}", diagnostic.message),
            Self::Lower(e) => write!(f, "{e}"),
            Self::Undeclared(names) => {
                let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
                write!(f, "effects that are not declared: {}", names.join(", "))
            }
            Self::NoClock => write!(
                f,
                "the program has a deadline, and no effect is declared as the clock"
            ),
            Self::StepId(id) => write!(
                f,
                "`{id}` is not a step ID: use lowercase letters, digits and `-`, at most {} \
                 characters",
                runtara_durable_keys::MAX_STEP_ID_LEN
            ),
            Self::DuplicateParallelStep(id) => write!(
                f,
                "duplicate step ID `{id}` across sibling branches of a parallel block"
            ),
            Self::Link(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for CompileError {}

impl From<LinkError> for CompileError {
    fn from(e: LinkError) -> Self {
        Self::Link(e)
    }
}

/// A function the module imports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    pub module: String,
    pub name: String,
    /// The effect the import calls or starts.
    pub effect: Option<EffectName>,
    /// What the import is for.
    pub role: Role,
}

/// What an embedder needs to know of a compiled module without running it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Description {
    /// The step table: every group, by its id. A step is a group.
    pub steps: Vec<Group>,
    /// Every effect site, by its id, with the step it belongs to.
    pub sites: Vec<Site>,
    /// The functions the module imports, in the module's order: the runtime module's own,
    /// then one for each effect called that the runtime module does not answer itself.
    pub imports: Vec<Import>,
    /// Whether the runtime module has a plug.
    pub has_plug: bool,
    /// What the embedder had the module carry to its runtime module
    /// ([`compile_kernel_carrying`]).
    pub carried: Option<String>,
    /// The SHA-256 of everything the module was made from: the compiler's version, the
    /// source, the declarations, the runtime module, and what the module carries.
    pub fingerprint: String,
}

impl Description {
    pub fn to_json(&self) -> Value {
        let tables = runtara_lisp_rt::tables::Tables {
            sites: self.sites.clone(),
            groups: self.steps.clone(),
            carried: None,
        }
        .to_json();
        let imports: Vec<Value> = self
            .imports
            .iter()
            .map(|i| {
                json!({
                    "module": i.module,
                    "name": i.name,
                    "effect": i.effect.as_ref().map(ToString::to_string),
                    "role": match i.role {
                        Role::Plug => "plug",
                        Role::Call => "call",
                        Role::Start => "start",
                        Role::Wait => "wait",
                        Role::Take => "take",
                        Role::Handed => "handed",
                    },
                })
            })
            .collect();
        let mut description = json!({
            "steps": tables["groups"],
            "sites": tables["sites"],
            "imports": imports,
            "hasPlug": self.has_plug,
            "fingerprint": self.fingerprint,
        });
        // A module that carries nothing is described as it was before one could.
        if let Some(carried) = &self.carried {
            description["carried"] = json!(carried);
        }
        description
    }
}

/// A compiled workflow.
#[derive(Debug, Clone)]
pub struct Compiled {
    /// The wasm core module.
    pub module: Vec<u8>,
    pub description: Description,
}

fn fingerprint(
    source: &str,
    effects: &EffectDeclarations,
    runtime: &[u8],
    keep: &[&str],
    carried: Option<&str>,
) -> String {
    let declarations = serde_json::to_vec(effects).expect("declarations are JSON");
    let mut hash = Sha256::new();
    let mut part = |part: &[u8]| {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    };
    part(env!("CARGO_PKG_VERSION").as_bytes());
    part(source.as_bytes());
    part(&declarations);
    part(runtime);
    // A compile that keeps nothing has the fingerprint it had before any could be kept.
    for name in keep {
        part(name.as_bytes());
    }
    // And one that carries nothing, the fingerprint it had before any could.
    if let Some(carried) = carried {
        part(b"carried");
        part(carried.as_bytes());
    }
    hash.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// Compile a workflow against the declared effects, linked with a runtime module.
pub fn compile(
    source: &str,
    effects: &EffectDeclarations,
    runtime: &[u8],
) -> Result<Compiled, CompileError> {
    compile_with(source, effects, &NoForms, runtime)
}

/// [`compile`], with an embedder's forms: calls that are more than one call of an effect,
/// which `forms` gives their meaning (`runtara_lisp_forms::Forms`).
///
/// The fingerprint does not cover `forms`: an embedder whose forms change has a new compiler
/// as far as a compiled module goes, and says so in its own way.
pub fn compile_with(
    source: &str,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
    runtime: &[u8],
) -> Result<Compiled, CompileError> {
    compile_keeping(source, effects, forms, runtime, &[])
}

/// [`compile_with`], for a runtime module with an entry of its own: the compiled module
/// also exports each function the runtime module exports under a name in `keep`, with all
/// it reaches. Such a function reaches the workflow by importing `run` from the module
/// [`RUNTARA`], which is the compiled module's own `run`.
pub fn compile_keeping(
    source: &str,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
    runtime: &[u8],
    keep: &[&str],
) -> Result<Compiled, CompileError> {
    let workflow = parse_workflow(source).map_err(|d| CompileError::Parse(Box::new(d)))?;
    let body = lower_workflow_with(&workflow, effects, forms).map_err(CompileError::Lower)?;
    compile_kernel_keeping(&body, source, effects, runtime, keep)
}

/// Whether `expr` calls any `runtara.time` operator.
///
/// A program for which this returns `false` can be linked against a compact core runtime
/// module built without the `time` feature (omitting the bundled time-zone database and
/// `jiff` code).
pub fn uses_time(expr: &GExpr) -> bool {
    let mut found = false;
    expr.walk(&mut |node| {
        if let GExpr::Call { op, .. } = node
            && matches!(
                op,
                PureExprOp::TimeParse
                    | PureExprOp::TimeFormatIso
                    | PureExprOp::TimeFormat
                    | PureExprOp::TimePlus
                    | PureExprOp::TimeBetween
                    | PureExprOp::TimeRound
                    | PureExprOp::TimeField
            )
        {
            found = true;
        }
    });
    found
}

/// [`compile_keeping`], automatically selecting `core_runtime` (built without `time`) when
/// the workflow calls no `runtara.time` operators and `time_runtime` otherwise.
pub fn compile_selecting(
    source: &str,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
    core_runtime: &[u8],
    time_runtime: &[u8],
    keep: &[&str],
) -> Result<Compiled, CompileError> {
    let workflow = parse_workflow(source).map_err(|d| CompileError::Parse(Box::new(d)))?;
    let body = lower_workflow_with(&workflow, effects, forms).map_err(CompileError::Lower)?;
    compile_kernel_selecting(&body, source, effects, core_runtime, time_runtime, keep)
}

/// [`compile_kernel_keeping`], automatically selecting `core_runtime` when `body` calls no
/// `runtara.time` operators and `time_runtime` otherwise.
pub fn compile_kernel_selecting(
    body: &GExpr,
    source: &str,
    effects: &EffectDeclarations,
    core_runtime: &[u8],
    time_runtime: &[u8],
    keep: &[&str],
) -> Result<Compiled, CompileError> {
    let optimized = crate::opt::optimize(body);
    let runtime = if uses_time(&optimized) {
        time_runtime
    } else {
        core_runtime
    };
    compile_kernel_keeping(body, source, effects, runtime, keep)
}

/// Compile a program already in the general kernel. `source` is what the program was made
/// from, for the fingerprint: its text, or any bytes that change when it does.
pub fn compile_kernel(
    body: &GExpr,
    source: &str,
    effects: &EffectDeclarations,
    runtime: &[u8],
) -> Result<Compiled, CompileError> {
    compile_kernel_keeping(body, source, effects, runtime, &[])
}

/// [`compile_kernel`], keeping the runtime module's exports named in `keep`: see
/// [`compile_keeping`].
pub fn compile_kernel_keeping(
    body: &GExpr,
    source: &str,
    effects: &EffectDeclarations,
    runtime: &[u8],
    keep: &[&str],
) -> Result<Compiled, CompileError> {
    compile_kernel_carrying(body, source, effects, runtime, keep, None)
}

/// Compile a workflow against the declared effects, linked with an already-parsed [`Runtime`].
///
/// Use this when compiling many workflows against the same runtime module to avoid re-parsing
/// the runtime bytes on each call.
pub fn compile_with_runtime(
    source: &str,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
    runtime: &Runtime<'_>,
    keep: &[&str],
) -> Result<Compiled, CompileError> {
    let workflow = parse_workflow(source).map_err(|d| CompileError::Parse(Box::new(d)))?;
    let body = lower_workflow_with(&workflow, effects, forms).map_err(CompileError::Lower)?;
    compile_kernel_carrying_with_runtime(&body, source, effects, runtime, keep, None)
}

/// [`compile_kernel_keeping`], with a text the module carries to its runtime module: a
/// setting of the embedder's that is fixed when a workflow is compiled, where the runtime
/// module is built once for every workflow. The compiler does not read it. The runtime
/// module reads it with `runtara_lisp_rt::tables::carried`, once the program has started;
/// the description has it, and the fingerprint covers it.
pub fn compile_kernel_carrying(
    body: &GExpr,
    source: &str,
    effects: &EffectDeclarations,
    runtime: &[u8],
    keep: &[&str],
    carried: Option<&str>,
) -> Result<Compiled, CompileError> {
    let rt = Runtime::parse(runtime)?;
    compile_kernel_carrying_with_runtime(body, source, effects, &rt, keep, carried)
}

/// [`compile_kernel_carrying`], taking an already-parsed [`Runtime`].
pub fn compile_kernel_carrying_with_runtime(
    body: &GExpr,
    source: &str,
    effects: &EffectDeclarations,
    rt: &Runtime<'_>,
    keep: &[&str],
    carried: Option<&str>,
) -> Result<Compiled, CompileError> {
    check_parallel_step_ids(body)?;
    let optimized = crate::opt::optimize(body);
    let has_plug = rt.exports_function("rt_plug_install");

    let mut program = Program::new(rt);
    for name in keep {
        program.keep(name);
    }
    emit_alloc(&mut program);
    let record = program.scratch(12);
    let mut module = Module::new(&mut program, Some(effects), has_plug);
    let (function, stack, path) = emit_body(&mut program, &mut module, &optimized);
    if !module.undeclared.is_empty() {
        let mut names = std::mem::take(&mut module.undeclared);
        names.sort();
        names.dedup();
        return Err(CompileError::Undeclared(names));
    }
    if module.no_clock {
        return Err(CompileError::NoClock);
    }
    // Every durability key is made of step IDs.
    if let Some(group) = module
        .tables
        .groups
        .iter()
        .find(|group| runtara_durable_keys::validate_step_id(&group.step_id).is_err())
    {
        return Err(CompileError::StepId(group.step_id.clone()));
    }
    module.tables.carried = carried.map(str::to_string);
    let tables = if module.tables.sites.is_empty()
        && module.tables.groups.is_empty()
        && module.tables.carried.is_none()
    {
        None
    } else {
        let tables_json = module.tables.to_json().to_string();
        let tables_at = program.constant(tables_json.as_bytes());
        Some((tables_at, tables_json.len() as u32))
    };
    emit_run(
        &mut program,
        has_plug,
        tables,
        function,
        (stack, path),
        record,
    );
    let linked = link(rt, &program, true)?;

    let mut imports: Vec<Import> = rt
        .imports()
        .into_iter()
        .map(|(module, name)| Import {
            module,
            name,
            effect: None,
            role: Role::Plug,
        })
        .collect();
    imports.extend(module.imported.iter().map(|imported| Import {
        module: imported.module.clone(),
        name: imported.name.clone(),
        effect: imported.effect.clone(),
        role: imported.role,
    }));
    Ok(Compiled {
        module: linked.bytes,
        description: Description {
            steps: module.tables.groups,
            sites: module.tables.sites,
            imports,
            has_plug,
            carried: module.tables.carried,
            fingerprint: fingerprint(source, effects, rt.bytes, keep, carried),
        },
    })
}

/// `run`: install the plug, hand over the tables, decode the input, call the body, and write
/// the result's record.
fn emit_run(
    program: &mut Program,
    has_plug: bool,
    tables: Option<(u32, u32)>,
    body: u32,
    (stack, path): (u32, u32),
    record: u32,
) {
    let install = has_plug.then(|| program.runtime("rt_plug_install"));
    let set_tables = tables.map(|_| program.runtime("rt_tables"));
    let decode = program.runtime("rt_json_decode");
    let encode = program.runtime("rt_json_encode");
    let status = program.runtime("rt_failure_status");
    let text = program.runtime("rt_failure_text");
    let str_ptr = program.runtime("rt_str_ptr");
    let str_len = program.runtime("rt_str_len");
    let entry = program.declare(Signature::new(&[I32, I32], &[I32]));
    // Locals: 0 and 1 the input's text, 2 a handle, 3 the status.
    let mut f = Function::new([(2, I32)]);
    // Each step gives 0 when it fails, which leaves the block.
    f.instruction(&I::Block(BlockType::Empty));
    if let Some(install) = install {
        f.instruction(&I::Call(install));
    }
    if let (Some((ptr, len)), Some(set_tables)) = (tables, set_tables) {
        f.instruction(&I::I32Const(ptr as i32));
        f.instruction(&I::I32Const(len as i32));
        f.instruction(&I::Call(set_tables));
        f.instruction(&I::I32Eqz);
        f.instruction(&I::BrIf(0));
    }
    f.instruction(&I::LocalGet(0));
    f.instruction(&I::LocalGet(1));
    f.instruction(&I::Call(decode));
    f.instruction(&I::LocalTee(2));
    f.instruction(&I::I32Eqz);
    f.instruction(&I::BrIf(0));
    f.instruction(&I::LocalGet(2));
    f.instruction(&I::I32Const(stack as i32));
    f.instruction(&I::I32Const(path as i32));
    f.instruction(&I::Call(body));
    f.instruction(&I::LocalTee(2));
    f.instruction(&I::I32Eqz);
    f.instruction(&I::BrIf(0));
    f.instruction(&I::LocalGet(2));
    f.instruction(&I::Call(encode));
    f.instruction(&I::LocalTee(2));
    f.instruction(&I::I32Eqz);
    f.instruction(&I::BrIf(0));
    f.instruction(&I::I32Const(1));
    f.instruction(&I::LocalSet(3));
    f.instruction(&I::End);
    f.instruction(&I::LocalGet(3));
    f.instruction(&I::I32Eqz);
    f.instruction(&I::If(BlockType::Empty));
    f.instruction(&I::Call(status));
    f.instruction(&I::LocalSet(3));
    f.instruction(&I::Call(text));
    f.instruction(&I::LocalSet(2));
    f.instruction(&I::End);
    f.instruction(&I::I32Const(record as i32));
    f.instruction(&I::LocalGet(3));
    f.instruction(&store(0));
    f.instruction(&I::I32Const(record as i32));
    f.instruction(&I::LocalGet(2));
    f.instruction(&I::Call(str_ptr));
    f.instruction(&store(4));
    f.instruction(&I::I32Const(record as i32));
    f.instruction(&I::LocalGet(2));
    f.instruction(&I::Call(str_len));
    f.instruction(&store(8));
    f.instruction(&I::I32Const(record as i32));
    f.instruction(&I::End);
    program.define(entry, f, Some("run"));
}

/// Reject any `GExpr::Parallel` where two sibling branches introduce the same direct-child
/// step ID under the same enclosing step: parallel branches omit positional branch indices
/// from durability keys, so duplicate sibling step IDs would overwrite each other's records.
fn check_parallel_step_ids(expr: &GExpr) -> Result<(), CompileError> {
    use std::collections::HashSet;

    fn collect_direct_steps<'a>(expr: &'a GExpr, out: &mut HashSet<&'a str>) {
        match expr {
            GExpr::Group {
                step: Some(step), ..
            } => {
                out.insert(&step.id);
            }
            GExpr::Group {
                step: None,
                handler,
                body,
            } => {
                collect_direct_steps(body, out);
                if let Some(h) = handler {
                    collect_direct_steps(&h.body, out);
                }
            }
            GExpr::Lit { .. }
            | GExpr::Kw { .. }
            | GExpr::Big { .. }
            | GExpr::Ref { .. }
            | GExpr::Local { .. } => {}
            GExpr::Vector { items } | GExpr::Set { items } | GExpr::Recur { args: items } => {
                for item in items {
                    collect_direct_steps(item, out);
                }
            }
            GExpr::Entries { entries } => {
                for (k, v) in entries {
                    collect_direct_steps(k, out);
                    collect_direct_steps(v, out);
                }
            }
            GExpr::GetKey {
                target, default, ..
            } => {
                collect_direct_steps(target, out);
                if let Some(d) = default {
                    collect_direct_steps(d, out);
                }
            }
            GExpr::Call { args, .. } => {
                for arg in args {
                    collect_direct_steps(arg, out);
                }
            }
            GExpr::Coll {
                body,
                collection,
                init,
                ..
            } => {
                if let Some(i) = init {
                    collect_direct_steps(i, out);
                }
                collect_direct_steps(collection, out);
                collect_direct_steps(body, out);
            }
            GExpr::Let { bindings, body } | GExpr::Iterate { bindings, body } => {
                for b in bindings {
                    collect_pattern_defaults(&b.pattern, out);
                    collect_direct_steps(&b.value, out);
                }
                collect_direct_steps(body, out);
            }
            GExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_direct_steps(cond, out);
                collect_direct_steps(then_branch, out);
                if let Some(e) = else_branch {
                    collect_direct_steps(e, out);
                }
            }
            GExpr::Effect(call) => {
                collect_direct_steps(&call.input, out);
                if let Some(opt) = &call.options {
                    collect_direct_steps(opt, out);
                }
            }
            GExpr::Deadline { millis, body } => {
                collect_direct_steps(millis, out);
                collect_direct_steps(body, out);
            }
            GExpr::Loop {
                condition, body, ..
            } => {
                collect_direct_steps(condition, out);
                collect_direct_steps(body, out);
            }
            GExpr::Each {
                collection, body, ..
            } => {
                collect_direct_steps(collection, out);
                collect_direct_steps(body, out);
            }
            GExpr::Parallel { bodies } => {
                for (_, body) in bodies {
                    collect_direct_steps(body, out);
                }
            }
        }
    }

    fn collect_pattern_defaults<'a>(
        pattern: &'a runtara_lisp_forms::GPattern,
        out: &mut HashSet<&'a str>,
    ) {
        match pattern {
            runtara_lisp_forms::GPattern::Wildcard | runtara_lisp_forms::GPattern::Ident { .. } => {
            }
            runtara_lisp_forms::GPattern::Keys { defaults, .. } => {
                for d in defaults.values() {
                    collect_direct_steps(d, out);
                }
            }
            runtara_lisp_forms::GPattern::Vector { items, rest } => {
                for item in items {
                    collect_pattern_defaults(item, out);
                }
                if let Some(r) = rest {
                    collect_pattern_defaults(r, out);
                }
            }
        }
    }

    fn walk(expr: &GExpr) -> Result<(), CompileError> {
        if let GExpr::Parallel { bodies } = expr {
            let mut seen: HashSet<&str> = HashSet::new();
            for (_, body) in bodies {
                let mut branch_steps: HashSet<&str> = HashSet::new();
                collect_direct_steps(body, &mut branch_steps);
                for id in branch_steps {
                    if !seen.insert(id) {
                        return Err(CompileError::DuplicateParallelStep(id.to_string()));
                    }
                }
            }
        }
        match expr {
            GExpr::Lit { .. }
            | GExpr::Kw { .. }
            | GExpr::Big { .. }
            | GExpr::Ref { .. }
            | GExpr::Local { .. } => {}
            GExpr::Vector { items } | GExpr::Set { items } | GExpr::Recur { args: items } => {
                for item in items {
                    walk(item)?;
                }
            }
            GExpr::Entries { entries } => {
                for (k, v) in entries {
                    walk(k)?;
                    walk(v)?;
                }
            }
            GExpr::GetKey {
                target, default, ..
            } => {
                walk(target)?;
                if let Some(d) = default {
                    walk(d)?;
                }
            }
            GExpr::Call { args, .. } => {
                for arg in args {
                    walk(arg)?;
                }
            }
            GExpr::Coll {
                body,
                collection,
                init,
                ..
            } => {
                if let Some(i) = init {
                    walk(i)?;
                }
                walk(collection)?;
                walk(body)?;
            }
            GExpr::Let { bindings, body } | GExpr::Iterate { bindings, body } => {
                for b in bindings {
                    walk_pattern(&b.pattern)?;
                    walk(&b.value)?;
                }
                walk(body)?;
            }
            GExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                walk(cond)?;
                walk(then_branch)?;
                if let Some(e) = else_branch {
                    walk(e)?;
                }
            }
            GExpr::Effect(call) => {
                walk(&call.input)?;
                if let Some(opt) = &call.options {
                    walk(opt)?;
                }
            }
            GExpr::Deadline { millis, body } => {
                walk(millis)?;
                walk(body)?;
            }
            GExpr::Loop {
                condition, body, ..
            } => {
                walk(condition)?;
                walk(body)?;
            }
            GExpr::Each {
                collection, body, ..
            } => {
                walk(collection)?;
                walk(body)?;
            }
            GExpr::Parallel { bodies } => {
                for (_, body) in bodies {
                    walk(body)?;
                }
            }
            GExpr::Group { handler, body, .. } => {
                walk(body)?;
                if let Some(h) = handler {
                    walk(&h.body)?;
                }
            }
        }
        Ok(())
    }

    fn walk_pattern(pattern: &runtara_lisp_forms::GPattern) -> Result<(), CompileError> {
        match pattern {
            runtara_lisp_forms::GPattern::Wildcard | runtara_lisp_forms::GPattern::Ident { .. } => {
            }
            runtara_lisp_forms::GPattern::Keys { defaults, .. } => {
                for d in defaults.values() {
                    walk(d)?;
                }
            }
            runtara_lisp_forms::GPattern::Vector { items, rest } => {
                for item in items {
                    walk_pattern(item)?;
                }
                if let Some(r) = rest {
                    walk_pattern(r)?;
                }
            }
        }
        Ok(())
    }

    walk(expr)
}
