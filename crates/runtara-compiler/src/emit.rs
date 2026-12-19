// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The general kernel emitted as wasm: one function for an expression.
//!
//! # What is emitted
//!
//! A value is a handle, an `i32`, and never 0. Every call that can fail is followed by a
//! test, and a failure leaves at once: to the nearest group that handles or reports it, or out of
//! the function with 0. What failed (a refusal, an effect's error, a suspension) is the
//! runtime's to know; emitted code only stops.
//!
//! The arguments of a call are written into a stack of handles in memory, not kept in wasm
//! locals. How deep an expression is in that stack is known when it is emitted, so each
//! argument has a fixed place: a call at depth `d` with `n` arguments uses places `d` to
//! `d + n`, and its argument `k` is evaluated at depth `d + k`. Nothing in the runtime calls
//! back into emitted code, so the places below are untouched while an operator runs.
//!
//! The function of a collection form (`filter`, `mapv`, `reduce` and the rest) is emitted in
//! place as a loop over the collection's items. Each iteration runs in a handle scope of its
//! own that only its result survives, and the whole form in another that only the form's
//! result survives.
//!
//! An effect call is three steps: the runtime begins it (it checks the required inputs,
//! encodes the arguments and asks the plug), this code calls the effect's import unless the
//! runtime said not to, and the runtime ends it (it tells the plug and gives the value). The
//! import is
//!
//! ```text
//! (site: i32, path: i32, path_len: i32, args: i32, args_len: i32, expiry: i64, out: i32) -> i32
//! ```
//!
//! - `site` and the `path_len` 32-bit integers at `path` say where in the program the call
//!   is, the same on every run: an identity for a host that must not act twice.
//! - `args` is JSON text, an object: `input`, and `options` when the call has any.
//! - `expiry` is when the call must have answered by, in the clock's milliseconds: the
//!   expiry of the deadline the call is under, or -1 under none. A call made too late is the
//!   import's to fail.
//! - The import writes its answer's bytes into memory it takes from the program's `alloc`,
//!   and their address and length, two 32-bit integers, at `out`.
//! - It returns 0 when the bytes are the effect's value as JSON, 1 when they are its error,
//!   and 2 for "not yet", when they say what would wake the program.
//!
//! A runtime module that exports a function under the import's module and name, joined by a
//! dot, answers the effect itself: that function is called and nothing is imported.
//!
//! An effect declared with a function it is handed (`EffectImports::handed`) has one more
//! parameter, last, on its call and its start: the index in the module's function table of
//! that function, which the module imports.

use std::collections::{BTreeMap, HashMap};

use runtara_lisp::pure_expr::{CollOp, PureExprOp};
use runtara_lisp::span::Span;
use runtara_lisp::{CoreType, EffectDeclarations, EffectName, HandedImport, ImportName};
use runtara_lisp_forms::{EffectCall, FailPlace, GBinding, GExpr, GPattern, Handler, Step};
use runtara_lisp_rt::tables::{self, Entry, Tables};
use serde_json::Value;
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

use crate::link::{Program, Signature};
use crate::liveness::StepLiveness;
use crate::workflow::Live;

/// `nil`'s handle, and the booleans': see `runtara_lisp_rt::handles`.
const NIL: i32 = 1;
const TRUE: i32 = 2;
const FALSE: i32 = 3;

/// The parameters of an expression's function: the input's handle, the address of the stack
/// of handles, and the address of the path.
const INPUT: u32 = 0;
const STACK: u32 = 1;
const PATH: u32 = 2;
/// The local a test keeps the handle in.
const TESTED: u32 = 3;
const FIRST_FREE_LOCAL: u32 = 4;

pub(crate) const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

pub(crate) fn store(offset: u32) -> I<'static> {
    I::I32Store(MemArg {
        offset: u64::from(offset),
        align: 2,
        memory_index: 0,
    })
}

fn store64() -> I<'static> {
    I::I64Store(MemArg {
        offset: 0,
        align: 2,
        memory_index: 0,
    })
}

fn load(offset: u32) -> I<'static> {
    I::I32Load(MemArg {
        offset: u64::from(offset),
        align: 2,
        memory_index: 0,
    })
}

pub use crate::link::RUNTARA;

/// What an imported function is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// The runtime module's plug imports it.
    Plug,
    /// Calls an effect and returns its outcome.
    Call,
    /// Begins a call of an effect and returns a ticket.
    Start,
    /// Waits until every ticket given has an answer, or can only have one after a suspension.
    Wait,
    /// Gives the answer of the call started under a ticket.
    Take,
    /// Handed to an effect's call, by its index in the function table.
    Handed,
}

/// A function the program imports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Imported {
    pub(crate) module: String,
    pub(crate) name: String,
    pub(crate) effects: Vec<EffectName>,
    pub(crate) role: Role,
}

/// What the functions of one module share: the effects it may call, its tables, and the
/// imports it has asked for.
pub(crate) struct Module<'d> {
    /// The declared effects. `None` where no effect can be: a pure expression.
    effects: Option<&'d EffectDeclarations>,
    /// Whether the runtime module has a plug. Without one, nothing is emitted for a group.
    pub(crate) has_plug: bool,
    pub(crate) tables: Tables,
    /// Source span for each step in `tables.groups` (off-Wasm, for `Description`).
    pub(crate) step_spans: Vec<Option<Span>>,
    /// Source span for each site in `tables.sites` (off-Wasm, for `Description`).
    pub(crate) site_spans: Vec<Option<Span>>,
    /// Source span for each `fail` in `tables.fails` (off-Wasm, for `Description`).
    pub(crate) fail_spans: Vec<Option<Span>>,
    /// Whether each site in `tables.sites` was synthesized by the compiler (e.g. a deadline
    /// clock read), kept off-Wasm for `Description`.
    pub(crate) synthetic_sites: Vec<bool>,
    /// Whether any declared effect can be started: then a parallel form runs its bodies
    /// ahead to start their calls before it runs them in order.
    pub(crate) ahead: bool,
    /// Every function the program imports, in the module's order.
    pub(crate) imported: Vec<Imported>,
    /// The import that calls each effect called, and the one that starts it, by the
    /// effect's name.
    calls: BTreeMap<EffectName, u32>,
    starts: BTreeMap<EffectName, u32>,
    /// The place in the function table of the function each effect called is handed.
    handed: BTreeMap<EffectName, u32>,
    /// The imports that wait for started calls and take their answers.
    waits: Option<(u32, u32)>,
    /// Where an import writes the address and length of its answer.
    out: u32,
    /// Next 0-based site ordinal per enclosing group (`None` for sites outside every group).
    site_ordinals: BTreeMap<Option<u32>, u32>,
    /// The effects called that are not declared.
    pub(crate) undeclared: Vec<EffectName>,
    /// Whether a deadline was met with no effect declared as the clock.
    pub(crate) no_clock: bool,
    /// How many effects and parallel forms were emitted with places of the stack of handles
    /// in use around them: none, once the program is settled (`crate::settle`).
    pub(crate) held_at_suspension: usize,
    /// For each site, by its id, what is live there, in the order a capture holds it: `None`
    /// where what is live is not all in bindings and forms' own state (inside a parallel
    /// form, or a `:keys` default).
    pub(crate) live: Vec<Option<Vec<Live>>>,
    /// For each parallel form a capture can be taken at, by its first site's id: what is
    /// live around it, in the order the capture holds it. The sites inside keep no live map.
    pub(crate) forms: BTreeMap<u32, Vec<Live>>,
    /// What a body of a parallel form that no other is around holds at each site where it
    /// can stop and keep it: from the body's start, what is live there.
    pub(crate) frames: BTreeMap<u32, Vec<Live>>,
}

/// A body of a parallel form that no other is around, being emitted: how deep the forms,
/// what is live and the path were where it begins. It keeps where it stops.
#[derive(Clone, Copy)]
struct FrameBase {
    uncapturable: u32,
    in_ahead_depth: u32,
    live: usize,
    path_depth: u32,
}

/// A parallel form that a capture can be taken at where it suspends: its first site, what
/// is live around it, and the path and deadlines around it.
struct FormTarget {
    site: u32,
    live: Vec<(Live, Held)>,
    path_depth: u32,
    deadlines: u32,
}

/// Where the values the bodies of a parallel form gave are: one local for each body, or a
/// mapping form's results so far.
#[derive(Clone, Copy)]
enum Results<'r> {
    Locals(&'r [u32]),
    Buffer { buffer: u32, at: u32 },
}

impl<'d> Module<'d> {
    pub(crate) fn new(
        program: &mut Program,
        effects: Option<&'d EffectDeclarations>,
        has_plug: bool,
    ) -> Self {
        Self {
            ahead: effects.is_some_and(|e| e.iter().any(|d| d.imports.start.is_some())),
            imported: Vec::new(),
            calls: BTreeMap::new(),
            starts: BTreeMap::new(),
            handed: BTreeMap::new(),
            waits: None,
            effects,
            has_plug,
            tables: Tables::default(),
            step_spans: Vec::new(),
            site_spans: Vec::new(),
            fail_spans: Vec::new(),
            synthetic_sites: Vec::new(),
            out: program.scratch(8),
            site_ordinals: BTreeMap::new(),
            undeclared: Vec::new(),
            no_clock: false,
            held_at_suspension: 0,
            live: Vec::new(),
            forms: BTreeMap::new(),
            frames: BTreeMap::new(),
        }
    }

    /// Whether `expr` contains a call to any declared effect with a `start` import (or a
    /// deadline whose clock effect has a `start` import).
    fn has_startable_effect(&self, expr: &GExpr) -> bool {
        let Some(effects) = self.effects else {
            return false;
        };
        let clock_startable = self
            .clock()
            .and_then(|c| effects.get(c.namespace(), c.member()))
            .is_some_and(|d| d.imports.start.is_some());
        let mut found = false;
        expr.walk(&mut |node| match node {
            GExpr::Effect(call) => {
                if effects
                    .get(call.effect.namespace(), call.effect.member())
                    .is_some_and(|d| d.imports.start.is_some())
                {
                    found = true;
                }
            }
            GExpr::Deadline { .. } if clock_startable => {
                found = true;
            }
            _ => {}
        });
        found
    }

    /// The effect declared as the clock.
    fn clock(&self) -> Option<EffectName> {
        self.effects?
            .iter()
            .find(|declared| declared.clock)
            .map(|declared| declared.name.clone())
    }

    fn import(
        &mut self,
        program: &mut Program,
        name: &ImportName,
        signature: Signature,
        effect: Option<&EffectName>,
        role: Role,
    ) -> u32 {
        // A runtime module that exports the function answers it itself: nothing is imported.
        if let Some(answered) = program.answered(&name.module, &name.name, &signature) {
            return answered;
        }
        self.note_import(name, effect, role);
        program.import(&name.module, &name.name, signature)
    }

    /// Note a function the program imports, preserving every effect that shares one import.
    fn note_import(&mut self, name: &ImportName, effect: Option<&EffectName>, role: Role) {
        if let Some(known) = self
            .imported
            .iter_mut()
            .find(|known| known.module == name.module && known.name == name.name)
        {
            if let Some(effect) = effect
                && !known.effects.contains(effect)
            {
                known.effects.push(effect.clone());
            }
        } else {
            self.imported.push(Imported {
                module: name.module.clone(),
                name: name.name.clone(),
                effects: effect.cloned().into_iter().collect(),
                role,
            });
        }
    }

    /// The place in the function table of the function `effect` is handed.
    fn hand(&mut self, program: &mut Program, effect: &EffectName, handed: &HandedImport) -> u32 {
        if let Some(place) = self.handed.get(effect) {
            return *place;
        }
        let core = |ty: &CoreType| match ty {
            CoreType::I32 => ValType::I32,
            CoreType::I64 => ValType::I64,
            CoreType::F32 => ValType::F32,
            CoreType::F64 => ValType::F64,
        };
        let signature = Signature {
            params: handed.params.iter().map(core).collect(),
            results: handed.results.iter().map(core).collect(),
        };
        self.note_import(&handed.import, Some(effect), Role::Handed);
        let place = program.handed(&handed.import.module, &handed.import.name, signature);
        self.handed.insert(effect.clone(), place);
        place
    }

    /// A new effect site for `call`: the import that calls the effect, the one that starts
    /// it when it has one, the site's id, and the place in the function table of the
    /// function the call is handed, when it is handed one. `None` when the effect is not
    /// declared, which is noted.
    fn site(
        &mut self,
        program: &mut Program,
        call: &EffectCall,
        group: Option<&u32>,
        need_start: bool,
        path: &[Entry],
        synthetic: bool,
    ) -> Option<(u32, Option<u32>, u32, Option<u32>)> {
        let name = &call.effect;
        let Some(declared) = self
            .effects
            .and_then(|e| e.get(name.namespace(), name.member()))
        else {
            self.undeclared.push(name.clone());
            return None;
        };
        let handed = declared
            .imports
            .handed
            .as_ref()
            .map(|handed| self.hand(program, name, handed));
        // A call that is handed a function takes its place in the table, last.
        let with_handed = |params: &[ValType]| {
            let mut params = params.to_vec();
            params.extend(handed.map(|_| I32));
            Signature::new(&params, &[I32])
        };
        let import = match self.calls.get(name) {
            Some(import) => *import,
            None => {
                let signature = with_handed(&[I32, I32, I32, I32, I32, I64, I32]);
                let import = self.import(
                    program,
                    &declared.imports.call,
                    signature,
                    Some(name),
                    Role::Call,
                );
                self.calls.insert(name.clone(), import);
                import
            }
        };
        let start = if !need_start {
            None
        } else {
            match (&declared.imports.start, self.starts.get(name)) {
                (None, _) => None,
                (Some(_), Some(start)) => Some(*start),
                (Some(start), None) => {
                    let signature = with_handed(&[I32, I32, I32, I32, I32, I64]);
                    let import = self.import(program, start, signature, Some(name), Role::Start);
                    self.starts.insert(name.clone(), import);
                    Some(import)
                }
            }
        };
        let enclosing = group.copied();
        let entry = self.site_ordinals.entry(enclosing).or_insert(0);
        let ordinal = *entry;
        *entry += 1;
        self.tables.sites.push(tables::Site {
            effect: name.to_string(),
            group: enclosing,
            ordinal,
            path: path.to_vec(),
            required: declared
                .signature
                .required_inputs()
                .map(|input| tables::RequiredInput {
                    name: input.name.clone(),
                    data_type: input.data_type.map_or("any", |t| t.as_str()).to_string(),
                })
                .collect(),
        });
        self.site_spans.push(call.span);
        self.synthetic_sites.push(synthetic);
        Some((import, start, self.tables.sites.len() as u32 - 1, handed))
    }

    /// The imports that wait for a set of started calls and take the answer of one: asked for
    /// when a parallel form is emitted.
    fn waits(&mut self, program: &mut Program) -> (u32, u32) {
        if let Some(waits) = self.waits {
            return waits;
        }
        let wait = self.import(
            program,
            &ImportName::new(RUNTARA, "wait"),
            Signature::new(&[I32, I32], &[]),
            None,
            Role::Wait,
        );
        let take = self.import(
            program,
            &ImportName::new(RUNTARA, "take"),
            Signature::new(&[I32, I32], &[I32]),
            None,
            Role::Take,
        );
        self.waits = Some((wait, take));
        (wait, take)
    }

    /// A new group: its id.
    fn group(
        &mut self,
        step: &Step,
        path: &[Entry],
        parent: Option<u32>,
        liveness: StepLiveness,
    ) -> u32 {
        self.tables.groups.push(tables::Group {
            step_id: step.id.clone(),
            kind: step.kind.clone(),
            effect: step.effect.clone(),
            name: step.name.clone(),
            path: path.to_vec(),
            parent,
            id_from: step.id_from,
            result_used: liveness.result_used,
            caught: liveness.caught,
        });
        self.step_spans.push(step.span);
        self.tables.groups.len() as u32 - 1
    }

    /// A new `fail` with a place: its id.
    fn fail(&mut self, place: &FailPlace, path: &[Entry], group: Option<u32>, caught: bool) -> u32 {
        self.tables.fails.push(tables::Fail {
            id: place.id.clone(),
            id_from: place.id_from,
            group,
            path: path.to_vec(),
            caught,
        });
        self.fail_spans.push(place.span);
        self.tables.fails.len() as u32 - 1
    }
}

/// The ids a body was given when it was emitted: of its effect sites and its groups, in the
/// order it asked for them.
///
/// A parallel form emits each of its bodies twice, once to run ahead and once to run in its
/// turn. Both are the same sites and the same groups, so the second emission is given the
/// ids of the first.
#[derive(Clone, Copy)]
enum Given {
    Site(Option<(u32, Option<u32>, u32, Option<u32>)>),
    Group(u32),
    Fail(u32),
}

enum Ids {
    /// The ids being given are noted, for a second emission.
    Noting(Vec<Given>),
    /// The ids of a first emission are given again, in order; then the id the first
    /// emission's next site had.
    Again(std::collections::VecDeque<Given>, u32),
}

/// The emission of one expression's function.
pub(crate) struct Emit<'a, 'd> {
    pub(crate) program: &'a mut Program,
    pub(crate) module: &'a mut Module<'d>,
    pub(crate) code: Vec<I<'static>>,
    next_local: u32,
    free_locals: Vec<u32>,
    /// How many places of the stack of handles the function uses.
    pub(crate) deepest: u32,
    /// The names in scope and the local each is in, innermost last.
    bound: Vec<(String, u32)>,
    /// How many blocks are open where the next instruction goes.
    nesting: u32,
    /// The blocks a failure branches out of, innermost last: for each, how many blocks were
    /// open inside it when it was opened. With none, a failure returns from the function.
    catching: Vec<u32>,
    /// The groups around the expression being emitted, innermost last.
    groups: Vec<u32>,
    /// How many loops and parallel forms are around the expression being emitted: the
    /// length of the path there.
    path_depth: u32,
    /// The longest path in the function.
    deepest_path: u32,
    /// What each entry of the path is: a pass of the group that was innermost where the
    /// entry began (the step whose loop or mapping form counts it), or a parallel body.
    path_groups: Vec<Entry>,
    /// The emissions under way that share ids with another, innermost last.
    ids: Vec<Ids>,
    /// The pure loops around the expression being emitted, innermost last: where a `recur`
    /// goes back to.
    iterating: Vec<Iterating>,
    /// Static per-step liveness facts keyed by `GExpr::Group` pointer address.
    liveness: HashMap<*const GExpr, StepLiveness>,
    /// Cached locals for repeated top-level `GExpr::Ref` roots (e.g. `"data"`).
    cached_roots: HashMap<String, u32>,
    /// Nesting depth inside `waves_ahead` emissions: > 0 when emitted code may run ahead.
    in_ahead_depth: u32,
    /// What is live around the expression being emitted, outermost first: what a site there
    /// captures where the program suspends.
    live: Vec<(Live, Held)>,
    /// How many deadlines are around the expression being emitted.
    deadlines: u32,
    /// How many forms around the expression being emitted hold what no capture takes: a
    /// parallel form's other bodies, a `:keys` pattern's keys while a default runs.
    uncapturable: u32,
    /// Under a plug, the local holding the site a capture being restored was taken at, or -1:
    /// while it is a site, the program is on its way down to it ([`Emit::rewinding`]).
    target: Option<u32>,
    /// The body being emitted to run ahead and keep where it stops, if any.
    frame: Option<FrameBase>,
}

/// Where a live value is held.
#[derive(Debug, Clone, Copy)]
enum Held {
    Local(u32),
    /// The handles of a mapping form's results so far: `at` of them, at `buffer`.
    Results {
        buffer: u32,
        at: u32,
    },
}

/// The name a pattern binds its whole value to, if any.
fn pattern_name(pattern: &GPattern) -> Option<String> {
    match pattern {
        GPattern::Ident { name } => Some(name.clone()),
        GPattern::Keys { as_name, .. } | GPattern::Vector { as_name, .. } => as_name.clone(),
        GPattern::Wildcard => None,
    }
}

/// A loop being emitted.
struct Iterating {
    /// How many blocks were open inside the wasm loop when it was opened.
    opened_at: u32,
    /// The local each binding's value is carried in.
    carried: Vec<u32>,
    /// The pass-counter local when `track_path == true`, incremented by `recur`.
    counter: Option<u32>,
}

impl<'a, 'd> Emit<'a, 'd> {
    pub(crate) fn new(
        program: &'a mut Program,
        module: &'a mut Module<'d>,
        liveness: HashMap<*const GExpr, StepLiveness>,
    ) -> Self {
        Self {
            program,
            module,
            code: Vec::new(),
            next_local: FIRST_FREE_LOCAL,
            free_locals: Vec::new(),
            deepest: 0,
            bound: Vec::new(),
            nesting: 0,
            catching: Vec::new(),
            groups: Vec::new(),
            path_depth: 0,
            deepest_path: 0,
            path_groups: Vec::new(),
            ids: Vec::new(),
            iterating: Vec::new(),
            liveness,
            cached_roots: HashMap::new(),
            in_ahead_depth: 0,
            live: Vec::new(),
            deadlines: 0,
            uncapturable: 0,
            target: None,
            frame: None,
        }
    }

    /// Emit the root expression of a function, hoisting repeated top-level `Ref` root lookups
    /// into locals at function entry.
    pub(crate) fn expr_root(&mut self, expr: &GExpr) {
        if self.module.has_plug && expr.has_effect() {
            let target = self.local();
            self.rt("rt_restore_target");
            self.op(I::LocalSet(target));
            self.target = Some(target);
        }
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        count_ref_roots(expr, false, &mut counts);
        for (root, count) in counts {
            if count >= 2 {
                let local = self.local();
                self.op(I::LocalGet(INPUT));
                self.text(root);
                self.op(I::I32Const(NIL));
                self.rt("rt_field");
                self.op(I::LocalSet(local));
                self.cached_roots.insert(root.to_string(), local);
            }
        }
        self.expr(expr, 0);
    }

    /// The function's body, once [`Emit::expr`] has emitted its expression: its locals and
    /// its instructions.
    pub(crate) fn finish(mut self) -> (Function, u32, u32) {
        self.code.push(I::End);
        let mut function = Function::new([(self.next_local - FIRST_FREE_LOCAL + 1, I32)]);
        for instruction in &self.code {
            function.instruction(instruction);
        }
        (function, self.deepest, self.deepest_path)
    }

    /// An id for the body being emitted: the one its first emission was given, or a new one
    /// from `new`, which is noted where a second emission will follow.
    fn given(&mut self, level: usize, new: &mut dyn FnMut(&mut Self) -> Given) -> Given {
        if level == 0 {
            return new(self);
        }
        if let Ids::Again(first, _) = &mut self.ids[level - 1] {
            return first
                .pop_front()
                .expect("a body is emitted the same way twice");
        }
        let given = self.given(level - 1, new);
        if let Ids::Noting(noted) = &mut self.ids[level - 1] {
            noted.push(given);
        }
        given
    }

    fn site(
        &mut self,
        call: &EffectCall,
        synthetic: bool,
    ) -> Option<(u32, Option<u32>, u32, Option<u32>)> {
        let level = self.ids.len();
        let need_start = self.in_ahead_depth > 0;
        let given = self.given(level, &mut |emit| {
            Given::Site(emit.module.site(
                emit.program,
                call,
                emit.groups.last(),
                need_start,
                &emit.path_groups,
                synthetic,
            ))
        });
        match given {
            Given::Site(site) => site,
            Given::Group(_) | Given::Fail(_) => {
                unreachable!("a body is emitted the same way twice")
            }
        }
    }

    fn group_id(&mut self, step: &Step, liveness: StepLiveness) -> u32 {
        let level = self.ids.len();
        match self.given(level, &mut |emit| {
            Given::Group(emit.module.group(
                step,
                &emit.path_groups,
                emit.groups.last().copied(),
                liveness,
            ))
        }) {
            Given::Group(id) => id,
            Given::Site(_) | Given::Fail(_) => {
                unreachable!("a body is emitted the same way twice")
            }
        }
    }

    fn fail_id(&mut self, place: &FailPlace, caught: bool) -> u32 {
        let level = self.ids.len();
        match self.given(level, &mut |emit| {
            Given::Fail(emit.module.fail(
                place,
                &emit.path_groups,
                emit.groups.last().copied(),
                caught,
            ))
        }) {
            Given::Fail(id) => id,
            Given::Site(_) | Given::Group(_) => {
                unreachable!("a body is emitted the same way twice")
            }
        }
    }

    /// `(fail args...)` at a place of its own: the operator, then the plug told of the error
    /// it raised, before the error unwinds.
    fn fail_at(&mut self, node: &GExpr, place: &FailPlace, args: &[GExpr], depth: u32) {
        let caught = self
            .liveness
            .get(&(node as *const GExpr))
            .is_none_or(|l| l.caught);
        let id = self.fail_id(place, caught);
        self.places_of(args, depth);
        self.place(depth);
        self.op(I::I32Const(args.len() as i32));
        self.rt("rt_op_fail");
        if self.module.has_plug {
            self.op(I::I32Const(id as i32));
            self.path();
            self.rt("rt_fail_report");
        }
        self.test();
    }

    fn op(&mut self, instruction: I<'static>) {
        match instruction {
            I::Block(_) | I::Loop(_) | I::If(_) => self.nesting += 1,
            I::End => self.nesting -= 1,
            _ => {}
        }
        self.code.push(instruction);
    }

    fn ops<const N: usize>(&mut self, instructions: [I<'static>; N]) {
        for instruction in instructions {
            self.op(instruction);
        }
    }

    /// Leave for where a failure goes: the nearest block that catches, or out of the
    /// function with 0. What is unwinding is the runtime's to know.
    fn fail(&mut self) {
        match self.catching.last() {
            Some(opened_at) => self.op(I::Br(self.nesting - opened_at)),
            None => self.ops([I::I32Const(0), I::Return]),
        }
    }

    /// Open a block that catches failures: until [`Emit::end_catching`], a failure branches
    /// to just past the block's end.
    fn catch(&mut self) {
        self.op(I::Block(BlockType::Empty));
        self.catching.push(self.nesting);
    }

    fn end_catching(&mut self) {
        self.catching.pop();
    }

    /// The path where the expression being emitted is: its address and its length. Its
    /// entries are 32-bit integers in memory, one for each loop and parallel form around the
    /// expression, written by [`Emit::enter_path`].
    fn path(&mut self) {
        self.ops([I::LocalGet(PATH), I::I32Const(self.path_depth as i32)]);
    }

    /// Go one level deeper in the path: until [`Emit::leave_path`], the entry at this depth
    /// is the 32-bit integer in `entry`, which the code around keeps up to date with
    /// [`Emit::set_path`].
    fn enter_path(&mut self) {
        self.path_depth += 1;
        self.deepest_path = self.deepest_path.max(self.path_depth);
        // A loop or mapping form is always a step's: `check_tree` refused any other.
        let owner = self
            .groups
            .last()
            .copied()
            .expect("a loop or mapping form is inside a step");
        self.path_groups.push(Entry::Pass(owner));
    }

    /// Go one level deeper in the path for a parallel form: the runtime path still carries
    /// the branch index (for ticket and group-enter tables), while durability keys omit it
    /// because each body is a step of its own, named after its binding.
    fn enter_parallel_path(&mut self) {
        self.path_depth += 1;
        self.deepest_path = self.deepest_path.max(self.path_depth);
        self.path_groups.push(Entry::Branch);
    }

    fn leave_path(&mut self) {
        self.path_depth -= 1;
        self.path_groups.pop();
    }

    /// Write the innermost entry of the path: the value of the local `entry`.
    fn set_path(&mut self, entry: u32) {
        let offset = (self.path_depth - 1) * 4;
        self.ops([I::LocalGet(PATH), I::LocalGet(entry), store(offset)]);
    }

    /// Call a function the runtime module exports.
    fn rt(&mut self, export: &str) {
        let function = self.program.runtime(export);
        self.op(I::Call(function));
    }

    fn local(&mut self) -> u32 {
        self.free_locals.pop().unwrap_or_else(|| {
            self.next_local += 1;
            self.next_local - 1
        })
    }

    fn free(&mut self, locals: &[u32]) {
        self.free_locals.extend_from_slice(locals);
    }

    /// Note that the function uses the stack of handles up to `depth` places.
    fn uses(&mut self, depth: u32) {
        self.deepest = self.deepest.max(depth);
    }

    /// Note what is live at `site`, and whether a capture there can take it all.
    fn live_at(&mut self, site: u32) -> bool {
        let capturable = self.uncapturable == 0 && self.in_ahead_depth == 0;
        let index = site as usize;
        if self.module.live.len() <= index {
            self.module.live.resize(index + 1, None);
        }
        if capturable {
            self.module.live[index] = Some(self.live.iter().map(|(l, _)| l.clone()).collect());
        }
        capturable
    }

    /// On the handle on the wasm stack: where it is 0 because the program is suspending,
    /// take what is live at `site`. The handle is left as it was.
    fn capture(&mut self, site: u32) {
        self.ops([I::LocalTee(TESTED), I::I32Eqz, I::If(BlockType::Empty)]);
        self.rt("rt_suspending");
        self.op(I::If(BlockType::Empty));
        for (_, held) in self.live.clone() {
            match held {
                Held::Local(local) => {
                    self.op(I::LocalGet(local));
                    self.rt("rt_capture");
                }
                Held::Results { buffer, at } => {
                    self.ops([I::LocalGet(buffer), I::LocalGet(at)]);
                    self.rt("rt_capture_items");
                }
            }
        }
        self.op(I::I32Const(site as i32));
        self.path();
        self.op(I::I32Const(self.deadlines as i32));
        self.rt("rt_capture_end");
        self.ops([I::End, I::End, I::LocalGet(TESTED)]);
    }

    /// Where a capture being restored was taken at `site`: the program is where it was, with
    /// what it held, and runs on from here as any run does.
    fn arrive(&mut self, site: u32) {
        let Some(target) = self.target else {
            return;
        };
        self.ops([
            I::LocalGet(target),
            I::I32Const(site as i32),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::I32Const(site as i32),
        ]);
        self.rt("rt_restore_end");
        self.ops([I::I32Eqz, I::If(BlockType::Empty)]);
        self.fail();
        self.ops([I::End, I::I32Const(-1), I::LocalSet(target), I::End]);
    }

    /// A parallel form whose bodies are about to be emitted, which suspends where any body
    /// waits: under a plug, where no other parallel form is around it, a capture can be
    /// taken around it, with its first site as the target. A restore to it arrives here and
    /// runs the form as on a replay.
    fn form_target(&mut self, suspends: bool) -> Option<FormTarget> {
        if !suspends || !self.module.has_plug || self.uncapturable > 0 || self.in_ahead_depth > 0 {
            return None;
        }
        let site = self.sites();
        let live = self.live.iter().map(|(l, _)| l.clone());
        let live = live.chain([Live::Bodies]).collect();
        self.module.forms.insert(site, live);
        self.arrive(site);
        Some(FormTarget {
            site,
            live: self.live.clone(),
            path_depth: self.path_depth,
            deadlines: self.deadlines,
        })
    }

    /// Where a parallel form suspends: take what is live around it, then the values its
    /// bodies gave, as one vector. The runtime adds what each body that waits kept.
    fn capture_form(&mut self, form: &FormTarget, results: Results) {
        for (_, held) in &form.live {
            match *held {
                Held::Local(local) => {
                    self.op(I::LocalGet(local));
                    self.rt("rt_capture");
                }
                Held::Results { buffer, at } => {
                    self.ops([I::LocalGet(buffer), I::LocalGet(at)]);
                    self.rt("rt_capture_items");
                }
            }
        }
        match results {
            Results::Locals(values) => {
                for value in values {
                    self.op(I::LocalGet(*value));
                    self.rt("rt_capture");
                }
                self.op(I::I32Const(values.len() as i32));
                self.rt("rt_capture_vector");
            }
            Results::Buffer { buffer, at } => {
                self.ops([I::LocalGet(buffer), I::LocalGet(at)]);
                self.rt("rt_capture_items");
            }
        }
        self.ops([
            I::I32Const(form.site as i32),
            I::LocalGet(PATH),
            I::I32Const(form.path_depth as i32),
            I::I32Const(form.deadlines as i32),
        ]);
        self.rt("rt_capture_form_end");
    }

    /// Whether code emitted here can be gone down into: outside every parallel form, or in a
    /// body that keeps frames and outside every form inside it.
    fn rewindable(&self) -> bool {
        match self.frame {
            Some(base) => {
                self.uncapturable == base.uncapturable && self.in_ahead_depth == base.in_ahead_depth
            }
            None => self.uncapturable == 0 && self.in_ahead_depth == 0,
        }
    }

    /// Where a body that keeps frames can stop at `site`: the body, noting the site.
    fn frame_site(&mut self, site: u32) -> Option<FrameBase> {
        let base = self.frame?;
        if !self.rewindable() {
            return None;
        }
        let live = self.live[base.live..].iter().map(|(l, _)| l.clone());
        self.module.frames.insert(site, live.collect());
        Some(base)
    }

    /// On the handle on the wasm stack: where it is 0 because the body stopped here, run
    /// ahead where no answer is known yet or in its turn where it suspends, keep what the
    /// body holds. The handle is left.
    fn keep_frame(&mut self, site: u32, base: FrameBase) {
        self.ops([I::LocalTee(TESTED), I::I32Eqz, I::If(BlockType::Empty)]);
        self.rt("rt_frame_stopping");
        self.op(I::If(BlockType::Empty));
        let held: Vec<Held> = self.live[base.live..].iter().map(|(_, h)| *h).collect();
        for held in held {
            match held {
                Held::Local(local) => {
                    self.op(I::LocalGet(local));
                    self.rt("rt_capture");
                }
                Held::Results { buffer, at } => {
                    self.ops([I::LocalGet(buffer), I::LocalGet(at)]);
                    self.rt("rt_capture_items");
                }
            }
        }
        self.op(I::I32Const(site as i32));
        self.path();
        self.op(I::I32Const(base.path_depth as i32));
        self.rt("rt_frame_keep");
        self.ops([I::End, I::End, I::LocalGet(TESTED)]);
    }

    /// The next site's id: how many sites have ids so far, or, in a second emission of a
    /// body, the id its first emission gave the site there.
    fn sites(&self) -> u32 {
        // The ids are given by the innermost second emission, as [`Emit::given`] finds it.
        for ids in self.ids.iter().rev() {
            if let Ids::Again(first, end) = ids {
                return first
                    .iter()
                    .find_map(|given| match given {
                        Given::Site(Some((_, _, site, _))) => Some(*site),
                        _ => None,
                    })
                    .unwrap_or(*end);
            }
        }
        self.module.tables.sites.len() as u32
    }

    /// Where a capture can be restored inside code that comes after this point and still
    /// holds an effect (`ahead`): push whether the program is on its way down to a site in
    /// that code, and give where the range of its sites is to be written once they have ids
    /// ([`Emit::rewinding_range`]). `None`, and nothing pushed, where no capture is restored
    /// there.
    fn rewinding(&mut self, ahead: bool) -> Option<usize> {
        let target = self.target?;
        if !ahead || !self.rewindable() {
            return None;
        }
        self.ops([I::LocalGet(target), I::I32Const(0), I::I32Sub]);
        let at = self.code.len();
        self.ops([I::I32Const(0), I::I32LtU]);
        Some(at - 2)
    }

    /// The range of sites a [`Emit::rewinding`] test is for, `[lo, hi)`: the test is true
    /// where the target is one of them. Where none of them is a site a capture is taken at,
    /// it is never true.
    fn rewinding_range(&mut self, at: usize, lo: u32, hi: u32) {
        let capturable = (lo..hi).any(|site| {
            matches!(self.module.live.get(site as usize), Some(Some(_)))
                || self.module.forms.contains_key(&site)
                || self.module.frames.contains_key(&site)
        });
        let len = if capturable { hi - lo } else { 0 };
        self.code[at] = I::I32Const(lo as i32);
        self.code[at + 2] = I::I32Const(len as i32);
    }

    /// On the way down: the next value the capture holds, as a handle on the stack.
    fn restored(&mut self) {
        self.rt("rt_restore_next");
        self.test();
    }

    /// The handle on the wasm stack may be 0, a refusal: return 0 if it is, else leave it.
    fn test(&mut self) {
        self.ops([I::LocalTee(TESTED), I::I32Eqz, I::If(BlockType::Empty)]);
        self.fail();
        self.ops([I::End, I::LocalGet(TESTED)]);
    }

    /// The address of the text and its length.
    fn text(&mut self, text: &str) {
        let address = self.program.constant(text.as_bytes());
        self.ops([I::I32Const(address as i32), I::I32Const(text.len() as i32)]);
    }

    fn string(&mut self, text: &str) {
        self.text(text);
        self.rt("rt_str");
    }

    /// The address of place `depth` of the stack of handles.
    fn place(&mut self, depth: u32) {
        self.uses(depth + 1);
        self.op(I::LocalGet(STACK));
        if depth > 0 {
            self.ops([I::I32Const((depth * 4) as i32), I::I32Add]);
        }
    }

    /// Store the handle in `local` at place `depth`, and leave the place's address and 1: the
    /// survivors of a scope.
    fn survivor(&mut self, local: u32, depth: u32) {
        self.uses(depth + 1);
        self.ops([I::LocalGet(STACK), I::LocalGet(local), store(depth * 4)]);
        self.place(depth);
        self.op(I::I32Const(1));
    }

    fn leave_scope(&mut self) {
        self.rt("rt_scope_leave");
        self.op(I::Drop);
    }

    fn leave_scope_with_nothing(&mut self) {
        self.ops([I::I32Const(0), I::I32Const(0)]);
        self.leave_scope();
    }

    /// Evaluate each of `items` into the places from `depth` on.
    fn places_of<'e>(&mut self, items: impl IntoIterator<Item = &'e GExpr>, depth: u32) {
        for (k, item) in items.into_iter().enumerate() {
            let at = depth + k as u32;
            self.uses(at + 1);
            self.op(I::LocalGet(STACK));
            self.expr(item, at);
            self.op(store(at * 4));
        }
    }

    /// Test truthiness of the live handle on top of the stack: `1` for any handle other than
    /// `NIL` (1) or `FALSE` (3), `0` otherwise.
    fn emit_truthy(&mut self) {
        self.ops([I::I32Const(-3), I::I32And, I::I32Const(1), I::I32Ne]);
    }

    /// Test falsiness of the live handle on top of the stack: `1` for `NIL` (1) or `FALSE` (3),
    /// `0` otherwise.
    fn emit_falsy(&mut self) {
        self.ops([I::I32Const(-3), I::I32And, I::I32Const(1), I::I32Eq]);
    }

    /// Emit a branch condition (`i32` 0 or 1) for `cond`, avoiding materializing boolean handles
    /// for fixed-handle tests like `not`, `nil?`, `some?`, `boolean`, and comparisons with
    /// `nil`/`true`/`false`.
    fn emit_branch_cond(&mut self, cond: &GExpr, depth: u32) {
        if let GExpr::Call { op, args } = cond {
            match (op, args.as_slice()) {
                (PureExprOp::Not, [inner]) => {
                    self.expr(inner, depth);
                    self.emit_falsy();
                    return;
                }
                (PureExprOp::Boolean, [inner]) => {
                    self.expr(inner, depth);
                    self.emit_truthy();
                    return;
                }
                (PureExprOp::NilPred, [inner]) => {
                    self.expr(inner, depth);
                    self.ops([I::I32Const(NIL), I::I32Eq]);
                    return;
                }
                (PureExprOp::Some, [inner]) => {
                    self.expr(inner, depth);
                    self.ops([I::I32Const(NIL), I::I32Ne]);
                    return;
                }
                (PureExprOp::Eq | PureExprOp::Ne, [a, b]) => {
                    if let Some((other, target_handle)) = fixed_handle_lit(b)
                        .map(|h| (a, h))
                        .or_else(|| fixed_handle_lit(a).map(|h| (b, h)))
                    {
                        self.expr(other, depth);
                        let cmp = if *op == PureExprOp::Eq {
                            I::I32Eq
                        } else {
                            I::I32Ne
                        };
                        self.ops([I::I32Const(target_handle), cmp]);
                        return;
                    }
                }
                _ => {}
            }
        }
        self.expr(cond, depth);
        self.emit_truthy();
    }

    /// Emit a pure operator call, inlining fixed-handle ops, specializing literal-key `get` to
    /// `rt_get_key`, and omitting refusal tests for infallible operators.
    fn emit_call(&mut self, op: PureExprOp, args: &[GExpr], depth: u32) {
        match (op, args) {
            (PureExprOp::Not, [inner]) => {
                self.expr(inner, depth);
                self.emit_truthy();
                self.ops([I::I32Const(TRUE), I::I32Add]);
                return;
            }
            (PureExprOp::Boolean, [inner]) => {
                self.expr(inner, depth);
                self.emit_falsy();
                self.ops([I::I32Const(TRUE), I::I32Add]);
                return;
            }
            (PureExprOp::NilPred, [inner]) => {
                self.expr(inner, depth);
                self.ops([I::I32Const(NIL), I::I32Ne, I::I32Const(TRUE), I::I32Add]);
                return;
            }
            (PureExprOp::Some, [inner]) => {
                self.expr(inner, depth);
                self.ops([I::I32Const(NIL), I::I32Eq, I::I32Const(TRUE), I::I32Add]);
                return;
            }
            (PureExprOp::BooleanPred, [inner]) => {
                self.expr(inner, depth);
                self.ops([
                    I::I32Const(-2),
                    I::I32And,
                    I::I32Const(TRUE),
                    I::I32Ne,
                    I::I32Const(TRUE),
                    I::I32Add,
                ]);
                return;
            }
            (PureExprOp::Eq | PureExprOp::Ne, [a, b]) => {
                if let Some((other, target_handle)) = fixed_handle_lit(b)
                    .map(|h| (a, h))
                    .or_else(|| fixed_handle_lit(a).map(|h| (b, h)))
                {
                    self.expr(other, depth);
                    let cmp = if op == PureExprOp::Eq {
                        I::I32Ne
                    } else {
                        I::I32Eq
                    };
                    self.ops([
                        I::I32Const(target_handle),
                        cmp,
                        I::I32Const(TRUE),
                        I::I32Add,
                    ]);
                    return;
                }
            }
            (PureExprOp::Get, [target, key]) => {
                if let Some(name) = static_string_key(key) {
                    self.get_key(name, target, depth);
                    return;
                }
            }
            (PureExprOp::Get, [target, key, default]) => {
                if let Some(name) = static_string_key(key) {
                    let (target_local, default_local) = (self.local(), self.local());
                    self.expr(target, depth);
                    self.op(I::LocalSet(target_local));
                    // `get` evaluates its 3rd argument eagerly before looking up the key.
                    self.expr(default, depth);
                    self.op(I::LocalSet(default_local));
                    self.op(I::LocalGet(target_local));
                    self.text(name);
                    self.op(I::LocalGet(default_local));
                    self.rt("rt_get_key");
                    self.free(&[target_local, default_local]);
                    return;
                }
            }
            _ => {}
        }
        self.places_of(args, depth);
        self.place(depth);
        self.op(I::I32Const(args.len() as i32));
        self.rt(&format!("rt_op_{}", op.rt_op().function_name()));
        if !infallible_op(op, args.len()) {
            self.test();
        }
    }

    /// Emit code that leaves the value of `expr` on the wasm stack. `depth` is how many places
    /// of the stack of handles are in use around it.
    pub(crate) fn expr(&mut self, expr: &GExpr, depth: u32) {
        match expr {
            GExpr::Lit { value } => self.literal(value),
            GExpr::Kw { name } => self.string(name),
            GExpr::Big { digits } => {
                self.text(digits);
                self.rt("rt_big");
                self.test();
            }
            GExpr::Ref { path } => {
                let mut parts = path.split('.');
                let first = parts.next().unwrap_or("");
                if let Some(&cached) = self.cached_roots.get(first) {
                    self.op(I::LocalGet(cached));
                } else {
                    self.op(I::LocalGet(INPUT));
                    self.text(first);
                    self.op(I::I32Const(NIL));
                    self.rt("rt_field");
                }
                for name in parts {
                    self.text(name);
                    self.op(I::I32Const(NIL));
                    self.rt("rt_field");
                }
            }
            GExpr::Local { name } => {
                match self.bound.iter().rev().find(|(bound, _)| bound == name) {
                    Some((_, local)) => self.op(I::LocalGet(*local)),
                    None => self.op(I::I32Const(NIL)),
                }
            }
            GExpr::Vector { items } => {
                self.places_of(items, depth);
                self.place(depth);
                self.op(I::I32Const(items.len() as i32));
                self.rt("rt_vector");
            }
            GExpr::Set { items } => {
                self.places_of(items, depth);
                self.place(depth);
                self.op(I::I32Const(items.len() as i32));
                self.rt("rt_set");
            }
            GExpr::Entries { entries } => {
                self.places_of(entries.iter().flat_map(|(k, v)| [k, v]), depth);
                self.place(depth);
                self.op(I::I32Const(entries.len() as i32));
                self.rt("rt_map");
            }
            GExpr::Call { op, args } => self.emit_call(*op, args, depth),
            GExpr::Fail { place, args } => self.fail_at(expr, place, args, depth),
            GExpr::Coll {
                op,
                params,
                body,
                collection,
                init,
            } => self.coll(op, params, body, collection, init.as_deref(), depth),
            GExpr::Let { bindings, body } => {
                let in_scope = self.bound.len();
                let live = self.live.len();
                let mut locals = Vec::new();
                // On the way down to a site after a binding, the binding's value is the one
                // captured, and its expression is not evaluated.
                let mut rewound = Vec::new();
                for (k, binding) in bindings.iter().enumerate() {
                    let value = self.local();
                    let ahead =
                        body.has_effect() || bindings[k + 1..].iter().any(|b| b.value.has_effect());
                    let rewinding = self.rewinding(ahead);
                    if rewinding.is_some() {
                        self.op(I::If(BlockType::Result(I32)));
                        self.restored();
                        self.op(I::Else);
                    }
                    self.expr(&binding.value, depth);
                    if let Some(at) = rewinding {
                        self.op(I::End);
                        rewound.push((at, self.sites()));
                    }
                    self.op(I::LocalSet(value));
                    locals.push(value);
                    self.live.push((
                        Live::Let(pattern_name(&binding.pattern)),
                        Held::Local(value),
                    ));
                    self.bind(&binding.pattern, value, depth, &mut locals);
                }
                self.expr(body, depth);
                let hi = self.sites();
                for (at, lo) in rewound {
                    self.rewinding_range(at, lo, hi);
                }
                self.bound.truncate(in_scope);
                self.live.truncate(live);
                self.free(&locals);
            }
            GExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.emit_branch_cond(cond, depth);
                self.op(I::If(BlockType::Result(I32)));
                self.expr(then_branch, depth);
                self.op(I::Else);
                match else_branch {
                    Some(otherwise) => self.expr(otherwise, depth),
                    None => self.op(I::I32Const(NIL)),
                }
                self.op(I::End);
            }
            GExpr::Effect(call) => self.effect(call, false, depth),
            GExpr::Group {
                step,
                handler,
                body,
            } => self.group(expr, step.as_ref(), handler.as_ref(), body, depth),
            GExpr::Loop {
                bindings,
                body,
                track_path,
            } => self.iterate(bindings, body, *track_path, depth),
            GExpr::Recur { args } => self.recur(args, depth),
            GExpr::Each {
                item,
                index,
                collection,
                overlap,
                limit,
                body,
            } => self.each(
                item,
                index.as_deref(),
                collection,
                *overlap,
                *limit,
                body,
                depth,
            ),
            GExpr::Parallel { bodies } => self.parallel(bodies, depth),
            GExpr::Deadline { millis, body } => self.deadline(millis, body, depth),
        }
    }

    /// An effect call: the runtime begins it, this code calls the import unless the runtime
    /// says not to, and the runtime ends it.
    fn effect(&mut self, call: &EffectCall, synthetic: bool, depth: u32) {
        let Some((import, start, site, handed)) = self.site(call, synthetic) else {
            // Refused, and noted: emit something valid and go on to find more.
            self.op(I::I32Const(NIL));
            return;
        };
        if depth != 0 {
            self.module.held_at_suspension += 1;
        }
        let capture = self.live_at(site);
        let frame = self.frame_site(site);
        // The site a capture being restored, or a body's frame, was taken at: the program is
        // where it was, with what it held, and runs on from here as any run does.
        if (capture && self.module.has_plug) || frame.is_some() {
            self.arrive(site);
        }
        let (input, options, status) = (self.local(), self.local(), self.local());
        self.expr(&call.input, depth);
        self.op(I::LocalSet(input));
        match &call.options {
            Some(options_expr) => self.expr(options_expr, depth),
            None => self.op(I::I32Const(0)),
        }
        self.op(I::LocalSet(options));
        let out = self.module.out as i32;
        self.op(I::I32Const(site as i32));
        self.path();
        self.ops([I::LocalGet(input), I::LocalGet(options)]);
        self.rt("rt_effect_begin");
        // 1: call the import. 2: the body is running ahead of its turn, and the call is
        // started instead. 0: neither.
        self.ops([
            I::LocalTee(status),
            I::I32Const(1),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        // The import writes where its answer's bytes are, and how many, at `out`.
        self.ops([I::I32Const(out), I::I64Const(0), store64()]);
        self.op(I::I32Const(site as i32));
        self.path();
        self.rt("rt_effect_args_ptr");
        self.rt("rt_effect_args_len");
        self.rt("rt_effect_expiry");
        self.op(I::I32Const(out));
        if let Some(place) = handed {
            self.op(I::I32Const(place as i32));
        }
        self.ops([I::Call(import), I::LocalSet(status)]);
        self.ops([
            I::LocalGet(status),
            I::I32Const(out),
            load(0),
            I::I32Const(out),
            load(4),
        ]);
        self.rt("rt_effect_settle");
        if self.in_ahead_depth > 0 {
            self.ops([
                I::Else,
                I::LocalGet(status),
                I::I32Const(2),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            match start {
                Some(start) => {
                    self.op(I::I32Const(site as i32));
                    self.path();
                    self.rt("rt_effect_args_ptr");
                    self.rt("rt_effect_args_len");
                    self.rt("rt_effect_expiry");
                    if let Some(place) = handed {
                        self.op(I::I32Const(place as i32));
                    }
                    self.op(I::Call(start));
                    self.rt("rt_effect_started");
                }
                None => self.rt("rt_effect_deferred"),
            }
            self.op(I::End);
        }
        self.op(I::End);
        self.rt("rt_effect_end");
        if capture && self.module.has_plug {
            self.capture(site);
        }
        if let Some(base) = frame {
            self.keep_frame(site, base);
        }
        self.test();
        self.free(&[input, options, status]);
    }

    /// A deadline: the clock read once, as any effect is, and the body run with its expiry
    /// carried to every call inside.
    fn deadline(&mut self, millis: &GExpr, body: &GExpr, depth: u32) {
        let Some(clock) = self.module.clock() else {
            self.module.no_clock = true;
            self.op(I::I32Const(NIL));
            return;
        };
        let (now, length) = (self.local(), self.local());
        // Evaluate `millis` before reading the clock so a failing length expression does not
        // call and record the clock effect.
        self.expr(millis, depth);
        self.op(I::LocalSet(length));
        self.effect(
            &EffectCall {
                effect: clock,
                input: Box::new(GExpr::map([])),
                options: None,
                span: None,
            },
            true,
            depth,
        );
        self.ops([I::LocalSet(now), I::LocalGet(now), I::LocalGet(length)]);
        self.rt("rt_deadline_enter");
        self.ops([I::I32Eqz, I::If(BlockType::Empty)]);
        self.fail();
        self.op(I::End);
        // The deadline is left however the body ends.
        self.op(I::Block(BlockType::Result(I32)));
        self.catch();
        self.deadlines += 1;
        self.expr(body, depth);
        self.deadlines -= 1;
        self.end_catching();
        self.rt("rt_deadline_leave");
        self.ops([I::Br(1), I::End]);
        self.rt("rt_deadline_leave");
        self.fail();
        self.op(I::End);
        self.free(&[now, length]);
    }

    /// A loop (`track_path == false` for pure loops, `track_path == true` for effectful loop
    /// steps). Each binding's value is carried in a local under a handle of the loop's own;
    /// pass 0 evaluates initializers in order while subsequent passes bind from the `recur`
    /// values, so each pattern (including `:or` defaults) is emitted and evaluated once per pass.
    fn iterate(&mut self, bindings: &[GBinding], body: &GExpr, track_path: bool, depth: u32) {
        let in_scope = self.bound.len();
        let live = self.live.len();
        let mut locals = Vec::new();
        let carried: Vec<u32> = bindings.iter().map(|_| self.local()).collect();
        let first = self.local();
        let result = self.local();
        let counter = track_path.then(|| self.local());
        // The form's scope: it holds what is carried, and only the result leaves it.
        self.rt("rt_scope_enter");
        self.ops([I::I32Const(1), I::LocalSet(first)]);
        for value in &carried {
            self.ops([I::I32Const(NIL), I::LocalSet(*value)]);
        }
        if let Some(count) = counter {
            self.ops([I::I32Const(0), I::LocalSet(count)]);
            self.enter_path();
        }
        // The block gives the loop's value. Inside the wasm loop, a `recur` branches back
        // to its start.
        self.ops([I::Block(BlockType::Result(I32)), I::Loop(BlockType::Empty)]);
        // On the way down to a site inside the loop, the pass is the one the capture was
        // taken on.
        let effectful = body.has_effect() || bindings.iter().any(|b| b.value.has_effect());
        let lo = self.sites();
        let mut rewound = Vec::new();
        if let Some(count) = counter {
            if let Some(at) = self.rewinding(effectful) {
                self.op(I::If(BlockType::Empty));
                self.op(I::I32Const(self.path_depth as i32 - 1));
                self.rt("rt_restore_pass");
                self.ops([I::LocalSet(count), I::End]);
                rewound.push((at, lo));
            }
            self.set_path(count);
        }
        self.rt("rt_scope_enter");
        for (k, (binding, carried_local)) in bindings.iter().zip(&carried).enumerate() {
            let val = self.local();
            locals.push(val);
            // On the way down to a site after the binding, its value on this pass is the one
            // captured.
            let ahead = counter.is_some()
                && (body.has_effect() || bindings[k + 1..].iter().any(|b| b.value.has_effect()));
            let rewinding = self.rewinding(ahead);
            if rewinding.is_some() {
                self.op(I::If(BlockType::Result(I32)));
                self.restored();
                self.op(I::Else);
            }
            self.ops([I::LocalGet(first), I::If(BlockType::Result(I32))]);
            self.expr(&binding.value, depth);
            self.ops([I::Else, I::LocalGet(*carried_local), I::End]);
            if let Some(at) = rewinding {
                self.op(I::End);
                rewound.push((at, self.sites()));
            }
            self.op(I::LocalSet(val));
            self.live
                .push((Live::Loop(pattern_name(&binding.pattern)), Held::Local(val)));
            self.bind(&binding.pattern, val, depth, &mut locals);
        }
        self.ops([I::I32Const(0), I::LocalSet(first)]);
        self.iterating.push(Iterating {
            opened_at: self.nesting,
            carried: carried.clone(),
            counter,
        });
        self.expr(body, depth);
        self.iterating.pop();
        let hi = self.sites();
        for (at, lo) in rewound {
            self.rewinding_range(at, lo, hi);
        }
        self.bound.truncate(in_scope);
        self.live.truncate(live);
        // Reached by a tail that is not a `recur`: the value may be one that is carried, so
        // it is given a handle of its own before the scopes close.
        self.rt("rt_dup");
        self.op(I::LocalSet(result));
        self.survivor(result, depth);
        self.leave_scope();
        self.ops([
            I::LocalGet(result),
            I::Br(1),
            I::End,
            I::Unreachable,
            I::End,
        ]);
        self.op(I::LocalSet(result));
        if counter.is_some() {
            self.leave_path();
        }
        self.survivor(result, depth);
        self.leave_scope();
        self.op(I::LocalGet(result));
        locals.extend(carried);
        locals.push(first);
        locals.push(result);
        locals.extend(counter);
        self.free(&locals);
    }

    /// `recur`, in tail position of the innermost loop: the arguments are evaluated in
    /// the pass's scope and survive it, each takes the place of the value its binding
    /// carried, the path counter (if tracked) advances, and the loop starts again.
    fn recur(&mut self, args: &[GExpr], depth: u32) {
        let Some(looped) = self.iterating.last() else {
            // The parser refuses a `recur` outside a loop; the kernel can be built by hand.
            self.text("`recur` outside a loop");
            self.rt("rt_refuse");
            self.op(I::Drop);
            self.fail();
            self.op(I::I32Const(NIL));
            return;
        };
        let (opened_at, carried, counter) =
            (looped.opened_at, looped.carried.clone(), looped.counter);
        if args.len() != carried.len() {
            self.text(&format!(
                "`recur` expected {} argument(s), got {}",
                carried.len(),
                args.len()
            ));
            self.rt("rt_refuse");
            self.op(I::Drop);
            self.fail();
            self.op(I::I32Const(NIL));
            return;
        }
        let bump_counter = |emit: &mut Self| {
            if let Some(count) = counter {
                emit.ops([
                    I::LocalGet(count),
                    I::I32Const(1),
                    I::I32Add,
                    I::LocalSet(count),
                ]);
            }
        };
        let count = args.len();
        if count == 0 {
            self.leave_scope_with_nothing();
            bump_counter(self);
            self.op(I::Br(self.nesting - opened_at));
            return;
        }
        if count == 1 {
            let next = self.local();
            self.expr(&args[0], depth);
            self.op(I::LocalSet(next));
            self.ops([I::LocalGet(carried[0]), I::LocalGet(next)]);
            self.rt("rt_scope_leave_replace");
            self.op(I::LocalSet(carried[0]));
            bump_counter(self);
            self.op(I::Br(self.nesting - opened_at));
            self.free(&[next]);
            return;
        }
        self.places_of(args, depth);
        let next: Vec<u32> = (0..count).map(|_| self.local()).collect();
        for (k, local) in next.iter().enumerate() {
            let at = (depth + k as u32) * 4;
            self.ops([I::LocalGet(STACK), I::LocalGet(STACK), load(at)]);
            self.rt("rt_dup");
            self.ops([I::LocalTee(*local), store(at)]);
        }
        self.place(depth);
        self.op(I::I32Const(count as i32));
        self.leave_scope();
        for (old, new) in carried.iter().zip(&next) {
            self.op(I::LocalGet(*old));
            self.rt("rt_release");
            self.ops([I::LocalGet(*new), I::LocalSet(*old)]);
        }
        bump_counter(self);
        self.op(I::Br(self.nesting - opened_at));
        self.free(&next);
    }

    /// A body that may suspend without stopping its siblings: its value in `value`, or `nil`
    /// there and 1 in `waiting` when it suspended. When `defer_error` is true (a `future`
    /// branch), a catchable failure is captured as an `RValue::DeferredError` in `value`
    /// instead of failing the form immediately; suspensions and aborts still propagate.
    /// `scopes` holds how many handle scopes were open when the form began.
    ///
    /// With `resume`, the body keeps where it suspends, for the form's capture, and a capture
    /// restored to the form gives the value of a body that ended, or where one waits to go
    /// down to.
    #[allow(clippy::too_many_arguments)]
    fn overlapping(
        &mut self,
        body: &GExpr,
        value: u32,
        waiting: u32,
        scopes: u32,
        defer_error: bool,
        resume: bool,
        depth: u32,
    ) {
        let outer = (self.target, self.frame);
        let target = resume.then(|| self.local());
        if let Some(target) = target {
            self.path();
            self.rt("rt_body_resume");
            self.ops([
                I::LocalTee(target),
                I::I32Const(-3),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            self.path();
            self.rt("rt_body_value");
            self.test();
            self.ops([I::LocalSet(value), I::Else]);
            self.target = Some(target);
            self.frame = Some(self.frame_base());
        }
        self.op(I::Block(BlockType::Empty));
        self.catch();
        self.expr(body, depth);
        self.end_catching();
        self.ops([I::LocalSet(value), I::Br(1), I::End]);
        // The body did not finish.
        self.op(I::LocalGet(scopes));
        self.rt("rt_scope_unwind");
        self.rt("rt_suspension_hold");
        self.ops([I::I32Eqz, I::If(BlockType::Empty)]);
        if defer_error {
            self.rt("rt_defer_error");
            self.ops([I::LocalTee(value), I::I32Eqz, I::If(BlockType::Empty)]);
            self.fail();
            self.ops([I::End, I::Br(1), I::End]);
        } else {
            self.fail();
            self.op(I::End);
        }
        if resume {
            self.path();
            self.rt("rt_body_waits");
        }
        self.ops([
            I::I32Const(1),
            I::LocalSet(waiting),
            I::I32Const(NIL),
            I::LocalSet(value),
            I::End,
        ]);
        if let Some(target) = target {
            self.op(I::End);
            (self.target, self.frame) = outer;
            self.free(&[target]);
        }
    }

    /// A body run ahead of its turn, in a wave: as far as the first effect whose outcome is
    /// not known, which is started there. Its value is not kept. `scopes` holds how many
    /// handle scopes the wave has open.
    fn ahead_body(&mut self, body: &GExpr, scopes: u32, depth: u32) {
        self.op(I::Block(BlockType::Empty));
        self.catch();
        self.expr(body, depth);
        self.end_catching();
        self.ops([I::Drop, I::Br(1), I::End]);
        self.op(I::LocalGet(scopes));
        self.rt("rt_scope_unwind");
        self.rt("rt_ahead_stopped");
        self.op(I::End);
    }

    /// A body of a parallel form that no other is around, beginning here.
    fn frame_base(&self) -> FrameBase {
        FrameBase {
            uncapturable: self.uncapturable,
            in_ahead_depth: self.in_ahead_depth,
            live: self.live.len(),
            path_depth: self.path_depth,
        }
    }

    /// [`Emit::ahead_body`], for a body that keeps where it stops: it goes down to where it
    /// stopped in the wave before, or where a capture restored holds it waiting, and is
    /// passed over where it ended.
    fn resumable_ahead_body(&mut self, body: &GExpr, scopes: u32, depth: u32) {
        let base = self.frame_base();
        let target = self.local();
        self.path();
        self.rt("rt_frame_resume");
        self.ops([
            I::LocalTee(target),
            I::I32Const(-2),
            I::I32Ne,
            I::If(BlockType::Empty),
        ]);
        let (outer_target, outer_frame) = (self.target, self.frame);
        self.target = Some(target);
        self.frame = Some(base);
        self.op(I::Block(BlockType::Empty));
        self.catch();
        self.expr(body, depth);
        self.end_catching();
        self.op(I::Drop);
        self.path();
        self.rt("rt_frame_done");
        self.ops([I::Br(1), I::End]);
        self.op(I::LocalGet(scopes));
        self.rt("rt_scope_unwind");
        self.rt("rt_ahead_stopped");
        self.op(I::End);
        self.target = outer_target;
        self.frame = outer_frame;
        self.op(I::End);
        self.free(&[target]);
    }

    /// The waves of a parallel form, ahead of its ordered run: `bodies` emits every body
    /// with [`Emit::ahead_body`], given the local that holds the wave's scope depth. Each wave
    /// starts the calls the bodies reach, then waits for them and takes their answers; the
    /// waves end when one starts nothing.
    ///
    /// The ordered run that follows emits the same bodies again, with the same sites and
    /// groups: it is emitted in `ordered`, which is given the ids the waves' bodies were.
    fn waves(
        &mut self,
        needs_waves: bool,
        bodies: impl FnOnce(&mut Self, u32),
        ordered: impl FnOnce(&mut Self),
    ) {
        if !needs_waves {
            ordered(self);
            return;
        }
        self.ids.push(Ids::Noting(Vec::new()));
        self.in_ahead_depth += 1;
        self.waves_ahead(bodies);
        self.in_ahead_depth -= 1;
        let Some(Ids::Noting(noted)) = self.ids.pop() else {
            unreachable!("the ids noted are the last pushed");
        };
        let end = self.sites();
        self.ids.push(Ids::Again(noted.into(), end));
        ordered(self);
        self.ids.pop();
    }

    fn waves_ahead(&mut self, bodies: impl FnOnce(&mut Self, u32)) {
        let (wait, take) = self.module.waits(self.program);
        let [outside, scopes, started, ticket, probing] = std::array::from_fn(|_| self.local());
        let out = self.module.out as i32;
        self.rt("rt_scope_depth");
        self.ops([I::LocalSet(outside), I::I32Const(1), I::LocalSet(probing)]);
        // `br 1` ends the waves and `br 0` begins the next pass (probe -> start -> wait -> probe).
        self.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
        self.rt("rt_scope_enter");
        self.rt("rt_scope_depth");
        self.op(I::LocalSet(scopes));
        self.op(I::LocalGet(probing));
        self.rt("rt_ahead_begin");
        bodies(self, scopes);
        self.rt("rt_ahead_end");
        self.op(I::LocalSet(started));
        // What the wave computed is not kept: the ordered run computes it again.
        self.op(I::LocalGet(outside));
        self.rt("rt_scope_unwind");
        self.ops([I::LocalGet(started), I::I32Eqz, I::BrIf(1)]);
        // Probe pass found pending calls with no aborts: switch to start pass and run again.
        self.ops([
            I::LocalGet(probing),
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::LocalSet(probing),
            I::Br(1),
            I::End,
        ]);
        self.rt("rt_tickets_ptr");
        self.ops([I::LocalGet(started), I::Call(wait)]);
        self.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
        self.rt("rt_ticket_next");
        self.ops([
            I::LocalTee(ticket),
            I::I32Const(0),
            I::I32LtS,
            I::BrIf(1),
            I::I32Const(out),
            I::I64Const(0),
            store64(),
            I::LocalGet(ticket),
            I::LocalGet(ticket),
            I::I32Const(out),
            I::Call(take),
            I::I32Const(out),
            load(0),
            I::I32Const(out),
            load(4),
        ]);
        self.rt("rt_ticket_settle");
        self.ops([
            I::Br(0),
            I::End,
            I::End,
            I::I32Const(1),
            I::LocalSet(probing),
            I::Br(0),
            I::End,
            I::End,
        ]);
        self.free(&[outside, scopes, started, ticket, probing]);
    }

    /// After the bodies of a parallel form: when any is waiting, the program suspends, and
    /// where the form is a target, what is live around it and its bodies are taken.
    fn suspend_if(&mut self, waiting: u32, form: Option<&FormTarget>, results: Results) {
        self.ops([I::LocalGet(waiting), I::If(BlockType::Empty)]);
        self.rt("rt_suspension_release");
        if let Some(form) = form {
            self.capture_form(form, results);
        }
        self.fail();
        self.op(I::End);
    }

    /// Bodies that may overlap, run in order. Each is an entry in the path.
    fn parallel(&mut self, bodies: &[runtara_lisp_forms::ParallelBody], depth: u32) {
        if depth != 0 {
            self.module.held_at_suspension += 1;
        }
        // A parallel form that no other is around: its bodies keep where they stop.
        let resumable = self.uncapturable == 0 && self.in_ahead_depth == 0;
        if resumable {
            self.rt("rt_frames_clear");
        }
        let form = self.form_target(bodies.iter().any(|b| b.body.has_effect()));
        self.uncapturable += 1;
        self.parallel_bodies(bodies, depth, form.as_ref(), resumable);
        self.uncapturable -= 1;
    }

    fn parallel_bodies(
        &mut self,
        bodies: &[runtara_lisp_forms::ParallelBody],
        depth: u32,
        form: Option<&FormTarget>,
        resumable: bool,
    ) {
        let [waiting, scopes, entry, result] = std::array::from_fn(|_| self.local());
        let values: Vec<u32> = bodies.iter().map(|_| self.local()).collect();
        self.ops([I::I32Const(0), I::LocalSet(waiting)]);
        self.rt("rt_scope_enter");
        self.rt("rt_scope_depth");
        self.op(I::LocalSet(scopes));
        self.enter_parallel_path();
        let needs_waves = self.module.ahead
            && bodies
                .iter()
                .any(|b| self.module.has_startable_effect(&b.body));
        self.waves(
            needs_waves,
            |emit, wave| {
                for (k, b) in bodies.iter().enumerate() {
                    emit.ops([I::I32Const(k as i32), I::LocalSet(entry)]);
                    emit.set_path(entry);
                    match resumable {
                        true => emit.resumable_ahead_body(&b.body, wave, depth),
                        false => emit.ahead_body(&b.body, wave, depth),
                    }
                }
            },
            |emit| {
                for (k, b) in bodies.iter().enumerate() {
                    emit.ops([I::I32Const(k as i32), I::LocalSet(entry)]);
                    emit.set_path(entry);
                    let defer = b.defer_error;
                    emit.overlapping(&b.body, values[k], waiting, scopes, defer, resumable, depth);
                }
            },
        );
        self.leave_path();
        self.suspend_if(waiting, form, Results::Locals(&values));
        // The map of each body's value under its name.
        for (k, b) in bodies.iter().enumerate() {
            let at = depth + 2 * k as u32;
            self.uses(at + 2);
            self.op(I::LocalGet(STACK));
            self.string(&b.name);
            self.op(store(at * 4));
            self.ops([
                I::LocalGet(STACK),
                I::LocalGet(values[k]),
                store((at + 1) * 4),
            ]);
        }
        self.place(depth);
        self.op(I::I32Const(bodies.len() as i32));
        self.rt("rt_map");
        self.op(I::LocalSet(result));
        self.survivor(result, depth);
        self.leave_scope();
        self.op(I::LocalGet(result));
        self.free(&[waiting, scopes, entry, result]);
        self.free(&values);
    }

    /// One run of the body for each item, each in a scope of its own that only its value
    /// survives, and under its own entry in the path.
    ///
    /// With `overlap` the runs are parallel bodies. Where calls can be started, the items are
    /// taken `limit` at a time: each chunk's bodies run ahead to start their calls, then in
    /// order. A chunk with a body that suspended suspends the program before the next
    /// chunk is begun, so no more than `limit` bodies are ever under way.
    #[allow(clippy::too_many_arguments)]
    fn each(
        &mut self,
        item: &str,
        index: Option<&str>,
        collection: &GExpr,
        overlap: bool,
        limit: Option<u32>,
        body: &GExpr,
        depth: u32,
    ) {
        let [
            items,
            count,
            at,
            buffer,
            slot,
            element,
            position,
            value,
            waiting,
            scopes,
            result,
        ] = std::array::from_fn(|_| self.local());
        let [until, ahead_at] = std::array::from_fn(|_| self.local());
        self.rt("rt_scope_enter");
        // On the way down to a site in the body, the items and the results so far are the
        // ones captured, and the collection is not evaluated.
        let rewinding = self.rewinding(!overlap && body.has_effect());
        if rewinding.is_some() {
            self.op(I::If(BlockType::Result(I32)));
            self.restored();
            self.op(I::Else);
        }
        self.expr(collection, depth);
        self.rt("rt_seq_items");
        self.test();
        if rewinding.is_some() {
            self.op(I::End);
        }
        let lo = self.sites();
        self.op(I::LocalSet(items));
        // Bodies that overlap are a parallel form: after its collection, which runs again on
        // the way down.
        // Bodies that overlap where no parallel form is around: they keep where they stop.
        let resumable = overlap && self.uncapturable == 0 && self.in_ahead_depth == 0;
        if resumable {
            self.rt("rt_frames_clear");
        }
        let form = if overlap {
            self.form_target(body.has_effect())
        } else {
            None
        };
        self.op(I::LocalGet(items));
        self.rt("rt_len");
        self.op(I::LocalSet(count));
        self.ops([I::LocalGet(count), I::I32Const(4), I::I32Mul]);
        self.rt("rt_scope_alloc");
        self.ops([
            I::LocalSet(buffer),
            I::I32Const(0),
            I::LocalSet(at),
            I::I32Const(0),
            I::LocalSet(waiting),
        ]);
        let results = rewinding.and_then(|_| self.rewinding(true));
        if results.is_some() {
            self.op(I::If(BlockType::Empty));
            self.ops([I::LocalGet(buffer), I::LocalGet(count)]);
            self.rt("rt_restore_items");
            self.ops([
                I::LocalTee(at),
                I::I32Const(-1),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            self.fail();
            self.ops([I::End, I::End]);
        }
        self.enter_path();
        let in_scope = self.bound.len();
        let live = self.live.len();
        if overlap {
            self.uncapturable += 1;
        }
        self.live.push((Live::EachItems, Held::Local(items)));
        self.live
            .push((Live::EachResults, Held::Results { buffer, at }));
        if item != "_" {
            self.bound.push((item.to_string(), element));
        }
        let index = index.filter(|name| *name != "_");
        if let Some(index) = index {
            self.bound.push((index.to_string(), position));
        }
        // The item at the position in `from`, bound for the body.
        let bind = |emit: &mut Self, from: u32| {
            emit.ops([I::LocalGet(items), I::LocalGet(from)]);
            emit.rt("rt_item");
            emit.op(I::LocalSet(element));
            if index.is_some() {
                emit.ops([I::LocalGet(from), I::I64ExtendI32U]);
                emit.rt("rt_long");
                emit.op(I::LocalSet(position));
            }
        };
        // The items from `at` up to `until`, in order.
        let ordered = |emit: &mut Self| {
            emit.ops([
                I::Block(BlockType::Empty),
                I::Loop(BlockType::Empty),
                I::LocalGet(at),
                I::LocalGet(until),
                I::I32GeU,
                I::BrIf(1),
            ]);
            emit.set_path(at);
            emit.rt("rt_scope_enter");
            // A body that suspends is unwound to here: inside its own scope, which is then
            // left.
            emit.rt("rt_scope_depth");
            emit.op(I::LocalSet(scopes));
            bind(emit, at);
            if overlap {
                emit.overlapping(body, value, waiting, scopes, false, resumable, depth);
            } else {
                emit.expr(body, depth);
                emit.op(I::LocalSet(value));
            }
            emit.ops([
                I::LocalGet(buffer),
                I::LocalGet(at),
                I::I32Const(4),
                I::I32Mul,
                I::I32Add,
                I::LocalTee(slot),
                I::LocalGet(value),
                store(0),
                I::LocalGet(slot),
                I::I32Const(1),
            ]);
            emit.leave_scope();
            emit.ops([
                I::LocalGet(at),
                I::I32Const(1),
                I::I32Add,
                I::LocalSet(at),
                I::Br(0),
                I::End,
                I::End,
            ]);
        };
        let needs_waves = overlap && self.module.ahead && self.module.has_startable_effect(body);
        if overlap && (needs_waves || limit.is_some()) {
            // A chunk at a time: `br 1` when no item is left, `br 0` for the next chunk.
            self.ops([
                I::Block(BlockType::Empty),
                I::Loop(BlockType::Empty),
                I::LocalGet(at),
                I::LocalGet(count),
                I::I32GeU,
                I::BrIf(1),
                I::LocalGet(count),
                I::LocalSet(until),
            ]);
            if let Some(limit) = limit {
                self.ops([
                    I::LocalGet(at),
                    I::I32Const(limit.max(1) as i32),
                    I::I32Add,
                    I::LocalTee(slot),
                    I::LocalGet(count),
                    I::I32LtU,
                    I::If(BlockType::Empty),
                    I::LocalGet(slot),
                    I::LocalSet(until),
                    I::End,
                ]);
            }
            self.waves(
                needs_waves,
                |emit, wave| {
                    emit.ops([
                        I::LocalGet(at),
                        I::LocalSet(ahead_at),
                        I::Block(BlockType::Empty),
                        I::Loop(BlockType::Empty),
                        I::LocalGet(ahead_at),
                        I::LocalGet(until),
                        I::I32GeU,
                        I::BrIf(1),
                    ]);
                    emit.set_path(ahead_at);
                    bind(emit, ahead_at);
                    match resumable {
                        true => emit.resumable_ahead_body(body, wave, depth),
                        false => emit.ahead_body(body, wave, depth),
                    }
                    emit.ops([
                        I::LocalGet(ahead_at),
                        I::I32Const(1),
                        I::I32Add,
                        I::LocalSet(ahead_at),
                        I::Br(0),
                        I::End,
                        I::End,
                    ]);
                },
                ordered,
            );
            // A body that waits is still under way: with a limit on how many
            // overlap, the items after this chunk are not begun until none of
            // the chunk's bodies is waiting.
            if limit.is_some() {
                self.suspend_if(waiting, form.as_ref(), Results::Buffer { buffer, at });
            }
            self.ops([I::Br(0), I::End, I::End]);
        } else {
            self.ops([I::LocalGet(count), I::LocalSet(until)]);
            ordered(self);
        }
        let hi = self.sites();
        for at in rewinding.into_iter().chain(results) {
            self.rewinding_range(at, lo, hi);
        }
        self.bound.truncate(in_scope);
        self.live.truncate(live);
        if overlap {
            self.uncapturable -= 1;
        }
        self.leave_path();
        if overlap {
            self.suspend_if(waiting, form.as_ref(), Results::Buffer { buffer, at });
        }
        self.ops([I::LocalGet(buffer), I::LocalGet(count)]);
        self.rt("rt_vector");
        self.op(I::LocalSet(result));
        self.survivor(result, depth);
        self.leave_scope();
        self.op(I::LocalGet(result));
        self.free(&[
            items, count, at, buffer, slot, element, position, value, waiting, scopes, result,
            until, ahead_at,
        ]);
    }

    /// A group's body under its handler: the body's value, or the handler's when the body
    /// fails. With no handler, the body.
    fn handled(&mut self, body: &GExpr, handler: Option<&Handler>, depth: u32) {
        let Some(handler) = handler else {
            self.expr(body, depth);
            return;
        };
        let (scopes, caught) = (self.local(), self.local());
        self.rt("rt_scope_depth");
        self.op(I::LocalSet(scopes));
        self.op(I::Block(BlockType::Result(I32)));
        // On the way down to a site in the handler, the body is not run: the error it
        // caught is the one captured.
        let rewinding = self.rewinding(handler.body.has_effect());
        if rewinding.is_some() {
            self.op(I::If(BlockType::Empty));
            if handler.error != "_" {
                self.restored();
            } else {
                self.op(I::I32Const(NIL));
            }
            self.ops([I::LocalSet(caught), I::Else]);
        }
        self.catch();
        self.expr(body, depth);
        self.end_catching();
        // Out of the outer block with the body's value: past the test's `if` as well, where
        // there is one.
        let out = if rewinding.is_some() { 2 } else { 1 };
        self.ops([I::Br(out), I::End]);
        // A failure arrives here. Close the scopes it passed, and take the error; a
        // suspension is not one, and goes on.
        self.op(I::LocalGet(scopes));
        self.rt("rt_scope_unwind");
        self.rt("rt_catch");
        self.ops([I::LocalTee(caught), I::I32Eqz, I::If(BlockType::Empty)]);
        self.fail();
        self.op(I::End);
        if rewinding.is_some() {
            self.op(I::End);
        }
        let lo = self.sites();
        if handler.error != "_" {
            self.bound.push((handler.error.clone(), caught));
            self.live
                .push((Live::Handler(handler.error.clone()), Held::Local(caught)));
        }
        self.expr(&handler.body, depth);
        if let Some(at) = rewinding {
            let hi = self.sites();
            self.rewinding_range(at, lo, hi);
        }
        if handler.error != "_" {
            self.bound.pop();
            self.live.pop();
        }
        self.op(I::End);
        self.free(&[scopes, caught]);
    }

    /// A group. With a name and a plug, its outcome after its handler is told to the plug,
    /// which may have it already and skip the body and the handler.
    fn group(
        &mut self,
        node: &GExpr,
        step: Option<&Step>,
        handler: Option<&Handler>,
        body: &GExpr,
        depth: u32,
    ) {
        let liveness = self
            .liveness
            .get(&(node as *const GExpr))
            .copied()
            .unwrap_or_default();
        let id = step.map(|step| self.group_id(step, liveness));
        self.groups.extend(id);
        let Some(id) = id.filter(|_| self.module.has_plug) else {
            self.handled(body, handler, depth);
            if id.is_some() {
                self.groups.pop();
            }
            return;
        };
        let value = self.local();
        self.op(I::I32Const(id as i32));
        self.path();
        self.rt("rt_group_enter");
        self.op(I::If(BlockType::Result(I32)));
        self.rt("rt_group_skipped");
        self.test();
        self.op(I::Else);
        self.op(I::Block(BlockType::Result(I32)));
        self.catch();
        self.handled(body, handler, depth);
        self.end_catching();
        self.op(I::LocalSet(value));
        self.op(I::I32Const(id as i32));
        self.path();
        self.op(I::LocalGet(value));
        self.rt("rt_group_exit");
        self.ops([I::LocalGet(value), I::Br(1), I::End]);
        // The body failed and no handler gave a value: the error is the outcome, and goes
        // on unwinding.
        self.op(I::I32Const(id as i32));
        self.path();
        self.op(I::I32Const(0));
        self.rt("rt_group_exit");
        self.fail();
        self.ops([I::End, I::End]);
        self.groups.pop();
        self.free(&[value]);
    }

    /// A literal, as [`runtara_lisp_rt::value::decode_literal`] reads it.
    fn literal(&mut self, value: &Value) {
        match value {
            Value::Null => self.op(I::I32Const(NIL)),
            Value::Bool(true) => self.op(I::I32Const(TRUE)),
            Value::Bool(false) => self.op(I::I32Const(FALSE)),
            Value::String(text) => self.string(text),
            Value::Number(n) => match (n.as_i64(), n.as_u64()) {
                (Some(long), _) => {
                    self.op(I::I64Const(long));
                    self.rt("rt_long");
                }
                (None, Some(big)) => {
                    self.text(&big.to_string());
                    self.rt("rt_big");
                    self.test();
                }
                _ => {
                    self.op(I::F64Const(n.as_f64().unwrap_or(f64::NAN).into()));
                    self.rt("rt_double");
                }
            },
            Value::Array(_) | Value::Object(_) => {
                self.text(&value.to_string());
                self.rt("rt_json_literal");
                self.test();
            }
        }
    }

    /// `(:key target)`: fast-path keyword lookup with nil default.
    fn get_key(&mut self, key: &str, target: &GExpr, depth: u32) {
        self.expr(target, depth);
        self.text(key);
        self.op(I::I32Const(NIL));
        self.rt("rt_get_key");
    }

    /// Bind `pattern` to the value in the local `value`. Locals taken are added to `taken`,
    /// for the `let` to free when its body ends.
    fn bind(&mut self, pattern: &GPattern, value: u32, depth: u32, taken: &mut Vec<u32>) {
        match pattern {
            GPattern::Wildcard => {}
            GPattern::Ident { name } => self.bound.push((name.clone(), value)),
            GPattern::Keys {
                keys,
                defaults,
                as_name,
            } => {
                // Defaults see the scope before the pattern binds anything (matching `pure_ir.rs`).
                let mut bound_keys = Vec::with_capacity(keys.len());
                for key in keys {
                    let local = self.local();
                    taken.push(local);
                    self.op(I::LocalGet(value));
                    self.text(key);
                    match defaults.get(key) {
                        None => {
                            self.op(I::I32Const(NIL));
                            self.rt("rt_field");
                        }
                        Some(default) => {
                            // 0 for a key that is not there: only then is the default
                            // evaluated, in the scope before this pattern binds its keys.
                            self.op(I::I32Const(0));
                            self.rt("rt_field");
                            self.ops([
                                I::LocalTee(local),
                                I::I32Eqz,
                                I::If(BlockType::Result(I32)),
                            ]);
                            self.uncapturable += 1;
                            self.expr(default, depth);
                            self.uncapturable -= 1;
                            self.ops([I::Else, I::LocalGet(local), I::End]);
                        }
                    }
                    self.op(I::LocalSet(local));
                    bound_keys.push((key.clone(), local));
                }
                if let Some(name) = as_name {
                    self.bound.push((name.clone(), value));
                }
                self.bound.extend(bound_keys);
            }
            GPattern::Vector {
                items,
                rest,
                as_name,
            } => {
                self.op(I::LocalGet(value));
                self.rt("rt_positional");
                self.test();
                self.op(I::Drop);
                for (index, item) in items.iter().enumerate() {
                    if matches!(item, GPattern::Wildcard) {
                        continue;
                    }
                    let local = self.local();
                    taken.push(local);
                    self.ops([I::LocalGet(value), I::I32Const(index as i32)]);
                    self.rt("rt_item");
                    self.op(I::LocalSet(local));
                    self.bind(item, local, depth, taken);
                }
                if let Some(rest) = rest
                    && !matches!(**rest, GPattern::Wildcard)
                {
                    let local = self.local();
                    taken.push(local);
                    self.ops([I::LocalGet(value), I::I32Const(items.len() as i32)]);
                    self.rt("rt_tail");
                    self.op(I::LocalSet(local));
                    self.bind(rest, local, depth, taken);
                }
                if let Some(name) = as_name {
                    self.bound.push((name.clone(), value));
                }
            }
        }
    }

    /// A collection form: its function emitted in place, as a loop over the items.
    fn coll(
        &mut self,
        op: &CollOp,
        params: &[String],
        body: &GExpr,
        collection: &GExpr,
        init: Option<&GExpr>,
        depth: u32,
    ) {
        let param = |i: usize| params.get(i).map(String::as_str).unwrap_or("_");
        // What each form keeps for every item, in handles: its results are gathered in memory
        // from the allocator and made into the result once the loop ends.
        let gathered: u32 = match op {
            CollOp::Filter | CollOp::Mapv { .. } | CollOp::MapIndexed { .. } | CollOp::Mapcat => 1,
            CollOp::GroupBy | CollOp::SortBy => 2,
            CollOp::Some | CollOp::Every | CollOp::Reduce { .. } => 0,
        };
        let [items, count, index, item, result, buffer, kept, at] =
            std::array::from_fn(|_| self.local());
        let all = [items, count, index, item, result, buffer, kept, at];

        self.rt("rt_scope_enter");
        self.expr(collection, depth);
        self.rt("rt_seq_items");
        self.test();
        self.op(I::LocalSet(items));
        self.op(I::LocalGet(items));
        self.rt("rt_len");
        self.op(I::LocalSet(count));
        self.ops([I::I32Const(0), I::LocalSet(index)]);
        if gathered > 0 {
            self.ops([
                I::LocalGet(count),
                I::I32Const((gathered * 4) as i32),
                I::I32Mul,
            ]);
            // The form's scope owns the memory: it goes when the scope does, however it ends.
            self.rt("rt_scope_alloc");
            self.ops([I::LocalSet(buffer), I::I32Const(0), I::LocalSet(kept)]);
        }
        match op {
            CollOp::Some => self.ops([I::I32Const(NIL), I::LocalSet(result)]),
            CollOp::Every => self.ops([I::I32Const(TRUE), I::LocalSet(result)]),
            CollOp::Reduce { empty_identity } => {
                // The value carried is `result`, a handle of the loop's own.
                match init {
                    Some(init) => {
                        self.expr(init, depth);
                        self.op(I::LocalSet(result));
                    }
                    None => {
                        self.ops([I::LocalGet(count), I::I32Eqz, I::If(BlockType::Empty)]);
                        match empty_identity {
                            Some(identity) => {
                                self.literal(identity);
                                self.op(I::LocalSet(result));
                            }
                            None => {
                                self.text(
                                    "`reduce`: an empty collection with no initial value and \
                                     a function that has no identity",
                                );
                                self.rt("rt_refuse");
                                self.op(I::Drop);
                                self.fail();
                            }
                        }
                        self.ops([I::Else, I::LocalGet(items), I::I32Const(0)]);
                        self.rt("rt_item");
                        self.ops([
                            I::LocalSet(result),
                            I::I32Const(1),
                            I::LocalSet(index),
                            I::End,
                        ]);
                    }
                }
                self.op(I::LocalGet(result));
                self.rt("rt_dup");
                self.op(I::LocalSet(result));
            }
            _ => {}
        }

        // The loop. Inside it, `br 1` ends it and `br 0` goes on to the next item.
        self.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(index),
            I::LocalGet(count),
            I::I32GeU,
            I::BrIf(1),
        ]);
        self.rt("rt_scope_enter");
        self.ops([I::LocalGet(items), I::LocalGet(index)]);
        self.rt("rt_item");
        self.op(I::LocalSet(item));

        let in_scope = self.bound.len();
        let bind = |emit: &mut Self, name: &str, local: u32| {
            if name != "_" {
                emit.bound.push((name.to_string(), local));
            }
        };
        let position = match op {
            CollOp::MapIndexed { .. } => {
                let position = self.local();
                self.ops([I::LocalGet(index), I::I64ExtendI32U]);
                self.rt("rt_long");
                self.op(I::LocalSet(position));
                bind(self, param(0), position);
                bind(self, param(1), item);
                Some(position)
            }
            CollOp::Reduce { .. } => {
                bind(self, param(0), result);
                bind(self, param(1), item);
                None
            }
            _ => {
                bind(self, param(0), item);
                None
            }
        };
        self.expr(body, depth);
        self.bound.truncate(in_scope);
        if let Some(position) = position {
            self.free(&[position]);
        }

        // The body's value is on the wasm stack.
        let slot = |emit: &mut Self, counter: u32, width: u32| {
            emit.ops([
                I::LocalGet(buffer),
                I::LocalGet(counter),
                I::I32Const((width * 4) as i32),
                I::I32Mul,
                I::I32Add,
                I::LocalSet(at),
            ]);
        };
        match op {
            CollOp::Mapv { .. } | CollOp::MapIndexed { .. } | CollOp::Mapcat => {
                let value = self.local();
                self.op(I::LocalSet(value));
                slot(self, index, 1);
                self.ops([I::LocalGet(at), I::LocalGet(value), store(0)]);
                self.ops([I::LocalGet(at), I::I32Const(1)]);
                self.leave_scope();
                self.free(&[value]);
            }
            CollOp::GroupBy | CollOp::SortBy => {
                let value = self.local();
                self.op(I::LocalSet(value));
                slot(self, index, 2);
                self.ops([I::LocalGet(at), I::LocalGet(value), store(0)]);
                self.ops([I::LocalGet(at), I::LocalGet(item), store(4)]);
                self.ops([I::LocalGet(at), I::I32Const(2)]);
                self.leave_scope();
                self.free(&[value]);
            }
            CollOp::Filter => {
                self.emit_truthy();
                self.op(I::If(BlockType::Empty));
                slot(self, kept, 1);
                self.ops([I::LocalGet(at), I::LocalGet(item), store(0)]);
                self.ops([I::LocalGet(at), I::I32Const(1)]);
                self.leave_scope();
                self.ops([
                    I::LocalGet(kept),
                    I::I32Const(1),
                    I::I32Add,
                    I::LocalSet(kept),
                ]);
                self.op(I::Else);
                self.leave_scope_with_nothing();
                self.op(I::End);
            }
            CollOp::Some => {
                let value = self.local();
                self.op(I::LocalTee(value));
                self.emit_truthy();
                self.op(I::If(BlockType::Empty));
                self.survivor(value, depth);
                self.leave_scope();
                self.ops([I::LocalGet(value), I::LocalSet(result), I::Br(2), I::End]);
                self.leave_scope_with_nothing();
                self.free(&[value]);
            }
            CollOp::Every => {
                self.emit_falsy();
                self.op(I::If(BlockType::Empty));
                self.leave_scope_with_nothing();
                self.ops([I::I32Const(FALSE), I::LocalSet(result), I::Br(2), I::End]);
                self.leave_scope_with_nothing();
            }
            CollOp::Reduce { .. } => {
                // The new value under a handle of the loop's own, whatever else holds it; the
                // handle it replaces is released.
                let value = self.local();
                self.op(I::LocalSet(value));
                self.ops([I::LocalGet(result), I::LocalGet(value)]);
                self.rt("rt_scope_leave_replace");
                self.op(I::LocalSet(result));
                self.free(&[value]);
            }
        }
        self.ops([
            I::LocalGet(index),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(index),
            I::Br(0),
            I::End,
            I::End,
        ]);

        // The result of what was gathered.
        let finish = match op {
            CollOp::Mapv { .. } | CollOp::MapIndexed { .. } => Some(("rt_vector", count)),
            CollOp::Filter => Some(("rt_vector", kept)),
            CollOp::Mapcat => Some(("rt_concat_items", count)),
            CollOp::GroupBy => Some(("rt_group", count)),
            CollOp::SortBy => Some(("rt_sort_by", count)),
            CollOp::Some | CollOp::Every | CollOp::Reduce { .. } => None,
        };
        if let Some((export, length)) = finish {
            self.ops([I::LocalGet(buffer), I::LocalGet(length)]);
            self.rt(export);
            self.op(I::LocalSet(result));
            self.op(I::LocalGet(result));
            self.test();
            self.op(I::Drop);
        }
        self.survivor(result, depth);
        self.leave_scope();
        self.op(I::LocalGet(result));
        self.free(&all);
    }
}

fn fixed_handle_lit(expr: &GExpr) -> Option<i32> {
    match expr {
        GExpr::Lit { value: Value::Null } => Some(NIL),
        GExpr::Lit {
            value: Value::Bool(true),
        } => Some(TRUE),
        GExpr::Lit {
            value: Value::Bool(false),
        } => Some(FALSE),
        _ => None,
    }
}

fn static_string_key(expr: &GExpr) -> Option<&str> {
    match expr {
        GExpr::Kw { name } => Some(name.as_str()),
        GExpr::Lit {
            value: Value::String(name),
        } => Some(name.as_str()),
        _ => None,
    }
}

/// Whether calling `op` with `argc` live handles can never return an `OpError`.
fn infallible_op(op: PureExprOp, argc: usize) -> bool {
    match op {
        PureExprOp::Not | PureExprOp::Eq | PureExprOp::Ne | PureExprOp::PrStr => true,
        PureExprOp::Some
        | PureExprOp::NilPred
        | PureExprOp::Boolean
        | PureExprOp::StringPred
        | PureExprOp::NumberPred
        | PureExprOp::BooleanPred
        | PureExprOp::MapPred
        | PureExprOp::VectorPred
        | PureExprOp::SetPred
        | PureExprOp::CollPred
        | PureExprOp::IntegerPred
        | PureExprOp::IntPred
        | PureExprOp::DoublePred
        | PureExprOp::Flatten => argc >= 1,
        _ => false,
    }
}

fn count_ref_roots<'a>(expr: &'a GExpr, in_loop: bool, counts: &mut BTreeMap<&'a str, usize>) {
    match expr {
        GExpr::Lit { .. } | GExpr::Kw { .. } | GExpr::Big { .. } | GExpr::Local { .. } => {}
        GExpr::Ref { path } => {
            let root = path.split('.').next().unwrap_or(path);
            *counts.entry(root).or_default() += if in_loop { 2 } else { 1 };
        }
        GExpr::Vector { items } | GExpr::Set { items } | GExpr::Recur { args: items } => {
            for item in items {
                count_ref_roots(item, in_loop, counts);
            }
        }
        GExpr::Entries { entries } => {
            for (k, v) in entries {
                count_ref_roots(k, in_loop, counts);
                count_ref_roots(v, in_loop, counts);
            }
        }
        GExpr::Call { args, .. } | GExpr::Fail { args, .. } => {
            for arg in args {
                count_ref_roots(arg, in_loop, counts);
            }
        }
        GExpr::Coll {
            body,
            collection,
            init,
            ..
        } => {
            count_ref_roots(collection, in_loop, counts);
            if let Some(init) = init {
                count_ref_roots(init, in_loop, counts);
            }
            count_ref_roots(body, true, counts);
        }
        GExpr::Let { bindings, body } => {
            for binding in bindings {
                count_ref_roots(&binding.value, in_loop, counts);
                count_pattern_ref_roots(&binding.pattern, in_loop, counts);
            }
            count_ref_roots(body, in_loop, counts);
        }
        GExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            count_ref_roots(cond, in_loop, counts);
            count_ref_roots(then_branch, in_loop, counts);
            if let Some(else_branch) = else_branch {
                count_ref_roots(else_branch, in_loop, counts);
            }
        }
        GExpr::Effect(call) => {
            count_ref_roots(&call.input, in_loop, counts);
            if let Some(options) = &call.options {
                count_ref_roots(options, in_loop, counts);
            }
        }
        GExpr::Group { handler, body, .. } => {
            count_ref_roots(body, in_loop, counts);
            if let Some(handler) = handler {
                count_ref_roots(&handler.body, in_loop, counts);
            }
        }
        GExpr::Loop { bindings, body, .. } => {
            for binding in bindings {
                count_ref_roots(&binding.value, in_loop, counts);
                count_pattern_ref_roots(&binding.pattern, in_loop, counts);
            }
            count_ref_roots(body, true, counts);
        }
        GExpr::Each {
            collection, body, ..
        } => {
            count_ref_roots(collection, in_loop, counts);
            count_ref_roots(body, true, counts);
        }
        GExpr::Parallel { bodies } => {
            for b in bodies {
                count_ref_roots(&b.body, in_loop, counts);
            }
        }
        GExpr::Deadline { millis, body } => {
            count_ref_roots(millis, in_loop, counts);
            count_ref_roots(body, in_loop, counts);
        }
    }
}

fn count_pattern_ref_roots<'a>(
    pattern: &'a GPattern,
    in_loop: bool,
    counts: &mut BTreeMap<&'a str, usize>,
) {
    match pattern {
        GPattern::Wildcard | GPattern::Ident { .. } => {}
        GPattern::Keys { defaults, .. } => {
            for expr in defaults.values() {
                count_ref_roots(expr, in_loop, counts);
            }
        }
        GPattern::Vector { items, rest, .. } => {
            for item in items {
                count_pattern_ref_roots(item, in_loop, counts);
            }
            if let Some(rest) = rest {
                count_pattern_ref_roots(rest, in_loop, counts);
            }
        }
    }
}
