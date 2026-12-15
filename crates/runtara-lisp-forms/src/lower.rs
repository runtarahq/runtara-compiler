// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! A workflow lowered into the general kernel.
//!
//! The lowering knows the language's control forms and nothing of what an effect is:
//!
//! - **A call of an effect**, `(ns/member args... {options})`, becomes an [`EffectCall`] in a
//!   [`GExpr::Group`] that carries the step's id, kind and name. The effect's declaration
//!   says what the arguments are:
//!   - with positional inputs declared, each argument is the input of that name, in order;
//!   - with none, the call's one argument is a map of the inputs themselves.
//!
//!   The options are passed on as written, in a map of their own. The step's kind is the
//!   declaration's, or the effect's name.
//! - **`try`** becomes a group with a handler.
//! - **`fail`** is an operator, and needs nothing here.
//!
//! - **`loop` and `recur`** become a [`GExpr::Loop`], **a mapping form over a function that
//!   calls an effect** a [`GExpr::Each`], and **futures** a [`GExpr::Parallel`]. A loop and a
//!   mapping form are steps, in a group of their own. `:timeout-ms` on either is a
//!   [`GExpr::Deadline`] around it, and `:parallelism` says how many items overlap.

use std::collections::{BTreeMap, HashSet};
use std::fmt;

use runtara_lisp::ast::{
    CtxParam, DataParam, EffectCallExpr, LispWorkflow, MapKey, Parallelism, PathExpr,
};
use runtara_lisp::kernel::{Control, KExpr, MAIN_BRANCH, expand};
use runtara_lisp::node_ids::{
    RESERVED_STEP_IDS, StepId, nearest_step_id, step_ids, unnamed_call_id,
};
use runtara_lisp::pure_expr::{PureExprIr, PureLetPattern};
use runtara_lisp::pure_ir::{get_chain, kernel_to_pure_ir, let_pattern_to_pure_ir};
use runtara_lisp::span::{Span, Spanned};
use runtara_lisp::{EffectDeclarations, EffectName};
use serde_json::Value;

use crate::forms::{Arg, FormCall, Forms, NoForms};
use crate::general::{GBinding, GExpr, GPattern, Handler, IdFrom, Step};

/// Why a workflow has no general kernel form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerError {
    /// A call of an effect nobody declared.
    Undeclared { effect: EffectName, at: Span },
    /// A call whose arguments do not fit the effect's declaration.
    Arguments {
        effect: EffectName,
        what: String,
        at: Span,
    },
    /// Something the general kernel cannot hold.
    Unsupported { what: String, at: Span },
    /// An `:id` that is no step ID: `nearest` is the one closest to it that is.
    StepId {
        id: String,
        nearest: String,
        at: Span,
    },
    /// A step that asks for the id `id`, which another step has. A step's records are kept
    /// under its id, so ids are never numbered: one numbered after where its step is would
    /// pass that step's records to another when an edit moves the steps.
    StepClash { id: String, at: Span },
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undeclared { effect, at } => {
                write!(f, "line {}: the effect `{effect}` is not declared", at.line)
            }
            Self::Arguments { effect, what, at } => {
                write!(f, "line {}: `{effect}` {what}", at.line)
            }
            Self::Unsupported { what, at } => write!(f, "line {}: {what}", at.line),
            Self::StepId { id, nearest, at } => write!(
                f,
                "line {}: `{id}` is not a step ID: use lowercase letters, digits and `-`, \
                 at most {} characters, such as `{nearest}`",
                at.line,
                runtara_durable_keys::MAX_STEP_ID_LEN
            ),
            Self::StepClash { id, at } if RESERVED_STEP_IDS.contains(&id.as_str()) => {
                write!(
                    f,
                    "line {}: `{id}` is the ID of the canvas's {id} node: give this step \
                     another name (bind it to another name, or give it another `:id`)",
                    at.line
                )
            }
            Self::StepClash { id, at } => write!(
                f,
                "line {}: another step has the ID `{id}`: give this step a name of its own \
                 (bind it to a name, or give it an `:id`), so that no edit can pass one \
                 step's records to the other",
                at.line
            ),
        }
    }
}

impl std::error::Error for LowerError {}

type Lowered = Result<GExpr, LowerError>;

struct Lower<'a> {
    workflow: &'a LispWorkflow,
    effects: &'a EffectDeclarations,
    forms: &'a dyn Forms,
    ids: BTreeMap<(usize, usize), StepId>,
    taken: HashSet<String>,
}

/// Lower a workflow's body into the general kernel, against the declared effects.
///
/// The program's input is an object with `data`, `variables` and `run`: the run's parameters
/// read them.
pub fn lower_workflow(workflow: &LispWorkflow, effects: &EffectDeclarations) -> Lowered {
    lower_workflow_with(workflow, effects, &NoForms)
}

/// [`lower_workflow`], with an embedder's forms: every call is offered to `forms` before it
/// is taken as a call of the effect it names.
pub fn lower_workflow_with(
    workflow: &LispWorkflow,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
) -> Lowered {
    let ids = step_ids(workflow);
    let mut lower = Lower {
        workflow,
        effects,
        forms,
        taken: ids
            .values()
            .map(|step| step.id.clone())
            .chain(RESERVED_STEP_IDS.map(str::to_string))
            .collect(),
        ids,
    };
    let body = expand(&workflow.body);
    let mut locals = HashSet::new();
    match &workflow.run_params.data {
        DataParam::Destructured { keys, defaults } => {
            // The keys are bound from `data` around the whole body.
            let mut lowered_defaults = BTreeMap::new();
            for (key, default) in defaults {
                lowered_defaults.insert(key.clone(), lower.expr(&expand(default), &locals)?);
            }
            locals.extend(keys.iter().cloned());
            let inner = lower.expr(&body, &locals)?;
            Ok(GExpr::Let {
                bindings: vec![GBinding {
                    pattern: GPattern::Keys {
                        keys: keys.clone(),
                        defaults: lowered_defaults,
                    },
                    value: GExpr::Ref {
                        path: "data".to_string(),
                    },
                }],
                body: Box::new(inner),
            })
        }
        DataParam::Wildcard | DataParam::Ident(_) => lower.expr(&body, &locals),
    }
}

impl Lower<'_> {
    /// How a name that is not a local reads: the run's parameters, or `nil`.
    fn resolve(&self, path: &PathExpr) -> PureExprIr {
        let input = |name: &str| PureExprIr::Ref {
            path: name.to_string(),
        };
        let params = &self.workflow.run_params;
        match &params.ctx {
            Some(CtxParam::Destructured(keys)) if keys.contains(&path.root) => {
                return get_chain(input(&path.root), &path.segments);
            }
            Some(CtxParam::Ident(name)) if *name == path.root => {
                return match path.segments.split_first() {
                    Some((first, rest)) if first == "variables" || first == "run" => {
                        get_chain(input(first), rest)
                    }
                    Some(_) => PureExprIr::Lit { value: Value::Null },
                    None => PureExprIr::Map {
                        entries: BTreeMap::from([
                            ("run".to_string(), input("run")),
                            ("variables".to_string(), input("variables")),
                        ]),
                    },
                };
            }
            _ => {}
        }
        if matches!(&params.data, DataParam::Ident(name) if *name == path.root) {
            return get_chain(input("data"), &path.segments);
        }
        PureExprIr::Lit { value: Value::Null }
    }

    fn pure(&self, expr: &Spanned<KExpr>, locals: &HashSet<String>) -> Lowered {
        let resolve = |path: &PathExpr| self.resolve(path);
        kernel_to_pure_ir(&expr.node, &resolve, locals)
            .map(|ir| GExpr::from(&ir))
            .map_err(|e| LowerError::Unsupported {
                what: format!("{} where only a pure expression can be", e.form),
                at: expr.span,
            })
    }

    fn expr(&mut self, expr: &Spanned<KExpr>, locals: &HashSet<String>) -> Lowered {
        match &expr.node {
            KExpr::Fn(_) => {
                return Err(LowerError::Unsupported {
                    what: "a function where only a call's argument or option can be one"
                        .to_string(),
                    at: expr.span,
                });
            }
            KExpr::Recur(_) => {
                return Err(LowerError::Unsupported {
                    what: "`recur` outside the tail of a `loop`".to_string(),
                    at: expr.span,
                });
            }
            _ => {}
        }
        if !expr.node.is_effectful() {
            return self.pure(expr, locals);
        }
        let all = |lower: &mut Self, items: &[Spanned<KExpr>]| {
            items
                .iter()
                .map(|item| lower.expr(item, locals))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match &expr.node {
            KExpr::Lit(_) | KExpr::Ref(_) => self.pure(expr, locals)?,
            KExpr::Vector(items) => GExpr::Vector {
                items: all(self, items)?,
            },
            KExpr::Set(items) => GExpr::Set {
                items: all(self, items)?,
            },
            KExpr::Map(entries) => GExpr::Entries {
                entries: entries
                    .iter()
                    .map(|(key, value)| {
                        let key = match &key.node {
                            MapKey::Keyword(name) => GExpr::Kw { name: name.clone() },
                            MapKey::Str(text) => GExpr::string(text),
                        };
                        Ok((key, self.expr(value, locals)?))
                    })
                    .collect::<Result<_, _>>()?,
            },
            KExpr::Let { bindings, body } => {
                let mut inner = locals.clone();
                let mut lowered = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    let value = self.expr(&binding.value, &inner)?;
                    let resolve = |path: &PathExpr| self.resolve(path);
                    let pattern: PureLetPattern =
                        let_pattern_to_pure_ir(&binding.pattern, &resolve, &mut inner).map_err(
                            |e| LowerError::Unsupported {
                                what: format!("{} in the default of a pattern", e.form),
                                at: binding.value.span,
                            },
                        )?;
                    lowered.push(GBinding {
                        pattern: (&pattern).into(),
                        value,
                    });
                }
                GExpr::Let {
                    bindings: lowered,
                    body: Box::new(self.expr(body, &inner)?),
                }
            }
            KExpr::If {
                cond,
                then_branch,
                else_branch,
            } => GExpr::If {
                cond: Box::new(self.expr(cond, locals)?),
                then_branch: Box::new(self.expr(then_branch, locals)?),
                else_branch: match else_branch {
                    Some(otherwise) => Some(Box::new(self.expr(otherwise, locals)?)),
                    None => None,
                },
            },
            KExpr::Pure { op, args } => GExpr::Call {
                op: op.to_pure_expr_op(),
                args: all(self, args)?,
            },
            KExpr::Coll {
                op,
                f,
                collection,
                init,
            } => {
                if f.body.node.is_effectful() {
                    return Err(LowerError::Unsupported {
                        what: "an effect in the function of a collection form: each call \
                               needs a place of its own, which only a loop gives"
                            .to_string(),
                        at: f.body.span,
                    });
                }
                let mut inner = locals.clone();
                inner.extend(f.params.iter().map(|p| p.node.clone()));
                GExpr::Coll {
                    op: op.clone(),
                    params: f.params.iter().map(|p| p.node.clone()).collect(),
                    body: Box::new(self.pure(&f.body, &inner)?),
                    collection: Box::new(self.expr(collection, locals)?),
                    init: match init {
                        Some(init) => Some(Box::new(self.expr(init, locals)?)),
                        None => None,
                    },
                }
            }
            KExpr::Helper { inlined, .. } => self.expr(inlined, locals)?,
            KExpr::Control(Control::Try {
                body,
                error_var,
                handler,
            }) => {
                let mut inner = locals.clone();
                inner.insert(error_var.node.clone());
                GExpr::Group {
                    step: None,
                    body: Box::new(self.expr(body, locals)?),
                    handler: Some(Handler {
                        error: error_var.node.clone(),
                        body: Box::new(self.expr(handler, &inner)?),
                    }),
                }
            }
            KExpr::Effect(call) => self.call(call, expr.span, locals)?,
            KExpr::Control(Control::While(looped)) => {
                let mut inner = locals.clone();
                inner.insert(looped.prev_var.node.clone());
                inner.extend(looped.index_var.iter().map(|name| name.node.clone()));
                let body = GExpr::Loop {
                    prev: looped.prev_var.node.clone(),
                    index: looped.index_var.as_ref().map(|name| name.node.clone()),
                    condition: Box::new(self.expr(&looped.condition, &inner)?),
                    // A `loop` is bounded by its own condition.
                    limit: looped
                        .max_iterations
                        .map(std::num::NonZeroU32::get)
                        .filter(|limit| *limit != u32::MAX),
                    body: Box::new(self.expr(&looped.body, &inner)?),
                };
                let body = self.within(&looped.timeout_ms, body, locals)?;
                self.step(expr.span, looped.id.as_deref(), "Loop", &looped.name, body)?
            }
            KExpr::Control(Control::Split(split)) => {
                let collection = self.expr(&split.collection, locals)?;
                let mut inner = locals.clone();
                inner.insert(split.item_var.node.clone());
                inner.extend(split.index_var.iter().map(|name| name.node.clone()));
                let body = GExpr::Each {
                    item: split.item_var.node.clone(),
                    index: split.index_var.as_ref().map(|name| name.node.clone()),
                    collection: Box::new(collection),
                    overlap: match split.parallelism {
                        None => false,
                        Some(Parallelism::Unlimited) => true,
                        Some(Parallelism::Bounded(limit)) => limit.get() > 1,
                    },
                    limit: match split.parallelism {
                        Some(Parallelism::Bounded(limit)) => Some(limit.get()),
                        _ => None,
                    },
                    body: Box::new(self.expr(&split.body, &inner)?),
                };
                let body = self.within(&split.timeout_ms, body, locals)?;
                self.step(expr.span, split.id.as_deref(), "Each", &split.name, body)?
            }
            // Each body of a parallel form is a step of its own, named after its binding: a
            // durability key leaves the body's number out, so its name tells the bodies apart,
            // and reordering them changes no key. A body that is one step already is that step.
            KExpr::Control(Control::Parallel(branches)) => GExpr::Parallel {
                bodies: branches
                    .iter()
                    .map(|branch| {
                        let body = self.expr(&branch.value, locals)?;
                        let body = match body {
                            step if step.is_step() => step,
                            body if branch.name.node == MAIN_BRANCH => {
                                // Synthetic branch created by `futures_let` for bindings running
                                // alongside a futures group. It never appears in `NodeIdMap`, so
                                // do not look up its outer `let` span in `self.ids` (which could
                                // steal a later step's ID), and derive a position-independent ID
                                // from its own first step so multiple futures groups never clash.
                                let id = main_branch_id(&body);
                                if !self.taken.insert(id.clone()) {
                                    return Err(LowerError::StepClash {
                                        id,
                                        at: branch.name.span,
                                    });
                                }
                                GExpr::Group {
                                    step: Some(Step {
                                        id,
                                        kind: "Branch".to_string(),
                                        effect: None,
                                        name: None,
                                        id_from: IdFrom::Derived,
                                    }),
                                    handler: None,
                                    body: Box::new(body),
                                }
                            }
                            body => {
                                // A body with no name to make an ID from is `branch`, as one
                                // with no name is.
                                let id = runtara_durable_keys::normalize_step_id(&branch.name.node);
                                self.step(branch.name.span, id.as_deref(), "Branch", &None, body)?
                            }
                        };
                        Ok((branch.name.node.clone(), body))
                    })
                    .collect::<Result<_, _>>()?,
            },
            KExpr::Fn(_) => {
                return Err(LowerError::Unsupported {
                    what: "a function where only a call's argument or option can be one"
                        .to_string(),
                    at: expr.span,
                });
            }
            // A loop with no effect in it is pure, and was lowered as such above.
            KExpr::Loop { .. } => self.pure(expr, locals)?,
            KExpr::Recur(_) => {
                return Err(LowerError::Unsupported {
                    what: "`recur` outside the tail of a `loop`".to_string(),
                    at: expr.span,
                });
            }
        })
    }

    /// The step id of the form at `at`: the one the construct ids give it. Where expansion
    /// moved the form's span outward (a `try`'s body is its `fn`), it is the first id not
    /// yet given that lies inside. A step the source has no place for (one a form's expansion
    /// made, a parallel body) is given `explicit`, else `unnamed`. An `:id` that is no step ID
    /// is refused, and so is an id another step has: ids are never numbered.
    fn step_id(
        &mut self,
        at: Span,
        explicit: Option<&str>,
        unnamed: &str,
    ) -> Result<StepId, LowerError> {
        if let Some(id) = explicit
            && runtara_durable_keys::validate_step_id(id).is_err()
        {
            return Err(LowerError::StepId {
                id: id.to_string(),
                nearest: nearest_step_id(id),
                at,
            });
        }
        let exact = (at.start, at.end);
        let inside = || {
            self.ids
                .keys()
                .find(|(start, end)| *start >= at.start && *end <= at.end)
                .copied()
        };
        let found = self
            .ids
            .contains_key(&exact)
            .then_some(exact)
            .or_else(inside);
        if let Some(step) = found.and_then(|key| self.ids.remove(&key)) {
            if let Some(id) = step.clash {
                return Err(LowerError::StepClash { id, at });
            }
            self.taken.insert(step.id.clone());
            return Ok(step);
        }
        let id = explicit.unwrap_or(unnamed).to_string();
        if !self.taken.insert(id.clone()) {
            return Err(LowerError::StepClash { id, at });
        }
        Ok(StepId {
            id,
            id_from: if explicit.is_some() {
                IdFrom::Name
            } else {
                IdFrom::Derived
            },
            clash: None,
        })
    }

    /// `body` under a deadline of `timeout` milliseconds, when the form has one.
    fn within(
        &mut self,
        timeout: &Option<Box<Spanned<KExpr>>>,
        body: GExpr,
        locals: &HashSet<String>,
    ) -> Lowered {
        Ok(match timeout {
            Some(millis) => GExpr::Deadline {
                millis: Box::new(self.expr(millis, locals)?),
                body: Box::new(body),
            },
            None => body,
        })
    }

    /// `body` as the step at `at`: in a group with the step's id, kind and name.
    fn step(
        &mut self,
        at: Span,
        explicit: Option<&str>,
        kind: &str,
        name: &Option<String>,
        body: GExpr,
    ) -> Lowered {
        let unnamed = match kind {
            "Loop" => "while",
            "Each" => "split",
            _ => "branch",
        };
        let StepId { id, id_from, .. } = self.step_id(at, explicit, unnamed)?;
        Ok(GExpr::Group {
            step: Some(Step {
                id,
                kind: kind.to_string(),
                effect: None,
                name: name.clone(),
                id_from,
            }),
            handler: None,
            body: Box::new(body),
        })
    }

    /// An argument or an option of a call: a value, or a function with its body lowered.
    fn arg(&mut self, arg: &Spanned<KExpr>, locals: &HashSet<String>) -> Result<Arg, LowerError> {
        Ok(match &arg.node {
            KExpr::Fn(function) => {
                let mut inner = locals.clone();
                inner.extend(function.params.iter().map(|p| p.node.clone()));
                Arg::Function {
                    params: function.params.iter().map(|p| p.node.clone()).collect(),
                    body: self.expr(&function.body, &inner)?,
                }
            }
            _ => Arg::Value(self.expr(arg, locals)?),
        })
    }

    /// A call: one of the embedder's forms where it takes the call, else a call of the
    /// effect it names, in a group that is the step.
    fn call(
        &mut self,
        call: &EffectCallExpr<KExpr>,
        at: Span,
        locals: &HashSet<String>,
    ) -> Lowered {
        let effect = EffectName::new(&call.namespace, &call.member);
        let declared = self.effects.get(&call.namespace, &call.member);
        let mut args = Vec::with_capacity(call.args.len());
        for arg in &call.args {
            args.push(self.arg(arg, locals)?);
        }
        let mut options = Vec::with_capacity(call.options.len());
        for (key, value) in &call.options {
            options.push((key.clone(), self.arg(value, locals)?));
        }
        let unnamed =
            unnamed_call_id(&call.namespace, &call.member).unwrap_or_else(|| "call".to_string());
        let StepId { id, id_from, .. } = self.step_id(at, call.id.as_deref(), &unnamed)?;
        let form = FormCall {
            step: Step {
                id,
                kind: declared
                    .and_then(|d| d.kind.clone())
                    .unwrap_or_else(|| effect.to_string()),
                effect: Some(effect.to_string()),
                name: call.name.clone(),
                id_from,
            },
            effect,
            declared,
            args,
            options,
            at,
        };
        match self.forms.expand(&form) {
            Some(expanded) => expanded,
            None => Ok(form.as_step(form.call(&[])?)),
        }
    }
}

/// The step ID of the first step inside `expr` (outermost, left-to-right), if any.
fn first_step_id(expr: &GExpr) -> Option<String> {
    let mut found = None;
    expr.walk(&mut |node| {
        if found.is_none()
            && let GExpr::Group {
                step: Some(step), ..
            } = node
        {
            found = Some(step.id.clone());
        }
    });
    found
}

/// Position-independent step ID for a synthetic `MAIN_BRANCH` wrapping bindings that run
/// alongside a futures group: `main-<first-step-id>`, truncated cleanly to `MAX_STEP_ID_LEN`.
fn main_branch_id(body: &GExpr) -> String {
    const PREFIX: &str = "main-";
    match first_step_id(body) {
        Some(first) => {
            let keep = first
                .len()
                .min(runtara_durable_keys::MAX_STEP_ID_LEN - PREFIX.len());
            let trimmed = first[..keep].trim_end_matches('-');
            if trimmed.is_empty() {
                "runtara-main".to_string()
            } else {
                format!("{PREFIX}{trimmed}")
            }
        }
        None => "runtara-main".to_string(),
    }
}
