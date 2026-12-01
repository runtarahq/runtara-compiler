// Copyright (C) 2025 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The kernel: what a workflow means, with every piece of sugar expanded.
//!
//! Parsing produces the surface tree ([`Expr`]): the forms as written, which the studio
//! projects, edits and formats. [`expand`] turns it into a [`KExpr`], the small language every
//! pass that decides what a program means works on (pure IR, evaluation, dry-run, dataflow,
//! validation, compilation).
//!
//! The kernel's special forms are `let`, `if` and `fn` (a [`Lambda`], only ever in a callback
//! position). Everything else is a call: a pure op, a collection op taking a [`Lambda`], a
//! `defn-` helper, a call of an effect ([`KExpr::Effect`]), or a control op (
//! [`Control`]). `cond`, `case` and `do` do not exist here: they are nested `if`s and `let`s.

use serde_json::Value;

use crate::ast::{
    CaseLiteral, EffectCallExpr, Expr, LetBinding, LetPattern, MapKey, ParallelBinding, PureOp,
    SplitExpr, WhileExpr,
};
use crate::span::{Span, Spanned};

/// A literal value.
#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    Nil,
    Bool(bool),
    Int(i64),
    /// An integer literal too large for `i64`, as written (`12345678901234567890` or `1N`).
    BigInt(String),
    Float(f64),
    Str(String),
    Keyword(String),
}

/// `(fn [params] body)` in a callback position. A lambda never escapes: it is only ever an
/// argument of a collection op or a control op.
#[derive(Debug, Clone, PartialEq)]
pub struct Lambda {
    pub params: Vec<Spanned<String>>,
    pub body: Box<Spanned<KExpr>>,
}

/// A pure higher-order collection op: the IR's. Its lambda's parameters, in order:
/// `[item]`, except `MapIndexed` (`[index item]`) and `Reduce` (`[acc item]`).
pub use crate::pure_expr::CollOp;

/// An operation that arranges other code and has no durability of its own.
#[derive(Debug, Clone, PartialEq)]
pub enum Control {
    Split(SplitExpr<KExpr>),
    While(WhileExpr<KExpr>),
    Parallel(Vec<ParallelBinding<KExpr>>),
    /// `(try (fn [] body) (fn [error_var] handler))`. The handler is an ordinary
    /// expression: it runs whenever the body fails, and its value is the try's value.
    Try {
        body: Box<Spanned<KExpr>>,
        error_var: Spanned<String>,
        handler: Box<Spanned<KExpr>>,
    },
}

/// A kernel expression.
#[derive(Debug, Clone, PartialEq)]
pub enum KExpr {
    Lit(Lit),
    /// A name, with an optional static key path (`data.orderId`): `get-in` on the name.
    Ref(String),
    Vector(Vec<Spanned<KExpr>>),
    Set(Vec<Spanned<KExpr>>),
    Map(Vec<(Spanned<MapKey>, Spanned<KExpr>)>),
    Let {
        bindings: Vec<LetBinding<KExpr>>,
        body: Box<Spanned<KExpr>>,
    },
    If {
        cond: Box<Spanned<KExpr>>,
        then_branch: Box<Spanned<KExpr>>,
        else_branch: Option<Box<Spanned<KExpr>>>,
    },
    /// A call of a pure op.
    Pure {
        op: PureOp,
        args: Vec<Spanned<KExpr>>,
    },
    /// A call of a pure collection op with its callback.
    Coll {
        op: CollOp,
        f: Lambda,
        collection: Box<Spanned<KExpr>>,
        /// `reduce`'s initial value.
        init: Option<Box<Spanned<KExpr>>>,
    },
    /// A call of a `defn-` helper: `args` as written, `inlined` the body with them substituted.
    Helper {
        name: String,
        args: Vec<Spanned<KExpr>>,
        inlined: Box<Spanned<KExpr>>,
    },
    /// A call of an effect: the one way a program reaches the outside world.
    Effect(EffectCallExpr<KExpr>),
    /// A function given to a call, as an argument or an option.
    Fn(Lambda),
    Control(Control),
    /// A `loop` with no effect in it: the bindings, as a `let`'s, and a body whose tails are
    /// its value or a [`KExpr::Recur`] that starts the next pass.
    Loop {
        bindings: Vec<LetBinding<KExpr>>,
        body: Box<Spanned<KExpr>>,
    },
    /// `(recur args...)`. In a loop that is a step, the loop's tail rewrite replaces every
    /// one; in a pure [`KExpr::Loop`] it stays, in tail position.
    Recur(Vec<Spanned<KExpr>>),
}

impl KExpr {
    /// Whether this expression is, or contains, an effect, await or control op.
    pub fn is_effectful(&self) -> bool {
        match self {
            Self::Lit(_) | Self::Ref(_) => false,
            Self::Vector(items) | Self::Set(items) => items.iter().any(|i| i.node.is_effectful()),
            Self::Map(entries) => entries.iter().any(|(_, v)| v.node.is_effectful()),
            Self::Let { bindings, body } | Self::Loop { bindings, body } => {
                bindings.iter().any(|b| {
                    b.value.node.is_effectful()
                        || b.pattern
                            .default_exprs()
                            .iter()
                            .any(|d| d.node.is_effectful())
                }) || body.node.is_effectful()
            }
            Self::If {
                cond,
                then_branch,
                else_branch,
            } => {
                cond.node.is_effectful()
                    || then_branch.node.is_effectful()
                    || else_branch.as_ref().is_some_and(|e| e.node.is_effectful())
            }
            Self::Pure { args, .. } => args.iter().any(|a| a.node.is_effectful()),
            Self::Coll {
                f,
                collection,
                init,
                ..
            } => {
                f.body.node.is_effectful()
                    || collection.node.is_effectful()
                    || init.as_ref().is_some_and(|i| i.node.is_effectful())
            }
            Self::Helper { args, inlined, .. } => {
                args.iter().any(|a| a.node.is_effectful()) || inlined.node.is_effectful()
            }
            Self::Control(Control::Try { body, handler, .. }) => {
                body.node.is_effectful() || handler.node.is_effectful()
            }
            Self::Effect(_) | Self::Control(_) => true,
            // A function is a value where it stands.
            Self::Fn(_) => false,
            Self::Recur(args) => args.iter().any(|a| a.node.is_effectful()),
        }
    }
}

impl KExpr {
    /// Every direct sub-expression, in source order, including those in a step's options and
    /// a callback's body.
    pub fn children(&self) -> Vec<&Spanned<KExpr>> {
        let mut out: Vec<&Spanned<KExpr>> = Vec::new();
        fn opt<'a>(out: &mut Vec<&'a Spanned<KExpr>>, e: &'a Option<Box<Spanned<KExpr>>>) {
            if let Some(e) = e {
                out.push(e);
            }
        }
        fn pattern<'a>(out: &mut Vec<&'a Spanned<KExpr>>, p: &'a LetPattern<KExpr>) {
            out.extend(p.default_exprs());
        }
        match self {
            Self::Lit(_) | Self::Ref(_) => {}
            Self::Vector(items) | Self::Set(items) => out.extend(items),
            Self::Map(entries) => out.extend(entries.iter().map(|(_, v)| v)),
            Self::Let { bindings, body } | Self::Loop { bindings, body } => {
                for b in bindings {
                    pattern(&mut out, &b.pattern);
                    out.push(&b.value);
                }
                out.push(body);
            }
            Self::If {
                cond,
                then_branch,
                else_branch,
            } => {
                out.push(cond);
                out.push(then_branch);
                opt(&mut out, else_branch);
            }
            Self::Pure { args, .. } => out.extend(args),
            Self::Coll {
                f,
                collection,
                init,
                ..
            } => {
                opt(&mut out, init);
                out.push(collection);
                out.push(&f.body);
            }
            Self::Helper { inlined, .. } => out.push(inlined),
            Self::Recur(args) => out.extend(args),
            Self::Effect(call) => {
                out.extend(&call.args);
                out.extend(call.options.iter().map(|(_, value)| value));
            }
            Self::Fn(function) => out.push(&function.body),
            Self::Control(Control::Split(sp)) => {
                out.push(&sp.collection);
                opt(&mut out, &sp.timeout_ms);
                out.push(&sp.body);
            }
            Self::Control(Control::While(w)) => {
                out.push(&w.condition);
                opt(&mut out, &w.timeout_ms);
                out.push(&w.body);
            }
            Self::Control(Control::Parallel(branches)) => {
                out.extend(branches.iter().map(|b| &b.value));
            }
            Self::Control(Control::Try { body, handler, .. }) => {
                out.push(body);
                out.push(handler);
            }
        }
        out
    }

    /// Whether this expression is, or contains, a node `pred` holds for.
    pub fn any(&self, pred: &dyn Fn(&KExpr) -> bool) -> bool {
        pred(self) || self.children().iter().any(|c| c.node.any(pred))
    }

    /// Whether this is a single step: a call of an effect, a split or a while.
    pub fn is_effect_step(&self) -> bool {
        matches!(
            self,
            Self::Effect(_) | Self::Control(Control::Split(_) | Control::While(_))
        )
    }

    /// The step's `:id` option, when it has one.
    pub fn explicit_id(&self) -> Option<&str> {
        self.step_meta().0
    }

    /// The step's `:name` option, when it has one.
    pub fn step_name(&self) -> Option<&str> {
        self.step_meta().1
    }

    /// The step's `:id` option, to set; `None` when this is not a step.
    fn id_mut(&mut self) -> Option<&mut Option<String>> {
        Some(match self {
            Self::Effect(s) => &mut s.id,
            Self::Control(Control::Split(s)) => &mut s.id,
            Self::Control(Control::While(s)) => &mut s.id,
            _ => return None,
        })
    }

    fn step_meta(&self) -> (Option<&str>, Option<&str>) {
        fn pair<'a>(
            id: &'a Option<String>,
            name: &'a Option<String>,
        ) -> (Option<&'a str>, Option<&'a str>) {
            (id.as_deref(), name.as_deref())
        }
        match self {
            Self::Effect(s) => pair(&s.id, &s.name),
            Self::Control(Control::Split(s)) => pair(&s.id, &s.name),
            Self::Control(Control::While(s)) => pair(&s.id, &s.name),
            _ => (None, None),
        }
    }
}

/// Expand a surface expression into the kernel.
pub fn expand(e: &Spanned<Expr>) -> Spanned<KExpr> {
    Spanned::new(expand_node(&e.node, e.span), e.span)
}

fn ex(e: &Spanned<Expr>) -> Spanned<KExpr> {
    expand(e)
}

fn exb(e: &Spanned<Expr>) -> Box<Spanned<KExpr>> {
    Box::new(expand(e))
}

fn ex_opt(e: &Option<Box<Spanned<Expr>>>) -> Option<Box<Spanned<KExpr>>> {
    e.as_deref().map(exb)
}

fn ex_map<K: Ord + Clone>(
    m: &std::collections::BTreeMap<K, Spanned<Expr>>,
) -> std::collections::BTreeMap<K, Spanned<KExpr>> {
    m.iter().map(|(k, v)| (k.clone(), ex(v))).collect()
}

fn lit_of_case(lit: &CaseLiteral) -> Lit {
    match lit {
        CaseLiteral::Nil => Lit::Nil,
        CaseLiteral::Bool(b) => Lit::Bool(*b),
        CaseLiteral::Int(n) => Lit::Int(*n),
        CaseLiteral::BigInt(s) => Lit::BigInt(s.clone()),
        CaseLiteral::Float(f) => Lit::Float(*f),
        CaseLiteral::Str(s) => Lit::Str(s.clone()),
        CaseLiteral::Keyword(k) => Lit::Keyword(k.clone()),
    }
}

fn if_node(
    cond: Spanned<KExpr>,
    then_branch: Spanned<KExpr>,
    else_branch: Option<Spanned<KExpr>>,
) -> KExpr {
    KExpr::If {
        cond: Box::new(cond),
        then_branch: Box::new(then_branch),
        else_branch: else_branch.map(Box::new),
    }
}

/// `(cond t1 a1 t2 a2 ... d)` as `(if t1 a1 (if t2 a2 ... d))`. Every `if` it expands to
/// carries the form's span, so what the compiler makes of them maps back onto the form.
fn expand_cond(
    arms: &[(Spanned<Expr>, Spanned<Expr>)],
    else_branch: Option<Spanned<KExpr>>,
    span: Span,
) -> KExpr {
    let mut acc = else_branch;
    for (test, arm) in arms.iter().rev() {
        let node = if_node(ex(test), ex(arm), acc);
        acc = Some(Spanned::new(node, span));
    }
    acc.map(|a| a.node).unwrap_or(KExpr::Lit(Lit::Nil))
}

/// The name a `case` binds its value to while its arms test it.
const CASE_VALUE: &str = "__case";

/// `(case x l1 a1 l2 a2 d)` as `(let [v x] (if (= v l1) a1 (if (= v l2) a2 d)))`.
/// An atomic value (`Lit` or `Ref`), or a pure value tested only once (one arm with a default),
/// is tested directly; anything else is bound once so it is never evaluated multiple times.
fn expand_case(
    scrutinee: &Spanned<Expr>,
    arms: &[(Spanned<CaseLiteral>, Spanned<Expr>)],
    else_branch: &Option<Box<Spanned<Expr>>>,
    span: Span,
) -> KExpr {
    let value = ex(scrutinee);
    let atomic = matches!(value.node, KExpr::Lit(_) | KExpr::Ref(_));
    let tested_once = arms.len() == 1 && else_branch.is_some();
    let bound = value.node.is_effectful() || (!atomic && !tested_once);
    let tested = if bound {
        Spanned::new(KExpr::Ref(CASE_VALUE.to_string()), value.span)
    } else {
        value.clone()
    };
    // With no default, nothing matching is an error.
    let mut acc = Some(ex_opt(else_branch).map(|b| *b).unwrap_or_else(|| {
        Spanned::new(
            KExpr::Pure {
                op: PureOp::NoMatchingClause,
                args: vec![tested.clone()],
            },
            span,
        )
    }));
    for (lit, arm) in arms.iter().rev() {
        let test = Spanned::new(
            KExpr::Pure {
                op: PureOp::Eq,
                args: vec![
                    tested.clone(),
                    Spanned::new(KExpr::Lit(lit_of_case(&lit.node)), lit.span),
                ],
            },
            lit.span,
        );
        acc = Some(Spanned::new(if_node(test, ex(arm), acc), span));
    }
    let chain = acc.expect("a case always ends in its default");
    if !bound {
        return chain.node;
    }
    KExpr::Let {
        bindings: vec![LetBinding {
            pattern: LetPattern::Ident(Spanned::new(CASE_VALUE.to_string(), value.span)),
            value,
        }],
        body: Box::new(chain),
    }
}

/// `(do a b c)` as `(let [_ a _ b] c)`.
fn expand_do(exprs: &[Spanned<Expr>]) -> KExpr {
    match exprs.split_last() {
        None => KExpr::Lit(Lit::Nil),
        Some((last, [])) => ex(last).node,
        Some((last, leading)) => KExpr::Let {
            bindings: leading
                .iter()
                .map(|e| LetBinding {
                    pattern: LetPattern::Wildcard,
                    value: ex(e),
                })
                .collect(),
            body: exb(last),
        },
    }
}

/// Expand a surface expression that carries no span of its own.
pub fn expand_expr(e: &Expr) -> KExpr {
    expand_node(e, Span::default())
}

fn expand_node(e: &Expr, span: Span) -> KExpr {
    match e {
        Expr::Nil => KExpr::Lit(Lit::Nil),
        Expr::Bool(b) => KExpr::Lit(Lit::Bool(*b)),
        Expr::Int(n) => KExpr::Lit(Lit::Int(*n)),
        Expr::BigInt(s) => KExpr::Lit(Lit::BigInt(s.clone())),
        Expr::Float(f) => KExpr::Lit(Lit::Float(*f)),
        Expr::Str(s) => KExpr::Lit(Lit::Str(s.clone())),
        Expr::Keyword(k) => KExpr::Lit(Lit::Keyword(k.clone())),
        // A path is its name followed by a `get` per key (`data.orderId` is
        // `(get data :orderId)`); a whole-number segment indexes a vector.
        Expr::Path(p) => p
            .segments
            .iter()
            .fold(KExpr::Ref(p.root.clone()), |target, seg| {
                let key = match seg.parse::<i64>() {
                    Ok(idx) => KExpr::Lit(Lit::Int(idx)),
                    Err(_) => KExpr::Lit(Lit::Keyword(seg.clone())),
                };
                KExpr::Pure {
                    op: PureOp::Get,
                    args: vec![Spanned::new(target, span), Spanned::new(key, span)],
                }
            }),
        Expr::Vector(items) => KExpr::Vector(items.iter().map(ex).collect()),
        Expr::Set(items) => KExpr::Set(items.iter().map(ex).collect()),
        Expr::Map(entries) => KExpr::Map(entries.iter().map(|(k, v)| (k.clone(), ex(v))).collect()),
        Expr::KeywordLookup {
            key,
            target,
            default,
        } => {
            let mut args = vec![
                ex(target),
                Spanned::new(KExpr::Lit(Lit::Keyword(key.clone())), span),
            ];
            if let Some(d) = default {
                args.push(ex(d));
            }
            KExpr::Pure {
                op: PureOp::Get,
                args,
            }
        }
        Expr::PureCall { op, args } => KExpr::Pure {
            op: *op,
            args: args.iter().map(ex).collect(),
        },
        Expr::HelperCall {
            name,
            args,
            inlined,
        } => KExpr::Helper {
            name: name.clone(),
            args: args.iter().map(ex).collect(),
            inlined: exb(inlined),
        },
        Expr::Coll {
            op,
            params,
            body,
            collection,
            init,
        } => KExpr::Coll {
            op: op.clone(),
            f: Lambda {
                params: params.clone(),
                body: exb(body),
            },
            collection: exb(collection),
            init: init.as_deref().map(exb),
        },
        Expr::Let { bindings, body } => futures_let(
            bindings.iter().map(expand_binding).collect(),
            ex(body),
            span,
        ),
        Expr::Do(exprs) => expand_do(exprs),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => KExpr::If {
            cond: exb(cond),
            then_branch: exb(then_branch),
            else_branch: ex_opt(else_branch),
        },
        Expr::Case {
            scrutinee,
            arms,
            else_branch,
        } => expand_case(scrutinee, arms, else_branch, span),
        Expr::Cond { arms, else_branch } => {
            expand_cond(arms, ex_opt(else_branch).map(|b| *b), span)
        }
        Expr::Parallel { branches } => KExpr::Control(Control::Parallel(
            branches
                .iter()
                .map(|b| ParallelBinding {
                    name: b.name.clone(),
                    value: ex(&b.value),
                })
                .collect(),
        )),
        Expr::Try {
            body,
            error_var,
            catch_arms,
            else_branch,
        } => KExpr::Control(Control::Try {
            body: exb(body),
            error_var: error_var.clone(),
            // The surface keeps the handler's `cond` as catch arms; the kernel has the
            // `cond` itself: no arm matching gives `nil`.
            handler: Box::new(Spanned::new(
                expand_cond(catch_arms, ex_opt(else_branch).map(|b| *b), span),
                span,
            )),
        }),
        Expr::Loop(l) if !l.is_effectful() => KExpr::Loop {
            bindings: l
                .bindings
                .iter()
                .map(|b| LetBinding {
                    pattern: expand_pattern(&b.pattern),
                    value: ex(&b.value),
                })
                .collect(),
            body: exb(&l.body),
        },
        Expr::Loop(l) => KExpr::Control(Control::While(expand_loop(l, span))),
        Expr::Recur(args) => KExpr::Recur(args.iter().map(ex).collect()),
        Expr::Fn { params, body } => KExpr::Fn(Lambda {
            params: params.clone(),
            body: exb(body),
        }),
        Expr::Call(c) => KExpr::Effect(EffectCallExpr {
            namespace: c.namespace.clone(),
            member: c.member.clone(),
            invoke_alias: c.invoke_alias.clone(),
            args: c.args.iter().map(ex).collect(),
            id: c.id.clone(),
            name: c.name.clone(),
            options: c
                .options
                .iter()
                .map(|(key, value)| (key.clone(), ex(value)))
                .collect(),
            has_options: c.has_options,
        }),
        Expr::Split(s) => KExpr::Control(Control::Split(SplitExpr {
            id: s.id.clone(),
            name: s.name.clone(),
            syntax: s.syntax,
            item_var: s.item_var.clone(),
            index_var: s.index_var.clone(),
            collection: exb(&s.collection),
            parallelism: s.parallelism,
            timeout_ms: ex_opt(&s.timeout_ms),
            body: exb(&s.body),
        })),
    }
}

/// The names a loop's while uses for the previous iteration's value and the iteration index.
const LOOP_PREV: &str = "__loop_prev";
const LOOP_INDEX: &str = "__loop_idx";
/// The key of the value a `recur` leaves: the next iteration's bindings, in order.
const LOOP_RECUR: &str = "__runtara_recur";

/// `(loop [b1 i1 ... bn in] body)` as the kernel's while.
///
/// The while runs its body while it is the first iteration or the last one ended in `recur`.
/// On the first iteration each binding is its initial value, evaluated there (an enclosing
/// binding it reads reaches the body as any loop body's does); after that, the value the
/// `recur` left. A tail `(recur a1 ... an)` leaves `{:__runtara_recur [a1 ... an]}`; any other
/// tail value is the loop's value. The iteration count is not bounded: a loop
/// ends by its own condition, the execution timeout or the run's lifetime.
fn expand_loop(l: &crate::ast::LoopExpr, span: Span) -> WhileExpr<KExpr> {
    let at = |node: KExpr| Spanned::new(node, span);
    let reference = |name: &str| at(KExpr::Ref(name.to_string()));
    let first = at(KExpr::Pure {
        op: PureOp::Eq,
        args: vec![reference(LOOP_INDEX), at(KExpr::Lit(Lit::Int(0)))],
    });
    let carried = at(KExpr::Pure {
        op: PureOp::Get,
        args: vec![
            reference(LOOP_PREV),
            at(KExpr::Lit(Lit::Keyword(LOOP_RECUR.to_string()))),
        ],
    });
    let bindings = l
        .bindings
        .iter()
        .enumerate()
        .map(|(i, b)| {
            let next = at(KExpr::Pure {
                op: PureOp::Nth,
                args: vec![carried.clone(), at(KExpr::Lit(Lit::Int(i as i64)))],
            });
            LetBinding {
                pattern: expand_pattern(&b.pattern),
                value: Spanned::new(
                    if_node(first.clone(), ex(&b.value), Some(next)),
                    b.value.span,
                ),
            }
        })
        .collect();
    let body = rewrite_loop_tails(ex(&l.body));
    let condition = at(if_node(
        first.clone(),
        at(KExpr::Lit(Lit::Bool(true))),
        // Only a map can be what a `recur` left; any other value is the loop's.
        Some(at(if_node(
            at(KExpr::Pure {
                op: PureOp::MapPred,
                args: vec![reference(LOOP_PREV)],
            }),
            at(KExpr::Pure {
                op: PureOp::Contains,
                args: vec![
                    reference(LOOP_PREV),
                    at(KExpr::Lit(Lit::Keyword(LOOP_RECUR.to_string()))),
                ],
            }),
            Some(at(KExpr::Lit(Lit::Bool(false)))),
        ))),
    ));
    WhileExpr {
        id: l.id.clone(),
        name: l.name.clone(),
        prev_var: Spanned::new(LOOP_PREV.to_string(), span),
        index_var: Some(Spanned::new(LOOP_INDEX.to_string(), span)),
        condition: Box::new(condition),
        max_iterations: Some(std::num::NonZeroU32::MAX),
        timeout_ms: ex_opt(&l.timeout_ms),
        body: Box::new(Spanned::new(
            KExpr::Let {
                bindings,
                body: Box::new(body),
            },
            l.body.span,
        )),
    }
}

/// Replace each tail `recur` of a loop body with the value that starts the next iteration.
/// A nested loop's `recur`s are its own, already rewritten when it expanded.
fn rewrite_loop_tails(e: Spanned<KExpr>) -> Spanned<KExpr> {
    let span = e.span;
    let node = match e.node {
        KExpr::If {
            cond,
            then_branch,
            else_branch,
        } => KExpr::If {
            cond,
            then_branch: Box::new(rewrite_loop_tails(*then_branch)),
            else_branch: else_branch.map(|b| Box::new(rewrite_loop_tails(*b))),
        },
        KExpr::Let { bindings, body } => KExpr::Let {
            bindings,
            body: Box::new(rewrite_loop_tails(*body)),
        },
        KExpr::Recur(args) => {
            // When any argument is effectful, hoist arguments in left-to-right order through
            // the last effectful argument so evaluation order matches pure `loop` and the value
            // that starts the next iteration is computed from values only.
            let last_effectful = args.iter().rposition(|a| a.node.is_effectful());
            let mut bindings = Vec::new();
            let args: Vec<Spanned<KExpr>> = args
                .into_iter()
                .enumerate()
                .map(|(i, a)| {
                    if last_effectful.is_none_or(|last| i > last) {
                        return a;
                    }
                    let name = format!("__recur_{i}");
                    let at = a.span;
                    bindings.push(LetBinding {
                        pattern: LetPattern::Ident(Spanned::new(name.clone(), at)),
                        value: a,
                    });
                    Spanned::new(KExpr::Ref(name), at)
                })
                .collect();
            let next = KExpr::Map(vec![(
                Spanned::new(MapKey::Keyword(LOOP_RECUR.to_string()), span),
                Spanned::new(KExpr::Vector(args), span),
            )]);
            if bindings.is_empty() {
                next
            } else {
                KExpr::Let {
                    bindings,
                    body: Box::new(Spanned::new(next, span)),
                }
            }
        }
        other => other,
    };
    Spanned::new(node, span)
}

/// Expand a `let` binding: its value, and the defaults in its pattern.
pub fn expand_binding(b: &LetBinding) -> LetBinding<KExpr> {
    LetBinding {
        pattern: expand_pattern(&b.pattern),
        value: ex(&b.value),
    }
}

/// Expand the default expressions in a `let` pattern.
pub fn expand_pattern(p: &LetPattern) -> LetPattern<KExpr> {
    match p {
        LetPattern::Wildcard => LetPattern::Wildcard,
        LetPattern::Ident(s) => LetPattern::Ident(s.clone()),
        LetPattern::Keys { keys, defaults } => LetPattern::Keys {
            keys: keys.clone(),
            defaults: ex_map(defaults),
        },
        LetPattern::Vector { items, rest } => LetPattern::Vector {
            items: items.iter().map(expand_pattern).collect(),
            rest: rest.as_deref().map(|r| Box::new(expand_pattern(r))),
        },
    }
}

/// The kernel expression as source text. Sugar prints expanded.
pub fn render(e: &KExpr) -> String {
    fn all(items: &[Spanned<KExpr>]) -> String {
        items
            .iter()
            .map(|i| render(&i.node))
            .collect::<Vec<_>>()
            .join(" ")
    }
    fn lit(l: &Lit) -> String {
        match l {
            Lit::Nil => "nil".into(),
            Lit::Bool(b) => b.to_string(),
            Lit::Int(n) => n.to_string(),
            Lit::BigInt(s) => s.clone(),
            Lit::Float(f) => format!("{f:?}"),
            Lit::Str(s) => Value::String(s.clone()).to_string(),
            Lit::Keyword(k) => format!(":{k}"),
        }
    }
    fn pattern(p: &LetPattern<KExpr>) -> String {
        match p {
            LetPattern::Wildcard => "_".into(),
            LetPattern::Ident(s) => s.node.clone(),
            LetPattern::Keys { keys, defaults } => {
                let key_list = keys
                    .iter()
                    .map(|k| k.node.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                if defaults.is_empty() {
                    format!("{{:keys [{key_list}]}}")
                } else {
                    let or_list = defaults
                        .iter()
                        .map(|(k, v)| format!("{k} {}", render(&v.node)))
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("{{:keys [{key_list}] :or {{{or_list}}}}}")
                }
            }
            LetPattern::Vector { items, rest } => {
                let mut parts: Vec<String> = items.iter().map(pattern).collect();
                if let Some(r) = rest {
                    parts.push(format!("& {}", pattern(r)));
                }
                format!("[{}]", parts.join(" "))
            }
        }
    }
    match e {
        KExpr::Lit(l) => lit(l),
        KExpr::Ref(name) => name.clone(),
        KExpr::Vector(items) => format!("[{}]", all(items)),
        KExpr::Set(items) => format!("#{{{}}}", all(items)),
        KExpr::Map(entries) => format!(
            "{{{}}}",
            entries
                .iter()
                .map(|(k, v)| {
                    let key = match &k.node {
                        MapKey::Keyword(k) => format!(":{k}"),
                        MapKey::Str(s) => Value::String(s.clone()).to_string(),
                    };
                    format!("{key} {}", render(&v.node))
                })
                .collect::<Vec<_>>()
                .join(" ")
        ),
        KExpr::Let { bindings, body } => format!(
            "(let [{}] {})",
            bindings
                .iter()
                .map(|b| format!("{} {}", pattern(&b.pattern), render(&b.value.node)))
                .collect::<Vec<_>>()
                .join(" "),
            render(&body.node)
        ),
        KExpr::Loop { bindings, body } => format!(
            "(loop [{}] {})",
            bindings
                .iter()
                .map(|b| format!("{} {}", pattern(&b.pattern), render(&b.value.node)))
                .collect::<Vec<_>>()
                .join(" "),
            render(&body.node)
        ),
        KExpr::If {
            cond,
            then_branch,
            else_branch,
        } => match else_branch {
            Some(el) => format!(
                "(if {} {} {})",
                render(&cond.node),
                render(&then_branch.node),
                render(&el.node)
            ),
            None => format!("(if {} {})", render(&cond.node), render(&then_branch.node)),
        },
        KExpr::Pure {
            op: PureOp::Get,
            args,
        } if matches!(
            args.get(1).map(|a| &a.node),
            Some(KExpr::Lit(Lit::Keyword(_)))
        ) =>
        {
            let mut parts = vec![render(&args[1].node), render(&args[0].node)];
            parts.extend(args[2..].iter().map(|a| render(&a.node)));
            format!("({})", parts.join(" "))
        }
        KExpr::Pure { op, args } if args.is_empty() => format!("({})", op.as_symbol()),
        KExpr::Pure { op, args } => format!("({} {})", op.as_symbol(), all(args)),
        KExpr::Coll {
            op,
            f,
            collection,
            init,
        } => {
            let name = match op {
                CollOp::Filter => "filter",
                CollOp::GroupBy => "group-by",
                CollOp::Mapv { lazy: true } => "map",
                CollOp::Mapv { lazy: false } => "mapv",
                CollOp::MapIndexed { .. } => "map-indexed",
                CollOp::Mapcat => "mapcat",
                CollOp::Some => "some",
                CollOp::Every => "every?",
                CollOp::SortBy => "sort-by",
                CollOp::Reduce { .. } => "reduce",
            };
            let params = f.params.iter().map(|p| p.node.as_str()).collect::<Vec<_>>();
            let callback = format!("(fn [{}] {})", params.join(" "), render(&f.body.node));
            match init {
                Some(i) => format!(
                    "({name} {callback} {} {})",
                    render(&i.node),
                    render(&collection.node)
                ),
                None => format!("({name} {callback} {})", render(&collection.node)),
            }
        }
        KExpr::Recur(args) => format!("(recur {})", all(args)),
        KExpr::Helper { name, args, .. } if args.is_empty() => format!("({name})"),
        KExpr::Helper { name, args, .. } => format!("({name} {})", all(args)),
        other => format!(
            "({})",
            crate::pure_ir::kernel_form_name(other).unwrap_or("step")
        ),
    }
}

// ============================================================================
// Futures
// ============================================================================
//
// A group of `(future ...)` bindings parses to one `__futures_<offset>` binding over the
// parallel step, and `@a` to a read of branch `a` of it. The kernel gives the group
// its behaviour:
//
// - Work overlaps. The bindings after the group, up to the first that derefs one of its
//   futures, run alongside the futures: they become one more branch of the parallel step
//   (`__runtara_main`), and their names are bound again from its result after it.
// - A future's failure surfaces at `@`. Each future runs inside a `try` that keeps its
//   error as its value (`{:__runtara_future_error err}`); right before each expression that
//   derefs it, a check raises that error again with `fail`, so a `try`
//   around the deref catches it, and a future never dereferenced fails nothing. The check
//   stands where a step can: in a `let`, an `if`'s branch, a `try`, a future, a loop or a
//   split body. A deref inside a call's argument is checked before the call; one under a
//   condition there is refused at parse (`future_read_under_a_condition`).

/// Where a future is read under a condition inside an expression whose value is computed
/// at once (a call's argument, a map, a step's input): the check that raises a failed
/// future's error cannot stand under that condition there, and before it would raise the
/// error even when the other branch is taken and the future is never read. Such a program
/// is refused.
pub fn future_read_under_a_condition(e: &Spanned<KExpr>) -> Option<Span> {
    fn is_read(e: &KExpr) -> bool {
        matches!(
            e,
            KExpr::Pure {
                op: PureOp::Deref,
                ..
            }
        )
    }
    fn first_read(e: &Spanned<KExpr>) -> Option<Span> {
        if is_read(&e.node) {
            return Some(e.span);
        }
        e.node.children().into_iter().find_map(first_read)
    }
    // A read under an `if`'s branch anywhere inside `e`.
    fn conditional_read(e: &Spanned<KExpr>) -> Option<Span> {
        if let KExpr::If {
            cond,
            then_branch,
            else_branch,
        } = &e.node
        {
            return conditional_read(cond)
                .or_else(|| first_read(then_branch))
                .or_else(|| else_branch.as_deref().and_then(first_read));
        }
        e.node.children().into_iter().find_map(conditional_read)
    }
    // `e` in a place a step can stand: as `with_checks` walks it.
    fn statement(e: &Spanned<KExpr>) -> Option<Span> {
        match &e.node {
            KExpr::Let { bindings, body } | KExpr::Loop { bindings, body } => bindings
                .iter()
                .find_map(|b| {
                    statement(&b.value)
                        .or_else(|| b.pattern.default_exprs().into_iter().find_map(statement))
                })
                .or_else(|| statement(body)),
            KExpr::Helper { inlined, .. } => statement(inlined),
            KExpr::If {
                cond,
                then_branch,
                else_branch,
            } => conditional_read(cond)
                .or_else(|| statement(then_branch))
                .or_else(|| else_branch.as_deref().and_then(statement)),
            KExpr::Control(Control::Try { body, handler, .. }) => {
                statement(body).or_else(|| statement(handler))
            }
            KExpr::Control(Control::Parallel(branches)) => {
                branches.iter().find_map(|b| statement(&b.value))
            }
            KExpr::Control(Control::While(w)) => conditional_read(&w.condition)
                .or_else(|| w.timeout_ms.as_deref().and_then(conditional_read))
                .or_else(|| statement(&w.body)),
            KExpr::Control(Control::Split(sp)) => conditional_read(&sp.collection)
                .or_else(|| sp.timeout_ms.as_deref().and_then(conditional_read))
                .or_else(|| statement(&sp.body)),
            _ => conditional_read(e),
        }
    }
    statement(e)
}

/// The key a failed future's value holds its error under.
pub const FUTURE_ERROR_KEY: &str = "__runtara_future_error";
pub const MAIN_BRANCH: &str = "__runtara_main";
const FUTURE_ERROR_VAR: &str = "__runtara_future_err";

/// The group's name, when `b` binds a futures group.
fn futures_group(b: &LetBinding<KExpr>) -> Option<&str> {
    let name = b.pattern.single_name()?;
    (name.starts_with(crate::parse::FUTURES_PREFIX)
        && matches!(b.value.node, KExpr::Control(Control::Parallel(_))))
    .then_some(name)
}

/// The future of group `group` that `e` derefs, if `e` is a deref of one.
fn deref_of<'a>(e: &'a KExpr, group: &str) -> Option<&'a str> {
    let KExpr::Pure {
        op: PureOp::Deref,
        args,
    } = e
    else {
        return None;
    };
    let [read] = args.as_slice() else { return None };
    let KExpr::Pure {
        op: PureOp::Get,
        args,
    } = &read.node
    else {
        return None;
    };
    match args.as_slice() {
        [target, key] => match (&target.node, &key.node) {
            (KExpr::Ref(root), KExpr::Lit(Lit::Keyword(name))) if root == group => {
                Some(name.as_str())
            }
            _ => None,
        },
        _ => None,
    }
}

/// Every future of `group` dereferenced anywhere in `e`.
fn all_derefs(e: &KExpr, group: &str, out: &mut std::collections::BTreeSet<String>) {
    if let Some(name) = deref_of(e, group) {
        out.insert(name.to_string());
    }
    for c in e.children() {
        all_derefs(&c.node, group, out);
    }
}

fn derefs(e: &KExpr, group: &str) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    all_derefs(e, group, &mut out);
    out
}

/// The futures `e` derefs that are not inside a part [`with_checks`] checks on its own.
fn direct_derefs(e: &KExpr, group: &str) -> std::collections::BTreeSet<String> {
    match e {
        KExpr::Let { .. }
        | KExpr::Loop { .. }
        | KExpr::Control(Control::Try { .. })
        | KExpr::Control(Control::Parallel(_)) => Default::default(),
        KExpr::Helper { inlined, .. } => direct_derefs(&inlined.node, group),
        KExpr::If { cond, .. } => derefs(&cond.node, group),
        KExpr::Control(Control::While(w)) => {
            let mut out = derefs(&w.condition.node, group);
            if let Some(t) = &w.timeout_ms {
                out.extend(derefs(&t.node, group));
            }
            out
        }
        KExpr::Control(Control::Split(sp)) => {
            let mut out = derefs(&sp.collection.node, group);
            if let Some(t) = &sp.timeout_ms {
                out.extend(derefs(&t.node, group));
            }
            out
        }
        other => derefs(other, group),
    }
}

/// `(if (and (map? f) (contains? f :__runtara_future_error)) (re-raise its error))` for
/// future `name` of `group`.
fn future_check(group: &str, name: &str, span: Span) -> LetBinding<KExpr> {
    let sp = |e: KExpr| Spanned::new(e, span);
    let read = || {
        sp(KExpr::Pure {
            op: PureOp::Get,
            args: vec![
                sp(KExpr::Ref(group.to_string())),
                sp(KExpr::Lit(Lit::Keyword(name.to_string()))),
            ],
        })
    };
    let error_key = || sp(KExpr::Lit(Lit::Keyword(FUTURE_ERROR_KEY.to_string())));
    let failed = KExpr::If {
        cond: Box::new(sp(KExpr::Pure {
            op: PureOp::MapPred,
            args: vec![read()],
        })),
        then_branch: Box::new(sp(KExpr::Pure {
            op: PureOp::Contains,
            args: vec![read(), error_key()],
        })),
        else_branch: Some(Box::new(sp(KExpr::Lit(Lit::Bool(false))))),
    };
    // The future's error, raised again where the future is read.
    let rethrow = KExpr::Pure {
        op: PureOp::Fail,
        args: vec![sp(KExpr::Pure {
            op: PureOp::Get,
            args: vec![read(), error_key()],
        })],
    };
    LetBinding {
        pattern: LetPattern::Wildcard,
        value: sp(KExpr::If {
            cond: Box::new(sp(failed)),
            then_branch: Box::new(sp(rethrow)),
            else_branch: None,
        }),
    }
}

fn check_bindings(
    group: &str,
    need: &std::collections::BTreeSet<String>,
    span: Span,
) -> Vec<LetBinding<KExpr>> {
    need.iter().map(|f| future_check(group, f, span)).collect()
}

fn with_checks_pattern(
    pattern: LetPattern<KExpr>,
    group: &str,
    checked: &std::collections::BTreeSet<String>,
) -> LetPattern<KExpr> {
    match pattern {
        LetPattern::Wildcard | LetPattern::Ident(_) => pattern,
        LetPattern::Keys { keys, defaults } => LetPattern::Keys {
            keys,
            defaults: defaults
                .into_iter()
                .map(|(k, v)| (k, with_checks(v, group, checked)))
                .collect(),
        },
        LetPattern::Vector { items, rest } => LetPattern::Vector {
            items: items
                .into_iter()
                .map(|p| with_checks_pattern(p, group, checked))
                .collect(),
            rest: rest.map(|r| Box::new(with_checks_pattern(*r, group, checked))),
        },
    }
}

/// `e` with a check before every expression that derefs a future of `group` not yet in
/// `checked`.
fn with_checks(
    e: Spanned<KExpr>,
    group: &str,
    checked: &std::collections::BTreeSet<String>,
) -> Spanned<KExpr> {
    let span = e.span;
    let need: std::collections::BTreeSet<String> = direct_derefs(&e.node, group)
        .difference(checked)
        .cloned()
        .collect();
    let mut inner = checked.clone();
    inner.extend(need.iter().cloned());
    let node = match e.node {
        KExpr::Let { bindings, body } => {
            let mut out = Vec::new();
            let mut seen = inner.clone();
            for b in bindings {
                let here = direct_derefs(&b.value.node, group);
                let fresh: std::collections::BTreeSet<String> =
                    here.difference(&seen).cloned().collect();
                out.extend(check_bindings(group, &fresh, b.value.span));
                seen.extend(fresh);
                let pattern = with_checks_pattern(b.pattern, group, &seen);
                out.push(LetBinding {
                    pattern,
                    value: with_checks(b.value, group, &seen),
                });
            }
            KExpr::Let {
                bindings: out,
                body: Box::new(with_checks(*body, group, &seen)),
            }
        }
        KExpr::Loop { bindings, body } => {
            let mut out = Vec::new();
            let mut seen = inner.clone();
            for b in bindings {
                let here = direct_derefs(&b.value.node, group);
                let value = with_checks(b.value, group, &seen);
                seen.extend(here);
                let pattern = with_checks_pattern(b.pattern, group, &seen);
                out.push(LetBinding { pattern, value });
            }
            KExpr::Loop {
                bindings: out,
                body: Box::new(with_checks(*body, group, &seen)),
            }
        }
        KExpr::Helper {
            name,
            args,
            inlined,
        } => KExpr::Helper {
            name,
            args,
            inlined: Box::new(with_checks(*inlined, group, &inner)),
        },
        KExpr::If {
            cond,
            then_branch,
            else_branch,
        } => KExpr::If {
            cond,
            then_branch: Box::new(with_checks(*then_branch, group, &inner)),
            else_branch: else_branch.map(|b| Box::new(with_checks(*b, group, &inner))),
        },
        KExpr::Control(Control::Try {
            body,
            error_var,
            handler,
        }) => KExpr::Control(Control::Try {
            body: Box::new(with_checks(*body, group, &inner)),
            error_var,
            handler: Box::new(with_checks(*handler, group, &inner)),
        }),
        KExpr::Control(Control::Parallel(branches)) => KExpr::Control(Control::Parallel(
            branches
                .into_iter()
                .map(|b| ParallelBinding {
                    name: b.name,
                    value: with_checks(b.value, group, &inner),
                })
                .collect(),
        )),
        KExpr::Control(Control::While(mut w)) => {
            w.body = Box::new(with_checks(*w.body, group, &inner));
            KExpr::Control(Control::While(w))
        }
        KExpr::Control(Control::Split(mut sp)) => {
            sp.body = Box::new(with_checks(*sp.body, group, &inner));
            KExpr::Control(Control::Split(sp))
        }
        other => other,
    };
    let node = Spanned::new(node, span);
    if need.is_empty() {
        return node;
    }
    Spanned::new(
        KExpr::Let {
            bindings: check_bindings(group, &need, span),
            body: Box::new(node),
        },
        span,
    )
}

/// A future's value: its body, or its error kept as `{:__runtara_future_error err}`.
fn keep_failure(value: Spanned<KExpr>) -> Spanned<KExpr> {
    let span = value.span;
    Spanned::new(
        KExpr::Control(Control::Try {
            body: Box::new(value),
            error_var: Spanned::new(FUTURE_ERROR_VAR.to_string(), span),
            handler: Box::new(Spanned::new(
                KExpr::Map(vec![(
                    Spanned::new(MapKey::Keyword(FUTURE_ERROR_KEY.to_string()), span),
                    Spanned::new(KExpr::Ref(FUTURE_ERROR_VAR.to_string()), span),
                )]),
                span,
            )),
        }),
        span,
    )
}

/// A `let` with the futures groups among its bindings given their behaviour (see above).
fn futures_let(mut bindings: Vec<LetBinding<KExpr>>, body: Spanned<KExpr>, span: Span) -> KExpr {
    let Some(at) = bindings.iter().position(|b| futures_group(b).is_some()) else {
        return KExpr::Let {
            bindings,
            body: Box::new(body),
        };
    };
    let mut tail = bindings.split_off(at + 1);
    let mut group = bindings.pop().expect("the group");
    let name = futures_group(&group).expect("a group").to_string();
    let KExpr::Control(Control::Parallel(branches)) = &mut group.value.node else {
        unreachable!("a futures group")
    };

    for b in branches.iter_mut() {
        let mut value = std::mem::replace(&mut b.value, Spanned::new(KExpr::Lit(Lit::Nil), span));
        // A future that is one step is named by its branch, as the branch would name it.
        if let Some(id @ None) = value.node.id_mut() {
            *id = Some(b.name.node.clone());
        }
        b.value = keep_failure(value);
    }

    // The bindings that run alongside the futures: up to the first that derefs one of them,
    // or that starts another group.
    let reads = |b: &LetBinding<KExpr>| {
        !derefs(&b.value.node, &name).is_empty()
            || b.pattern
                .default_exprs()
                .iter()
                .any(|d| !derefs(&d.node, &name).is_empty())
    };
    let ends = tail
        .iter()
        .position(|b| reads(b) || futures_group(b).is_some())
        .unwrap_or(tail.len());
    let segment: Vec<LetBinding<KExpr>> = tail.drain(..ends).collect();
    let mut after = Vec::new();
    if segment.iter().any(|b| b.value.node.is_effectful()) {
        let mut names: Vec<String> = Vec::new();
        for b in &segment {
            for n in b.pattern.bound_names() {
                names.retain(|m| m != n);
                names.push(n.to_string());
            }
        }
        let results = KExpr::Map(
            names
                .iter()
                .map(|n| {
                    (
                        Spanned::new(MapKey::Keyword(n.clone()), span),
                        Spanned::new(KExpr::Ref(n.clone()), span),
                    )
                })
                .collect(),
        );
        branches.push(ParallelBinding {
            name: Spanned::new(MAIN_BRANCH.to_string(), span),
            value: Spanned::new(
                KExpr::Let {
                    bindings: segment,
                    body: Box::new(Spanned::new(results, span)),
                },
                span,
            ),
        });
        for n in names {
            after.push(LetBinding {
                pattern: LetPattern::Ident(Spanned::new(n.clone(), span)),
                value: Spanned::new(
                    KExpr::Pure {
                        op: PureOp::Get,
                        args: vec![
                            Spanned::new(
                                KExpr::Pure {
                                    op: PureOp::Get,
                                    args: vec![
                                        Spanned::new(KExpr::Ref(name.clone()), span),
                                        Spanned::new(
                                            KExpr::Lit(Lit::Keyword(MAIN_BRANCH.to_string())),
                                            span,
                                        ),
                                    ],
                                },
                                span,
                            ),
                            Spanned::new(KExpr::Lit(Lit::Keyword(n)), span),
                        ],
                    },
                    span,
                ),
            });
        }
    } else {
        after = segment;
    }

    // What follows the group, with later groups handled in turn, then checked.
    let rest = Spanned::new(futures_let(tail, body, span), span);
    let rest = with_checks(rest, &name, &Default::default());
    bindings.push(group);
    bindings.extend(after);
    KExpr::Let {
        bindings,
        body: Box::new(rest),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse_expr;

    fn k(src: &str) -> KExpr {
        expand(&parse_expr(src).unwrap_or_else(|d| panic!("{src}: {d}"))).node
    }

    #[test]
    fn render_prints_source() {
        assert_eq!(render(&k("(str \"a\" (:b data))")), "(str \"a\" (:b data))");
        assert_eq!(
            render(&k("(cond (:a data) 1 :else 2)")),
            "(if (:a data) 1 2)"
        );
    }

    #[test]
    fn try_handler_is_the_cond_it_was_written_as() {
        let e = expand(
            &crate::parse::parse_workflow(
                "(ns workflow.t (:require [runtara.core :as wf]))\n(defn run [data]\n  (try (fn [] (wf/delay 1)) (fn [err] (cond (= (:code err) \"X\") 1))))",
            )
            .expect("parses")
            .body,
        );
        let KExpr::Control(Control::Try { handler, .. }) = e.node else {
            panic!("{:?}", e.node)
        };
        let KExpr::If { else_branch, .. } = handler.node else {
            panic!()
        };
        assert!(else_branch.is_none(), "no arm matching gives nil");
    }

    #[test]
    fn literals_and_references() {
        assert_eq!(k("nil"), KExpr::Lit(Lit::Nil));
        assert_eq!(k(":a"), KExpr::Lit(Lit::Keyword("a".into())));
        assert!(matches!(k("data"), KExpr::Ref(p) if p == "data"));
    }

    #[test]
    fn keyword_lookup_is_get() {
        let KExpr::Pure { op, args } = k("(:a data 0)") else {
            panic!()
        };
        assert_eq!(op, PureOp::Get);
        assert_eq!(args.len(), 3);
        assert_eq!(args[1].node, KExpr::Lit(Lit::Keyword("a".into())));
    }

    #[test]
    fn cond_is_nested_if() {
        let KExpr::If {
            then_branch,
            else_branch,
            ..
        } = k("(cond (:a data) 1 (:b data) 2 :else 3)")
        else {
            panic!()
        };
        assert_eq!(then_branch.node, KExpr::Lit(Lit::Int(1)));
        let Some(KExpr::If {
            then_branch,
            else_branch,
            ..
        }) = else_branch.map(|e| e.node)
        else {
            panic!()
        };
        assert_eq!(then_branch.node, KExpr::Lit(Lit::Int(2)));
        assert_eq!(else_branch.map(|e| e.node), Some(KExpr::Lit(Lit::Int(3))));
    }

    #[test]
    fn cond_without_default_ends_in_no_else() {
        let KExpr::If { else_branch, .. } = k("(cond (:a data) 1)") else {
            panic!()
        };
        assert!(else_branch.is_none());
    }

    #[test]
    fn case_on_a_pure_value_tests_it_directly() {
        let KExpr::If { cond, .. } = k("(case (:k data) :a 1 2)") else {
            panic!()
        };
        let KExpr::Pure { op, args } = cond.node else {
            panic!()
        };
        assert_eq!(op, PureOp::Eq);
        assert!(matches!(
            args[0].node,
            KExpr::Pure {
                op: PureOp::Get,
                ..
            }
        ));
        assert_eq!(args[1].node, KExpr::Lit(Lit::Keyword("a".into())));
    }

    #[test]
    fn do_is_let_with_wildcards() {
        let KExpr::Let { bindings, body } = k("(do 1 2 3)") else {
            panic!()
        };
        assert_eq!(bindings.len(), 2);
        assert!(bindings.iter().all(|b| b.pattern == LetPattern::Wildcard));
        assert_eq!(body.node, KExpr::Lit(Lit::Int(3)));
        assert_eq!(k("(do 7)"), KExpr::Lit(Lit::Int(7)));
    }

    #[test]
    fn collection_ops_take_a_lambda() {
        let KExpr::Coll { op, f, .. } = k("(filter (fn [x] (:ok x)) (:items data))") else {
            panic!()
        };
        assert_eq!(op, CollOp::Filter);
        assert_eq!(f.params.len(), 1);
        assert_eq!(f.params[0].node, "x");
        let KExpr::Coll { op, f, init, .. } = k("(reduce (fn [acc x] (+ acc x)) 0 [1 2])") else {
            panic!()
        };
        assert!(matches!(op, CollOp::Reduce { .. }));
        assert_eq!(
            f.params.iter().map(|p| p.node.as_str()).collect::<Vec<_>>(),
            ["acc", "x"]
        );
        assert!(init.is_some());
    }

    #[test]
    fn render_includes_or_defaults_in_keys_pattern() {
        let rendered = render(&k("(let [{:keys [a b] :or {b 42}} data] (+ a b))"));
        assert!(rendered.contains(":or {b 42}"), "{rendered}");
    }
}
