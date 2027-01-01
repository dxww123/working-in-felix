//! Native in-loop higher-order & Boolean superposition rules (0-TCB kernel-reconstructible).
//!
//! Inspired by Vampire-HO (`BoolSimp`, `BoolEqToDiseq`, `LeibnizEqualityElimination`,
//! `PositiveExtensionality`, `NegativeExtensionality`, `FlexFlexSimplify`, `ImitateProject`,
//! `PrimitiveInstantiation`) and Zipperposition (`elim_pred_var`, `remove_ff_constraints`):
//! - `bool_eq_simplify` / `is_bool_tautology`: strictly simplify `p = ⊤`, `p = ⊥`, `p ≠ ⊤`,
//!   `p ≠ ⊥`, delete `¬PropTrue(⊤)` / `PropTrue(⊥)`, and drop derived Boolean tautologies
//!   (while preserving the 3 canonical `InputSource::FoolAxiom` unit axioms!).
//! - `bool_eq_expand_inferences`: expand selected `p =_Prop q` and `p ≠_Prop q` into
//!   first-class `±PropTrue` resolution clauses (`BoolEqToDiseq`).
//! - `pure_pred_var_elim`: eliminate unipolar predicate variables `P : τ₁ → ... → τₙ → Prop`
//!   (and bare Boolean variables `X : Prop`) by instantiating `P := λz̄. ⊥` or `λz̄. ⊤`.
//! - `flex_flex_simplify`: delete negative flex-flex disequalities `F @ s̄ ≠ G @ t̄` whose
//!   head variables occur nowhere else, via `λz̄. default(cod)`.
//! - `leibniz_elim_inferences`: standard (`P := λz̄. sₖ = zₖ`) and dual (`P := λz̄. sₖ ≠ zₖ`)
//!   Leibniz equality elimination for 1- and 2-argument bipolar predicate variables.
//! - `pos_ext_inferences`, `seed_pos_pred_ext`, `neg_ext_inferences`: in-loop Positive &
//!   Negative Functional/Predicate Extensionality with zero input extensionality axioms!
//! - `imitate_project_inferences`: K-combinator & projection pre-unification on selected
//!   negative flex-rigid equalities `F @ s̄ ≠ r ∨ C`.
//! - `prim_inst_inferences`: pragmatic 0-parameter primitive instantiation on selected
//!   flex-headed predicate literals (including shielded `P` occurring inside `H(P)`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::calculus::{
    BoolHoistKind, ClauseArena, FoClause, HoBetaSubstData, HoLitAction, LeibnizElimData,
    LeibnizKind, StepOrigin,
};
use super::cnf::InputSource;
use super::term::{
    term_sort, BoolOpShape, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, FoolSyms, HoMeta,
    PredCtxTarget, SymId, VarId,
};
use super::unify::unify;

#[inline]
fn is_bool_const(t: &FoTerm, sym: SymId) -> bool {
    matches!(t, FoTerm::App(f, a) if *f == sym && a.is_empty())
}

/// True iff `clause` contains a Boolean tautology literal (`PropTrue(⊤)`, `¬PropTrue(⊥)`,
/// or `⊤ ≠ ⊥` / `⊥ ≠ ⊤`), EXEMPTING the 3 canonical `InputSource::FoolAxiom` unit clauses
/// so bare `PropTrue(X)` resolution remains refutationally complete.
#[inline]
pub(super) fn is_bool_tautology(clause: &FoClause, fool: Option<FoolSyms>) -> bool {
    let Some(fs) = fool else {
        return false;
    };
    if matches!(
        clause.origin,
        StepOrigin::Input(ref m) if matches!(m.source, InputSource::FoolAxiom(_))
    ) {
        return false;
    }
    for lit in &clause.lits {
        match &lit.atom {
            FoAtom::Pred(p, args) if *p == fs.prop_true && args.len() == 1 => {
                if lit.positive && is_bool_const(&args[0], fs.top_sym) {
                    return true;
                }
                if !lit.positive && is_bool_const(&args[0], fs.bot_sym) {
                    return true;
                }
            }
            FoAtom::Eq(l, r) if !lit.positive => {
                if (is_bool_const(l, fs.top_sym) && is_bool_const(r, fs.bot_sym))
                    || (is_bool_const(l, fs.bot_sym) && is_bool_const(r, fs.top_sym))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

struct BoolSimpAction {
    lit_idx: usize,
    replacement: Option<FoLit>,
    const_is_top: bool,
    const_on_left: bool,
}

fn classify_bool_simp(lit_idx: usize, lit: &FoLit, fs: FoolSyms) -> Option<BoolSimpAction> {
    match &lit.atom {
        FoAtom::Pred(p, args) if *p == fs.prop_true && args.len() == 1 => {
            if !lit.positive && is_bool_const(&args[0], fs.top_sym) {
                return Some(BoolSimpAction {
                    lit_idx,
                    replacement: None,
                    const_is_top: true,
                    const_on_left: false,
                });
            }
            if lit.positive && is_bool_const(&args[0], fs.bot_sym) {
                return Some(BoolSimpAction {
                    lit_idx,
                    replacement: None,
                    const_is_top: false,
                    const_on_left: false,
                });
            }
            None
        }
        FoAtom::Eq(l, r) => {
            let l_top = is_bool_const(l, fs.top_sym);
            let r_top = is_bool_const(r, fs.top_sym);
            let l_bot = is_bool_const(l, fs.bot_sym);
            let r_bot = is_bool_const(r, fs.bot_sym);
            if !l_top && !r_top && !l_bot && !r_bot {
                return None;
            }
            if (l_top || l_bot) && (r_top || r_bot) {
                let same_const = (l_top && r_top) || (l_bot && r_bot);
                return (lit.positive != same_const).then_some(BoolSimpAction {
                    lit_idx,
                    replacement: None,
                    const_is_top: r_top || l_top,
                    const_on_left: l_top || l_bot,
                });
            }
            let (other, const_is_top, const_on_left) = if r_top {
                (l, true, false)
            } else if l_top {
                (r, true, true)
            } else if r_bot {
                (l, false, false)
            } else {
                (r, false, true)
            };
            let new_pos = if const_is_top {
                lit.positive
            } else {
                !lit.positive
            };
            Some(BoolSimpAction {
                lit_idx,
                replacement: Some(FoLit {
                    positive: new_pos,
                    atom: FoAtom::pred(fs.prop_true, [other.clone()]),
                }),
                const_is_top,
                const_on_left,
            })
        }
        _ => None,
    }
}

/// Strictly simplifying in-loop Boolean equality normalization (`BoolSimp`).
pub(super) fn bool_eq_simplify(
    mut cid: ClauseId,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
) -> ClauseId {
    let Some(fs) = fool else {
        return cid;
    };
    loop {
        let found = {
            let cl = arena.get(cid);
            if matches!(
                cl.origin,
                StepOrigin::Input(ref m) if matches!(m.source, InputSource::FoolAxiom(_))
            ) || matches!(cl.origin, StepOrigin::BoolUnitToEq { .. })
            {
                return cid;
            }
            cl.lits
                .iter()
                .enumerate()
                .find_map(|(idx, lit)| {
                    classify_bool_simp(idx, lit, fs).map(|act| (act, cl.age, cl.deriv_dist))
                })
        };
        let Some((act, age, dist)) = found else {
            break;
        };
        let mut lits = arena.get(cid).lits.clone();
        let deleted = if let Some(nl) = act.replacement {
            lits[act.lit_idx] = nl;
            false
        } else {
            lits.remove(act.lit_idx);
            true
        };
        cid = arena.alloc(
            lits,
            StepOrigin::BoolEqSimp {
                parent: cid,
                lit_idx: act.lit_idx,
                deleted,
                const_is_top: act.const_is_top,
                const_on_left: act.const_on_left,
            },
            age,
            dist,
        );
    }
    cid
}

/// Helper: true iff `cand` is `Not(target)` via a registered `BoolOpShape::Not`.
#[inline]
fn is_bool_not_of(cand: &FoTerm, target: &FoTerm, ho: &HoMeta) -> bool {
    let FoTerm::App(sym, args) = cand else {
        return false;
    };
    matches!(
        ho.bool_ops.get(sym),
        Some(BoolOpShape::Not { arg }) if args.get(*arg) == Some(target)
    )
}

/// Evaluate one strictly simplifying green Boolean redex (`Not(⊤/⊥)`, `Not(Not(x))`,
/// `And/Or/Imp` with `⊤/⊥`/idempotence/complement, `Eq(x, x) -> ⊤`, `NotEq(x, x) -> ⊥`,
/// `Eq_Prop(x, ⊤) -> x`, `Eq_Prop(⊤, ⊥) -> ⊥`, `NotEq_Prop(⊤, ⊥) -> ⊤`).
fn eval_bool_narrow(term: &FoTerm, fs: FoolSyms, ho: &HoMeta) -> Option<FoTerm> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    let &shape = ho.bool_ops.get(sym)?;
    let top = || FoTerm::constant(fs.top_sym);
    let bot = || FoTerm::constant(fs.bot_sym);
    match shape {
        BoolOpShape::Const(b) => Some(if b { top() } else { bot() }),
        BoolOpShape::Identity { arg } => args.get(arg).cloned(),
        BoolOpShape::Not { arg } => {
            let a = args.get(arg)?;
            if is_bool_const(a, fs.top_sym) {
                Some(bot())
            } else if is_bool_const(a, fs.bot_sym) {
                Some(top())
            } else if let FoTerm::App(in_sym, in_args) = a {
                if let Some(&BoolOpShape::Not { arg: in_arg }) = ho.bool_ops.get(in_sym) {
                    in_args.get(in_arg).cloned()
                } else {
                    None
                }
            } else {
                None
            }
        }
        BoolOpShape::And { lhs, rhs } => {
            let a = args.get(lhs)?;
            let b = args.get(rhs)?;
            if is_bool_const(a, fs.bot_sym) || is_bool_const(b, fs.bot_sym) {
                Some(bot())
            } else if is_bool_const(a, fs.top_sym) {
                Some(b.clone())
            } else if is_bool_const(b, fs.top_sym) || a == b {
                Some(a.clone())
            } else if is_bool_not_of(a, b, ho) || is_bool_not_of(b, a, ho) {
                Some(bot())
            } else {
                None
            }
        }
        BoolOpShape::Or { lhs, rhs } => {
            let a = args.get(lhs)?;
            let b = args.get(rhs)?;
            if is_bool_const(a, fs.top_sym) || is_bool_const(b, fs.top_sym) {
                Some(top())
            } else if is_bool_const(a, fs.bot_sym) {
                Some(b.clone())
            } else if is_bool_const(b, fs.bot_sym) || a == b {
                Some(a.clone())
            } else if is_bool_not_of(a, b, ho) || is_bool_not_of(b, a, ho) {
                Some(top())
            } else {
                None
            }
        }
        BoolOpShape::Imp { lhs, rhs } => {
            let a = args.get(lhs)?;
            let b = args.get(rhs)?;
            if is_bool_const(a, fs.bot_sym) || is_bool_const(b, fs.top_sym) || a == b {
                Some(top())
            } else if is_bool_const(a, fs.top_sym) {
                Some(b.clone())
            } else {
                None
            }
        }
        BoolOpShape::Eq { arg_sort, lhs, rhs } => {
            let a = args.get(lhs)?;
            let b = args.get(rhs)?;
            if a == b {
                Some(top())
            } else if arg_sort == fs.prop_sort {
                if is_bool_const(a, fs.top_sym) {
                    Some(b.clone())
                } else if is_bool_const(b, fs.top_sym) {
                    Some(a.clone())
                } else {
                    None
                }
            } else {
                None
            }
        }
        BoolOpShape::NotEq { arg_sort, lhs, rhs } => {
            let a = args.get(lhs)?;
            let b = args.get(rhs)?;
            if a == b {
                Some(bot())
            } else if arg_sort == fs.prop_sort
                && ((is_bool_const(a, fs.top_sym) && is_bool_const(b, fs.bot_sym))
                    || (is_bool_const(a, fs.bot_sym) && is_bool_const(b, fs.top_sym)))
            {
                Some(top())
            } else {
                None
            }
        }
    }
}

fn find_bool_narrow_in_term(
    term: &FoTerm,
    fs: FoolSyms,
    ho: &HoMeta,
    path: &mut Vec<usize>,
) -> Option<FoTerm> {
    if let Some(rep) = eval_bool_narrow(term, fs, ho) {
        return Some(rep);
    }
    if let FoTerm::App(_, args) = term {
        for (i, a) in args.iter().enumerate() {
            path.push(i);
            if let Some(rep) = find_bool_narrow_in_term(a, fs, ho, path) {
                return Some(rep);
            }
            path.pop();
        }
    }
    None
}

/// Strictly simplifying in-loop Boolean redex narrowing (`BoolNarrowSimplify`) and 1-to-1
/// top-level `±PropTrue(Not/Eq/NotEq)` normalization. Zero overhead when `ho.bool_ops` is empty.
pub(super) fn bool_narrow_simplify(
    mut cid: ClauseId,
    fool: FoolSyms,
    ho: &HoMeta,
    arena: &mut ClauseArena,
) -> ClauseId {
    if ho.bool_ops.is_empty() {
        return cid;
    }
    for _ in 0..16 {
        let top_hit = {
            let cl = arena.get(cid);
            if matches!(
                cl.origin,
                StepOrigin::Input(ref m) if matches!(m.source, InputSource::FoolAxiom(_))
            ) {
                return cid;
            }
            let mut found = None;
            for (idx, lit) in cl.lits.iter().enumerate() {
                let FoAtom::Pred(p, args) = &lit.atom else {
                    continue;
                };
                if *p != fool.prop_true || args.len() != 1 {
                    continue;
                }
                let FoTerm::App(op_sym, op_args) = &args[0] else {
                    continue;
                };
                match ho.bool_ops.get(op_sym) {
                    Some(&BoolOpShape::Not { arg }) if arg < op_args.len() => {
                        found = Some((
                            idx,
                            FoLit {
                                positive: !lit.positive,
                                atom: FoAtom::pred(fool.prop_true, [op_args[arg].clone()]),
                            },
                            cl.age,
                            cl.deriv_dist,
                        ));
                        break;
                    }
                    Some(&BoolOpShape::Eq { lhs, rhs, .. })
                        if lhs < op_args.len() && rhs < op_args.len() =>
                    {
                        found = Some((
                            idx,
                            FoLit {
                                positive: lit.positive,
                                atom: FoAtom::Eq(op_args[lhs].clone(), op_args[rhs].clone()),
                            },
                            cl.age,
                            cl.deriv_dist,
                        ));
                        break;
                    }
                    Some(&BoolOpShape::NotEq { lhs, rhs, .. })
                        if lhs < op_args.len() && rhs < op_args.len() =>
                    {
                        found = Some((
                            idx,
                            FoLit {
                                positive: !lit.positive,
                                atom: FoAtom::Eq(op_args[lhs].clone(), op_args[rhs].clone()),
                            },
                            cl.age,
                            cl.deriv_dist,
                        ));
                        break;
                    }
                    _ => {}
                }
            }
            found
        };
        if let Some((lit_idx, new_lit, age, dist)) = top_hit {
            let mut lits = arena.get(cid).lits.clone();
            lits[lit_idx] = new_lit;
            cid = arena.alloc(
                lits,
                StepOrigin::BoolPropExpand {
                    parent: cid,
                    lit_idx,
                    branch: 0,
                },
                age,
                dist,
            );
            continue;
        }

        let sub_hit = {
            let cl = arena.get(cid);
            let mut found = None;
            let mut path = Vec::new();
            'lit_loop: for (lit_idx, lit) in cl.lits.iter().enumerate() {
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for (arg_index, a) in args.iter().enumerate() {
                            path.clear();
                            if let Some(rep) = find_bool_narrow_in_term(a, fool, ho, &mut path) {
                                found = Some((
                                    lit_idx,
                                    arg_index,
                                    path.clone(),
                                    rep,
                                    cl.age,
                                    cl.deriv_dist,
                                ));
                                break 'lit_loop;
                            }
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        for (arg_index, side) in [l, r].into_iter().enumerate() {
                            path.clear();
                            if let Some(rep) = find_bool_narrow_in_term(side, fool, ho, &mut path) {
                                found = Some((
                                    lit_idx,
                                    arg_index,
                                    path.clone(),
                                    rep,
                                    cl.age,
                                    cl.deriv_dist,
                                ));
                                break 'lit_loop;
                            }
                        }
                    }
                }
            }
            found
        };
        let Some((lit_idx, arg_index, path, rep, age, dist)) = sub_hit else {
            break;
        };
        let mut lits = arena.get(cid).lits.clone();
        let Some(new_atom) = lits[lit_idx].atom.replace_at(arg_index, &path, &rep) else {
            break;
        };
        lits[lit_idx].atom = new_atom;
        cid = arena.alloc(
            lits,
            StepOrigin::BoolNarrow {
                parent: cid,
                lit_idx,
                arg_index,
                path,
                subst: FoSubst::new(),
            },
            age,
            dist,
        );
    }
    cid
}

/// Top-level Boolean connective expansion on selected `±PropTrue(And/Or/Imp)` literals
/// (Vampire `BoolClause` / Zipperposition `bool_cnf` for hoisted Boolean terms).
pub(super) fn bool_conn_expand_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    ho: &HoMeta,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.bool_ops.is_empty() {
        return;
    }
    enum ConnPlan {
        TwoLits(usize, FoLit, FoLit),
        Split(usize, FoLit, FoLit),
    }
    let (plans, dist) = {
        let cl = arena.get(cid);
        if cl.lits.len() > 8 || cl.deriv_dist > 3 || cl.age > 24 {
            return;
        }
        let mut hits = Vec::new();
        for &idx in sel {
            if hits.len() >= 2 {
                break;
            }
            let lit = &cl.lits[idx];
            let FoAtom::Pred(p, args) = &lit.atom else {
                continue;
            };
            if *p != fool.prop_true || args.len() != 1 {
                continue;
            }
            let FoTerm::App(op_sym, op_args) = &args[0] else {
                continue;
            };
            let mk_lit = |positive: bool, t: &FoTerm| FoLit {
                positive,
                atom: FoAtom::pred(fool.prop_true, [t.clone()]),
            };
            match ho.bool_ops.get(op_sym) {
                Some(&BoolOpShape::Or { lhs, rhs })
                    if lhs < op_args.len() && rhs < op_args.len() =>
                {
                    if lit.positive {
                        hits.push(ConnPlan::TwoLits(
                            idx,
                            mk_lit(true, &op_args[lhs]),
                            mk_lit(true, &op_args[rhs]),
                        ));
                    } else {
                        hits.push(ConnPlan::Split(
                            idx,
                            mk_lit(false, &op_args[lhs]),
                            mk_lit(false, &op_args[rhs]),
                        ));
                    }
                }
                Some(&BoolOpShape::And { lhs, rhs })
                    if lhs < op_args.len() && rhs < op_args.len() =>
                {
                    if lit.positive {
                        hits.push(ConnPlan::Split(
                            idx,
                            mk_lit(true, &op_args[lhs]),
                            mk_lit(true, &op_args[rhs]),
                        ));
                    } else {
                        hits.push(ConnPlan::TwoLits(
                            idx,
                            mk_lit(false, &op_args[lhs]),
                            mk_lit(false, &op_args[rhs]),
                        ));
                    }
                }
                Some(&BoolOpShape::Imp { lhs, rhs })
                    if lhs < op_args.len() && rhs < op_args.len() =>
                {
                    if lit.positive {
                        hits.push(ConnPlan::TwoLits(
                            idx,
                            mk_lit(false, &op_args[lhs]),
                            mk_lit(true, &op_args[rhs]),
                        ));
                    } else {
                        hits.push(ConnPlan::Split(
                            idx,
                            mk_lit(true, &op_args[lhs]),
                            mk_lit(false, &op_args[rhs]),
                        ));
                    }
                }
                _ => {}
            }
        }
        (hits, cl.deriv_dist)
    };
    if plans.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for plan in plans {
        match plan {
            ConnPlan::TwoLits(idx, l0, l1) => {
                let mut nl = Vec::with_capacity(base_lits.len() + 1);
                for (j, l) in base_lits.iter().enumerate() {
                    if j == idx {
                        nl.push(l0.clone());
                        nl.push(l1.clone());
                    } else {
                        nl.push(l.clone());
                    }
                }
                out.push(arena.alloc(
                    nl,
                    StepOrigin::BoolPropExpand {
                        parent: cid,
                        lit_idx: idx,
                        branch: 0,
                    },
                    age,
                    dist,
                ));
            }
            ConnPlan::Split(idx, l0, l1) => {
                for (branch, rep_lit) in [(0u8, l0), (1u8, l1)] {
                    let mut nl = base_lits.clone();
                    nl[idx] = rep_lit;
                    out.push(arena.alloc(
                        nl,
                        StepOrigin::BoolPropExpand {
                            parent: cid,
                            lit_idx: idx,
                            branch,
                        },
                        age,
                        dist,
                    ));
                }
            }
        }
    }
}

/// Nested equality narrowing (`NestedEqRw`): unify unifiable `u != v` inside nested
/// `BoolOpShape::Eq(u, v)` / `NotEq(u, v)` subterms of selected literals and narrow to `⊤`/`⊥`.
#[allow(clippy::too_many_arguments)]
pub(super) fn nested_eq_rw_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    ho: &HoMeta,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.bool_ops.is_empty() {
        return;
    }
    fn collect_nested_eq(
        term: &FoTerm,
        skip_root: bool,
        ho: &HoMeta,
        sym_sorts: &[u16],
        path: &mut Vec<usize>,
        hits: &mut Vec<(Vec<usize>, bool, FoSubst)>,
    ) {
        if hits.len() >= 2 {
            return;
        }
        let FoTerm::App(sym, args) = term else {
            return;
        };
        if !skip_root {
            match ho.bool_ops.get(sym) {
                Some(&BoolOpShape::Eq { lhs, rhs, .. })
                    if lhs < args.len() && rhs < args.len() && args[lhs] != args[rhs] =>
                {
                    if let Some(mgu) = unify(&args[lhs], &args[rhs], sym_sorts) {
                        hits.push((path.clone(), true, mgu));
                    }
                }
                Some(&BoolOpShape::NotEq { lhs, rhs, .. })
                    if lhs < args.len() && rhs < args.len() && args[lhs] != args[rhs] =>
                {
                    if let Some(mgu) = unify(&args[lhs], &args[rhs], sym_sorts) {
                        hits.push((path.clone(), false, mgu));
                    }
                }
                _ => {}
            }
        }
        for (i, a) in args.iter().enumerate() {
            if hits.len() >= 2 {
                break;
            }
            path.push(i);
            collect_nested_eq(a, false, ho, sym_sorts, path, hits);
            path.pop();
        }
    }

    let (plans, dist) = {
        let cl = arena.get(cid);
        if cl.lits.len() > 8 || cl.deriv_dist > 3 || cl.age > 24 {
            return;
        }
        let mut all_hits: Vec<(usize, usize, Vec<usize>, bool, FoSubst)> = Vec::new();
        let mut path = Vec::new();
        for &lit_idx in sel {
            if all_hits.len() >= 2 {
                break;
            }
            let lit = &cl.lits[lit_idx];
            let mut local = Vec::new();
            match &lit.atom {
                FoAtom::Pred(pred, args) => {
                    let skip_root = *pred == fool.prop_true;
                    for (arg_index, arg) in args.iter().enumerate() {
                        local.clear();
                        path.clear();
                        collect_nested_eq(arg, skip_root, ho, sym_sorts, &mut path, &mut local);
                        for (p, to_top, mgu) in local.drain(..) {
                            all_hits.push((lit_idx, arg_index, p, to_top, mgu));
                            if all_hits.len() >= 2 {
                                break;
                            }
                        }
                        if all_hits.len() >= 2 {
                            break;
                        }
                    }
                }
                FoAtom::Eq(l, r) => {
                    for (arg_index, side) in [l, r].into_iter().enumerate() {
                        local.clear();
                        path.clear();
                        collect_nested_eq(side, false, ho, sym_sorts, &mut path, &mut local);
                        for (p, to_top, mgu) in local.drain(..) {
                            all_hits.push((lit_idx, arg_index, p, to_top, mgu));
                            if all_hits.len() >= 2 {
                                break;
                            }
                        }
                        if all_hits.len() >= 2 {
                            break;
                        }
                    }
                }
            }
        }
        (all_hits, cl.deriv_dist)
    };
    if plans.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    let top_t = FoTerm::constant(fool.top_sym);
    let bot_t = FoTerm::constant(fool.bot_sym);
    for (lit_idx, arg_index, path, to_top, mgu) in plans {
        let rep = if to_top { &top_t } else { &bot_t };
        let Some(rewritten_atom) = base_lits[lit_idx].atom.replace_at(arg_index, &path, rep) else {
            continue;
        };
        let mut nl = Vec::with_capacity(base_lits.len());
        for (j, l) in base_lits.iter().enumerate() {
            if j == lit_idx {
                nl.push(mgu.apply_lit(&FoLit {
                    positive: l.positive,
                    atom: rewritten_atom.clone(),
                }));
            } else {
                nl.push(mgu.apply_lit(l));
            }
        }
        out.push(arena.alloc(
            nl,
            StepOrigin::BoolNarrow {
                parent: cid,
                lit_idx,
                arg_index,
                path,
                subst: mgu,
            },
            age,
            dist,
        ));
    }
}

/// Complete Boolean & nested equality hoisting (`EqHoist`, `NeqHoist`, `NotEqToTop/Bot`,
/// plus secondary multi-position `BoolToBot/Top` complementing single-position `FOOLParamod`).
#[allow(clippy::too_many_arguments)]
pub(super) fn bool_hoist_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    ho: &HoMeta,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    enum HoistTarget {
        Eq(FoTerm, FoTerm),
        NotEq(FoTerm, FoTerm),
        Prop(FoTerm),
    }
    fn scan_hoist_subterms(
        term: &FoTerm,
        skip_root: bool,
        fool: FoolSyms,
        ho: &HoMeta,
        sym_sorts: &[u16],
        path: &mut Vec<usize>,
        seen_general: &mut usize,
        eq_hits: &mut Vec<(Vec<usize>, HoistTarget)>,
        gen_hits: &mut Vec<(Vec<usize>, HoistTarget)>,
    ) {
        let FoTerm::App(sym, args) = term else {
            return;
        };
        if !skip_root
            && *sym != fool.top_sym
            && *sym != fool.bot_sym
            && term_sort(term, sym_sorts) == fool.prop_sort
        {
            match ho.bool_ops.get(sym) {
                Some(&BoolOpShape::Eq { lhs, rhs, .. })
                    if lhs < args.len() && rhs < args.len() =>
                {
                    if eq_hits.len() < 2 {
                        eq_hits.push((
                            path.clone(),
                            HoistTarget::Eq(args[lhs].clone(), args[rhs].clone()),
                        ));
                    }
                    *seen_general += 1;
                }
                Some(&BoolOpShape::NotEq { lhs, rhs, .. })
                    if lhs < args.len() && rhs < args.len() =>
                {
                    if eq_hits.len() < 2 {
                        eq_hits.push((
                            path.clone(),
                            HoistTarget::NotEq(args[lhs].clone(), args[rhs].clone()),
                        ));
                    }
                    *seen_general += 1;
                }
                _ => {
                    // First general `Prop` subterm is already covered by `fool_paramod_inferences`;
                    // hoist secondary positions (`*seen_general >= 1`) directly via `BoolHoist`
                    // only when `Prop`-argument functions or Boolean ops actually occur.
                    if *seen_general >= 1
                        && gen_hits.len() < 2
                        && (ho.has_prop_arg_fun || !ho.bool_ops.is_empty())
                    {
                        gen_hits.push((path.clone(), HoistTarget::Prop(term.clone())));
                    }
                    *seen_general += 1;
                }
            }
        }
        if eq_hits.len() >= 2 && gen_hits.len() >= 2 {
            return;
        }
        for (i, a) in args.iter().enumerate() {
            path.push(i);
            scan_hoist_subterms(
                a,
                false,
                fool,
                ho,
                sym_sorts,
                path,
                seen_general,
                eq_hits,
                gen_hits,
            );
            path.pop();
            if eq_hits.len() >= 2 && gen_hits.len() >= 2 {
                break;
            }
        }
    }

    let (plans, dist) = {
        let cl = arena.get(cid);
        if cl.lits.len() > 6 || cl.deriv_dist > 3 || cl.age > 24 {
            return;
        }
        let mut eq_plans: Vec<(usize, usize, Vec<usize>, HoistTarget)> = Vec::new();
        let mut gen_plans: Vec<(usize, usize, Vec<usize>, HoistTarget)> = Vec::new();
        let mut seen_general = 0usize;
        let mut path = Vec::new();
        for &lit_idx in sel {
            let lit = &cl.lits[lit_idx];
            match &lit.atom {
                FoAtom::Pred(pred, args) => {
                    let skip_root = *pred == fool.prop_true;
                    for (arg_index, arg) in args.iter().enumerate() {
                        let mut eq_l = Vec::new();
                        let mut gen_l = Vec::new();
                        path.clear();
                        scan_hoist_subterms(
                            arg,
                            skip_root,
                            fool,
                            ho,
                            sym_sorts,
                            &mut path,
                            &mut seen_general,
                            &mut eq_l,
                            &mut gen_l,
                        );
                        for (p, t) in eq_l {
                            if eq_plans.len() < 2 {
                                eq_plans.push((lit_idx, arg_index, p, t));
                            }
                        }
                        for (p, t) in gen_l {
                            if gen_plans.len() < 2 {
                                gen_plans.push((lit_idx, arg_index, p, t));
                            }
                        }
                    }
                }
                FoAtom::Eq(l, r) => {
                    for (arg_index, (side, other)) in [(l, r), (r, l)].into_iter().enumerate() {
                        let skip_root = (lit.positive
                            && (is_bool_const(other, fool.top_sym)
                                || is_bool_const(other, fool.bot_sym)))
                            || (!lit.positive && is_bool_const(other, fool.bot_sym));
                        let mut eq_l = Vec::new();
                        let mut gen_l = Vec::new();
                        path.clear();
                        scan_hoist_subterms(
                            side,
                            skip_root,
                            fool,
                            ho,
                            sym_sorts,
                            &mut path,
                            &mut seen_general,
                            &mut eq_l,
                            &mut gen_l,
                        );
                        for (p, t) in eq_l {
                            if eq_plans.len() < 2 {
                                eq_plans.push((lit_idx, arg_index, p, t));
                            }
                        }
                        for (p, t) in gen_l {
                            if gen_plans.len() < 2 {
                                gen_plans.push((lit_idx, arg_index, p, t));
                            }
                        }
                    }
                }
            }
            if eq_plans.len() >= 2 {
                break;
            }
        }
        let mut combined = eq_plans;
        for g in gen_plans {
            if combined.len() >= 2 {
                break;
            }
            combined.push(g);
        }
        (combined, cl.deriv_dist)
    };
    if plans.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    let top_t = FoTerm::constant(fool.top_sym);
    let bot_t = FoTerm::constant(fool.bot_sym);
    for (lit_idx, arg_index, path, target) in plans {
        let branches: [(BoolHoistKind, &FoTerm, FoLit); 2] = match target {
            HoistTarget::Eq(a, b) => [
                (
                    BoolHoistKind::EqHoist,
                    &bot_t,
                    FoLit {
                        positive: true,
                        atom: FoAtom::Eq(a.clone(), b.clone()),
                    },
                ),
                (
                    BoolHoistKind::NeqHoist,
                    &top_t,
                    FoLit {
                        positive: false,
                        atom: FoAtom::Eq(a, b),
                    },
                ),
            ],
            HoistTarget::NotEq(a, b) => [
                (
                    BoolHoistKind::NotEqToTop,
                    &top_t,
                    FoLit {
                        positive: true,
                        atom: FoAtom::Eq(a.clone(), b.clone()),
                    },
                ),
                (
                    BoolHoistKind::NotEqToBot,
                    &bot_t,
                    FoLit {
                        positive: false,
                        atom: FoAtom::Eq(a, b),
                    },
                ),
            ],
            HoistTarget::Prop(s) => [
                (
                    BoolHoistKind::BoolToBot,
                    &bot_t,
                    FoLit {
                        positive: true,
                        atom: FoAtom::pred(fool.prop_true, [s.clone()]),
                    },
                ),
                (
                    BoolHoistKind::BoolToTop,
                    &top_t,
                    FoLit {
                        positive: false,
                        atom: FoAtom::pred(fool.prop_true, [s]),
                    },
                ),
            ],
        };
        for (kind, rep_const, guard_lit) in branches {
            let Some(new_atom) = base_lits[lit_idx]
                .atom
                .replace_at(arg_index, &path, rep_const)
            else {
                continue;
            };
            let mut nl = base_lits.clone();
            nl[lit_idx].atom = new_atom;
            nl.push(guard_lit);
            out.push(arena.alloc(
                nl,
                StepOrigin::BoolHoist {
                    parent: cid,
                    lit_idx,
                    arg_index,
                    path: path.clone(),
                    kind,
                },
                age,
                dist,
            ));
        }
    }
}

/// `FalseElim` on selected `±PropTrue(X) ∨ C` (instantiating `X := ⊥` / `⊤` when `X` also
/// occurs elsewhere in `C`) and bounded `BoolVarNarrow` on `Prop`-sorted variables directly
/// inside Boolean connectives or `Var =_Prop Var` equalities.
pub(super) fn false_elim_and_bool_var_narrow_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    ho: &HoMeta,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    fn collect_bool_op_vars(
        term: &FoTerm,
        prop_sort: u16,
        ho: &HoMeta,
        out_vars: &mut Vec<VarId>,
    ) {
        if out_vars.len() >= 2 {
            return;
        }
        let FoTerm::App(sym, args) = term else {
            return;
        };
        if ho.bool_ops.contains_key(sym) {
            for a in args {
                if let FoTerm::Var(v) = a {
                    if v.sort() == prop_sort && !out_vars.contains(v) {
                        out_vars.push(*v);
                        if out_vars.len() >= 2 {
                            return;
                        }
                    }
                }
            }
        }
        for a in args {
            collect_bool_op_vars(a, prop_sort, ho, out_vars);
            if out_vars.len() >= 2 {
                return;
            }
        }
    }

    if !ho.has_prop_arg_fun && ho.bool_ops.is_empty() {
        return;
    }
    fn term_contains_var_in_bool_ctx(t: &FoTerm, x: VarId, ho: &HoMeta, in_ctx: bool) -> bool {
        match t {
            FoTerm::Var(v) => in_ctx && *v == x,
            FoTerm::App(sym, args) => {
                let next_ctx = in_ctx || ho.bool_ops.contains_key(sym) || ho.has_prop_arg_fun;
                args.iter()
                    .any(|a| term_contains_var_in_bool_ctx(a, x, ho, next_ctx))
            }
        }
    }
    let (elim_hits, narrow_vars, dist) = {
        let cl = arena.get(cid);
        if cl.lits.len() > 4 || cl.deriv_dist > 2 || cl.age > 24 {
            return;
        }
        let all_bare_prop_var = cl.lits.iter().all(|lit| {
            matches!(
                &lit.atom,
                FoAtom::Pred(p, args)
                    if *p == fool.prop_true && args.len() == 1 && matches!(args[0], FoTerm::Var(_))
            )
        });
        if all_bare_prop_var {
            return;
        }
        let allow_narrow = cl.lits.len() == 1 || (cl.age <= 12 && cl.deriv_dist <= 1);
        let mut elims: Vec<(usize, VarId, bool)> = Vec::new();
        let mut nvars: Vec<VarId> = Vec::new();
        for &idx in sel {
            let lit = &cl.lits[idx];
            if cl.lits.len() >= 2 && elims.len() < 2 {
                if let FoAtom::Pred(p, args) = &lit.atom {
                    if *p == fool.prop_true && args.len() == 1 {
                        if let FoTerm::Var(x) = args[0] {
                            let occurs_in_eq_or_bool_ctx =
                                cl.lits.iter().enumerate().any(|(j, other)| {
                                    j != idx
                                        && match &other.atom {
                                            FoAtom::Eq(l, r) => {
                                                l.contains_var(x) || r.contains_var(x)
                                            }
                                            FoAtom::Pred(op, oargs) => {
                                                let nested = *op == fool.prop_true;
                                                oargs.iter().any(|a| {
                                                    if nested {
                                                        term_contains_var_in_bool_ctx(
                                                            a, x, ho, false,
                                                        )
                                                    } else {
                                                        ho.has_prop_arg_fun && a.contains_var(x)
                                                    }
                                                })
                                            }
                                        }
                                });
                            if occurs_in_eq_or_bool_ctx {
                                elims.push((idx, x, lit.positive));
                            }
                        }
                    }
                }
            }
            if allow_narrow && cl.age <= 16 && cl.lits.len() <= 4 && nvars.len() < 2 {
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            collect_bool_op_vars(a, fool.prop_sort, ho, &mut nvars);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        if lit.positive {
                            if let (FoTerm::Var(vx), FoTerm::Var(vy)) = (l, r) {
                                if vx != vy && vx.sort() == fool.prop_sort {
                                    let vx_elsewhere = cl.lits.iter().enumerate().any(|(j, o)| {
                                        j != idx && atom_contains_var(&o.atom, *vx)
                                    });
                                    if vx_elsewhere && !nvars.contains(vx) && nvars.len() < 2 {
                                        nvars.push(*vx);
                                    }
                                }
                            }
                        }
                        collect_bool_op_vars(l, fool.prop_sort, ho, &mut nvars);
                        collect_bool_op_vars(r, fool.prop_sort, ho, &mut nvars);
                    }
                }
            }
        }
        (elims, nvars, cl.deriv_dist)
    };
    if elim_hits.is_empty() && narrow_vars.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    let top_t = FoTerm::constant(fool.top_sym);
    let bot_t = FoTerm::constant(fool.bot_sym);

    for (idx, x, positive) in elim_hits {
        let val = if positive { bot_t.clone() } else { top_t.clone() };
        let mut subst = FoSubst::new();
        subst.bind(x, val);
        let mut new_lits = Vec::with_capacity(base_lits.len() - 1);
        let mut actions = Vec::with_capacity(base_lits.len());
        for (j, l) in base_lits.iter().enumerate() {
            if j == idx {
                actions.push(if positive {
                    HoLitAction::DeleteFalse
                } else {
                    HoLitAction::DeleteTrue
                });
            } else {
                let c_idx = new_lits.len();
                new_lits.push(subst.apply_lit(l));
                actions.push(HoLitAction::Keep(c_idx));
            }
        }
        out.push(arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: cid,
                subst,
                actions,
            })),
            age,
            dist,
        ));
    }

    for v in narrow_vars {
        for val in [&top_t, &bot_t] {
            let mut subst = FoSubst::new();
            subst.bind(v, val.clone());
            let new_lits: Vec<FoLit> = base_lits.iter().map(|l| subst.apply_lit(l)).collect();
            out.push(arena.alloc(
                new_lits,
                StepOrigin::GroundInstance { parent: cid, subst },
                age,
                dist,
            ));
        }
    }
}

/// FOOL `BoolSup` (`BoolUnitToEq` generalized to selected non-unit `±PropTrue(s)` literals):
/// from an activated unit `±PropTrue(s)` (at any age) OR a selected non-var `±PropTrue(s)` in
/// a clause with `len <= 5` (`age <= 16`, `<= 2` hits), derive the strictly oriented equality
/// `s = ⊤` (if positive) or `s = ⊥` (if negative) so `s` demodulates & superposes inside
/// `Prop`-argument contexts (`holdsDuring`, `if_then_else`, `of_bool`, etc.).
pub(super) fn bool_lit_to_eq_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    ho: &HoMeta,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    let (hits, dist) = {
        let cl = arena.get(cid);
        if matches!(
            cl.origin,
            StepOrigin::Input(ref m) if matches!(m.source, InputSource::FoolAxiom(_))
        ) {
            return;
        }
        let is_unit = cl.lits.len() == 1;
        if !is_unit
            && (!ho.has_prop_arg_fun
                || cl.lits.len() > 2
                || cl.age > 8
                || cl.deriv_dist > 1)
        {
            return;
        }
        let mut found = Vec::new();
        let indices: &[usize] = if is_unit { &[0] } else { sel };
        for &idx in indices {
            if found.len() >= 2 {
                break;
            }
            let lit = &cl.lits[idx];
            let FoAtom::Pred(p, args) = &lit.atom else {
                continue;
            };
            if *p != fool.prop_true || args.len() != 1 {
                continue;
            }
            let s = &args[0];
            let FoTerm::App(sym, _) = s else {
                continue;
            };
            if is_bool_const(s, fool.top_sym)
                || is_bool_const(s, fool.bot_sym)
                || (!is_unit
                    && (ho.bool_ops.contains_key(sym)
                        || ho.ho_app_by_sym.contains_key(sym)
                        || s.weight() > 8))
            {
                continue;
            }
            found.push((idx, s.clone(), lit.positive));
        }
        (found, cl.deriv_dist)
    };
    if hits.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (lit_idx, s, positive) in hits {
        let rhs = FoTerm::constant(if positive { fool.top_sym } else { fool.bot_sym });
        let mut nl = base_lits.clone();
        nl[lit_idx] = FoLit {
            positive: true,
            atom: FoAtom::Eq(s, rhs),
        };
        out.push(arena.alloc(
            nl,
            StepOrigin::BoolUnitToEq {
                parent: cid,
                lit_idx,
                positive,
            },
            age,
            dist,
        ));
    }
}

/// Vampire `BoolEqToDiseq`: expand selected Boolean equalities `p =_Prop q` / `p ≠_Prop q`
/// into resolution-ready `±PropTrue` clauses (up to 2 selected literals per given clause).
pub(super) fn bool_eq_expand_inferences(
    cid: ClauseId,
    sel: &[usize],
    fool: FoolSyms,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    let targets = {
        let cl = arena.get(cid);
        if cl.lits.len() > 8 {
            return;
        }
        let mut hits = Vec::new();
        for &idx in sel {
            if hits.len() >= 2 {
                break;
            }
            let lit = &cl.lits[idx];
            if let FoAtom::Eq(l, r) = &lit.atom {
                if l == r || term_sort(l, sym_sorts) != fool.prop_sort {
                    continue;
                }
                if cl.lits.len() > 1
                    && matches!(l, FoTerm::Var(_))
                    && matches!(r, FoTerm::Var(_))
                {
                    continue;
                }
                if is_bool_const(l, fool.top_sym)
                    || is_bool_const(l, fool.bot_sym)
                    || is_bool_const(r, fool.top_sym)
                    || is_bool_const(r, fool.bot_sym)
                {
                    continue;
                }
                hits.push((idx, lit.positive, l.clone(), r.clone(), cl.deriv_dist));
            }
        }
        hits
    };
    if targets.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (idx, positive, p, q, dist) in targets {
        let branches: [(bool, bool); 2] = if positive {
            [(false, true), (true, false)]
        } else {
            [(true, true), (false, false)]
        };
        for (branch_i, (p_pos, q_pos)) in branches.into_iter().enumerate() {
            let mut nl = Vec::with_capacity(base_lits.len() + 1);
            for (j, l) in base_lits.iter().enumerate() {
                if j == idx {
                    nl.push(FoLit {
                        positive: p_pos,
                        atom: FoAtom::pred(fool.prop_true, [p.clone()]),
                    });
                    nl.push(FoLit {
                        positive: q_pos,
                        atom: FoAtom::pred(fool.prop_true, [q.clone()]),
                    });
                } else {
                    nl.push(l.clone());
                }
            }
            out.push(arena.alloc(
                nl,
                StepOrigin::BoolEqExpand {
                    parent: cid,
                    lit_idx: idx,
                    branch: branch_i as u8,
                },
                age,
                dist,
            ));
        }
    }
}

/// Zero-allocation stack-allocated `HoApp` variable spine `(head_var, args[..len])`.
struct VarApp<'a> {
    var: VarId,
    args: [Option<&'a FoTerm>; 3],
    len: usize,
}

impl<'a> VarApp<'a> {
    #[inline]
    fn iter_args(&self) -> impl Iterator<Item = &'a FoTerm> + '_ {
        self.args[..self.len].iter().map(|a| a.unwrap())
    }

    #[inline]
    fn arg(&self, i: usize) -> &'a FoTerm {
        self.args[i].unwrap()
    }
}

/// Unpack a term-level `HoApp` spine `v @ a_0 @ ... @ a_{k-1}` (`1 <= k <= 3`) with zero alloc.
#[inline]
fn extract_term_var_app<'a>(term: &'a FoTerm, ho: &HoMeta) -> Option<VarApp<'a>> {
    if term.is_ground() {
        return None;
    }
    let mut rev: [Option<&'a FoTerm>; 3] = [None, None, None];
    let mut len = 0usize;
    let mut cur = term;
    while let FoTerm::App(sym, a) = cur {
        if a.len() == 2 && ho.ho_app_by_sym.contains_key(sym) && len < 3 {
            rev[len] = Some(&a[1]);
            len += 1;
            cur = &a[0];
            if cur.is_ground() {
                return None;
            }
        } else {
            return None;
        }
    }
    if len == 0 {
        return None;
    }
    let FoTerm::Var(v) = cur else {
        return None;
    };
    rev[..len].reverse();
    Some(VarApp {
        var: *v,
        args: rev,
        len,
    })
}

/// Unpack a top-level predicate literal headed by a variable `v` into stack-allocated `VarApp`
/// with ZERO heap allocation on miss.
#[inline]
fn extract_pred_var_app<'a>(
    atom: &'a FoAtom,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
) -> Option<VarApp<'a>> {
    let FoAtom::Pred(pred_sym, args) = atom else {
        return None;
    };
    let mut rev: [Option<&'a FoTerm>; 3] = [None, None, None];
    let mut len = 0usize;
    let mut cur: &'a FoTerm = if fool.is_some_and(|fs| *pred_sym == fs.prop_true) && args.len() == 1
    {
        &args[0]
    } else if args.len() == 2 && ho.ho_app_by_sym.contains_key(pred_sym) {
        rev[0] = Some(&args[1]);
        len = 1;
        &args[0]
    } else {
        return None;
    };
    if cur.is_ground() {
        return None;
    }
    while let FoTerm::App(sym, a) = cur {
        if a.len() == 2 && ho.ho_app_by_sym.contains_key(sym) && len < 3 {
            rev[len] = Some(&a[1]);
            len += 1;
            cur = &a[0];
            if cur.is_ground() {
                return None;
            }
        } else {
            return None;
        }
    }
    let FoTerm::Var(v) = cur else {
        return None;
    };
    rev[..len].reverse();
    Some(VarApp {
        var: *v,
        args: rev,
        len,
    })
}

#[inline]
fn atom_contains_var(atom: &FoAtom, target: VarId) -> bool {
    match atom {
        FoAtom::Pred(_, args) => args.iter().any(|a| a.contains_var(target)),
        FoAtom::Eq(l, r) => l.contains_var(target) || r.contains_var(target),
    }
}

/// Zipperposition-style `elim_pred_var`: strictly simplifying elimination of any predicate
/// variable `P : τ₁ → ... → τₙ → Prop` (or bare `X : Prop`) whose ONLY occurrences in `cid`
/// are top-level predicate literals of the same polarity (never inside arguments/equalities).
pub(super) fn pure_pred_var_elim(
    mut cid: ClauseId,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
) -> ClauseId {
    if ho.pred_consts.is_empty() {
        return cid;
    }
    loop {
        let found = {
            let cl = arena.get(cid);
            if cl.lits.is_empty() {
                return cid;
            }
            let mut info: Option<BTreeMap<VarId, (bool, bool, bool, Vec<usize>)>> = None;
            for (i, lit) in cl.lits.iter().enumerate() {
                if let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) {
                    if ho.pred_consts.contains_key(&app.var.sort()) {
                        let map = info.get_or_insert_with(BTreeMap::new);
                        let e = map
                            .entry(app.var)
                            .or_insert((false, false, false, Vec::new()));
                        if lit.positive {
                            e.0 = true;
                        } else {
                            e.1 = true;
                        }
                        if app.iter_args().any(|a| a.contains_var(app.var)) {
                            e.2 = true;
                        }
                        e.3.push(i);
                    }
                }
            }
            let Some(info) = info else {
                return cid;
            };
            let mut picked = None;
            for (v, (pos, neg, mut blocked, idxs)) in info {
                if blocked || (pos && neg) || (!pos && !neg) {
                    continue;
                }
                for (i, lit) in cl.lits.iter().enumerate() {
                    if idxs.binary_search(&i).is_ok() {
                        continue;
                    }
                    if atom_contains_var(&lit.atom, v) {
                        blocked = true;
                        break;
                    }
                }
                if !blocked {
                    let (c_true, c_false) = ho.pred_consts[&v.sort()];
                    let sym = if pos { c_false } else { c_true };
                    picked = Some((v, sym, pos, idxs, cl.age, cl.deriv_dist));
                    break;
                }
            }
            picked
        };
        let Some((v, const_sym, all_pos, elim_idxs, age, dist)) = found else {
            break;
        };
        let mut subst = FoSubst::new();
        subst.bind(v, FoTerm::constant(const_sym));
        let orig_lits = arena.get(cid).lits.clone();
        let mut new_lits = Vec::with_capacity(orig_lits.len().saturating_sub(elim_idxs.len()));
        let mut actions = Vec::with_capacity(orig_lits.len());
        for (i, lit) in orig_lits.into_iter().enumerate() {
            if elim_idxs.binary_search(&i).is_ok() {
                actions.push(if all_pos {
                    HoLitAction::DeleteFalse
                } else {
                    HoLitAction::DeleteTrue
                });
            } else {
                let c_idx = new_lits.len();
                new_lits.push(lit);
                actions.push(HoLitAction::Keep(c_idx));
            }
        }
        cid = arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: cid,
                subst,
                actions,
            })),
            age,
            dist,
        );
    }
    cid
}

/// Vampire `FlexFlexSimplify` + Zipperposition `remove_ff_constraints`:
/// strictly simplifying deletion of negative flex-flex equalities `F @ s̄ ≠ G @ t̄`
/// whose head variables occur nowhere else in the clause (neither in other literals nor
/// inside arguments), by instantiating them with `λz̄. default(cod)`.
pub(super) fn flex_flex_simplify(
    cid: ClauseId,
    ho: &HoMeta,
    arena: &mut ClauseArena,
) -> ClauseId {
    if ho.const_default.is_empty() {
        return cid;
    }
    let plan = {
        let cl = arena.get(cid);
        if cl.lits.is_empty() || cl.lits.len() > 16 {
            return cid;
        }
        let mut ff_lits: Vec<(usize, VarId, VarId)> = Vec::new();
        for (i, lit) in cl.lits.iter().enumerate() {
            if lit.positive {
                continue;
            }
            if let FoAtom::Eq(l, r) = &lit.atom {
                if let (Some(al), Some(ar)) = (
                    extract_term_var_app(l, ho),
                    extract_term_var_app(r, ho),
                ) {
                    if al.len <= 2
                        && ar.len <= 2
                        && ho.const_default.contains_key(&al.var.sort())
                        && ho.const_default.contains_key(&ar.var.sort())
                        && !al.iter_args().any(|a| a.contains_var(al.var))
                        && !ar.iter_args().any(|a| a.contains_var(ar.var))
                    {
                        ff_lits.push((i, al.var, ar.var));
                    }
                }
            }
        }
        if ff_lits.is_empty() {
            return cid;
        }
        let mut blocked: BTreeSet<VarId> = BTreeSet::new();
        let ff_idx_set: BTreeSet<usize> = ff_lits.iter().map(|&(i, _, _)| i).collect();
        for (i, lit) in cl.lits.iter().enumerate() {
            if !ff_idx_set.contains(&i) {
                lit.collect_vars(&mut blocked);
            } else if let FoAtom::Eq(l, r) = &lit.atom {
                if let Some(al) = extract_term_var_app(l, ho) {
                    for a in al.iter_args() {
                        a.collect_vars(&mut blocked);
                    }
                }
                if let Some(ar) = extract_term_var_app(r, ho) {
                    for a in ar.iter_args() {
                        a.collect_vars(&mut blocked);
                    }
                }
            }
        }
        // Propagate blockedness across connected flex-flex pairs.
        loop {
            let mut changed = false;
            for &(_, vl, vr) in &ff_lits {
                let bl = blocked.contains(&vl);
                let br = blocked.contains(&vr);
                if bl && !br {
                    blocked.insert(vr);
                    changed = true;
                } else if br && !bl {
                    blocked.insert(vl);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut elim_idxs: Vec<usize> = Vec::new();
        let mut subst = FoSubst::new();
        for &(i, vl, vr) in &ff_lits {
            if !blocked.contains(&vl) && !blocked.contains(&vr) {
                elim_idxs.push(i);
                subst.bind(vl, FoTerm::constant(ho.const_default[&vl.sort()]));
                subst.bind(vr, FoTerm::constant(ho.const_default[&vr.sort()]));
            }
        }
        if elim_idxs.is_empty() {
            return cid;
        }
        (subst, elim_idxs, cl.age, cl.deriv_dist)
    };

    let (subst, elim_idxs, age, dist) = plan;
    let orig_lits = arena.get(cid).lits.clone();
    let mut new_lits = Vec::with_capacity(orig_lits.len().saturating_sub(elim_idxs.len()));
    let mut actions = Vec::with_capacity(orig_lits.len());
    for (i, lit) in orig_lits.into_iter().enumerate() {
        if elim_idxs.binary_search(&i).is_ok() {
            actions.push(HoLitAction::DeleteEqRefl);
        } else {
            let c_idx = new_lits.len();
            new_lits.push(lit);
            actions.push(HoLitAction::Keep(c_idx));
        }
    }
    arena.alloc(
        new_lits,
        StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
            parent: cid,
            subst,
            actions,
        })),
        age,
        dist,
    )
}

/// Vampire `LeibnizEqualityElimination` (standard `P := λz̄. sₖ = zₖ` and dual `P := λz̄. sₖ ≠ zₖ`).
pub(super) fn leibniz_elim_inferences(
    cid: ClauseId,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.leibniz_eq1.is_empty() && ho.leibniz_eq2.is_empty() {
        return;
    }
    let (plans, eq_plans) = {
        let cl = arena.get(cid);
        if cl.lits.is_empty() || cl.lits.len() > 10 {
            return;
        }
        let mut res = Vec::new();
        let mut eq_res = Vec::new();
        // 1. Positive `Prop`-equality Leibniz (`+(P @ s̄ =_Prop P @ t̄) ∨ D ⊢ +(sₖ = tₖ) ∨ D`
        //    via `P := λz̄. sₖ = zₖ`): avoids unit `P @ s̄ → P @ t̄` demodulation killing `BoolEqExpand`!
        if fool.is_some() {
            for (i, lit) in cl.lits.iter().enumerate() {
                if eq_res.len() >= 4 {
                    break;
                }
                if !lit.positive {
                    continue;
                }
                let FoAtom::Eq(l, r) = &lit.atom else {
                    continue;
                };
                let (Some(al), Some(ar)) =
                    (extract_term_var_app(l, ho), extract_term_var_app(r, ho))
                else {
                    continue;
                };
                if al.var != ar.var || al.len != ar.len || !(1..=2).contains(&al.len) {
                    continue;
                }
                let v = al.var;
                let supported = match al.len {
                    1 => ho.leibniz_eq1.contains_key(&v.sort()),
                    2 => ho.leibniz_eq2.contains_key(&v.sort()),
                    _ => false,
                };
                if !supported
                    || al.iter_args().any(|a| a.contains_var(v))
                    || ar.iter_args().any(|a| a.contains_var(v))
                    || cl
                        .lits
                        .iter()
                        .enumerate()
                        .any(|(j, other)| j != i && atom_contains_var(&other.atom, v))
                {
                    continue;
                }
                for arg_k in 0..al.len {
                    if al.arg(arg_k) == ar.arg(arg_k) {
                        continue;
                    }
                    let leib_sym = match al.len {
                        1 => ho.leibniz_eq1[&v.sort()],
                        2 => {
                            let (s0, s1) = ho.leibniz_eq2[&v.sort()];
                            if arg_k == 0 { s0 } else { s1 }
                        }
                        _ => continue,
                    };
                    eq_res.push((
                        v,
                        i,
                        leib_sym,
                        al.arg(arg_k).clone(),
                        ar.arg(arg_k).clone(),
                        cl.deriv_dist,
                    ));
                    if eq_res.len() >= 4 {
                        break;
                    }
                }
            }
        }
        if cl.lits.len() >= 2 {
            let mut occs: Option<BTreeMap<VarId, Vec<(usize, bool, Vec<FoTerm>)>>> = None;
            for (i, lit) in cl.lits.iter().enumerate() {
                if let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) {
                    let supported = match app.len {
                        1 => ho.leibniz_eq1.contains_key(&app.var.sort()),
                        2 => ho.leibniz_eq2.contains_key(&app.var.sort()),
                        _ => false,
                    };
                    if supported {
                        occs.get_or_insert_with(BTreeMap::new)
                            .entry(app.var)
                            .or_default()
                            .push((i, lit.positive, app.iter_args().cloned().collect()));
                    }
                }
            }
            if let Some(occs) = occs {
                for (v, v_occs) in occs {
                    if res.len() >= 4 {
                        break;
                    }
                    let neg_cnt = v_occs.iter().filter(|(_, p, _)| !*p).count();
                    let pos_cnt = v_occs.len() - neg_cnt;
                    if neg_cnt == 0 || pos_cnt == 0 {
                        continue;
                    }
                    let occ_idxs: Vec<usize> = v_occs.iter().map(|(i, _, _)| *i).collect();
                    if v_occs
                        .iter()
                        .any(|(_, _, args)| args.iter().any(|a| a.contains_var(v)))
                    {
                        continue;
                    }
                    let occurs_elsewhere = cl.lits.iter().enumerate().any(|(i, lit)| {
                        occ_idxs.binary_search(&i).is_err() && atom_contains_var(&lit.atom, v)
                    });
                    if occurs_elsewhere {
                        continue;
                    }
                    let arity = v_occs[0].2.len();
                    if v_occs.iter().any(|(_, _, a)| a.len() != arity) {
                        continue;
                    }
                    // Standard Leibniz (`¬(P @ s̄)` pivot, `P := λz̄. sₖ = zₖ`).
                    let mut emitted_for_v = 0usize;
                    for &(neg_i, neg_pos, ref s_args) in &v_occs {
                        if neg_pos || emitted_for_v >= 2 {
                            continue;
                        }
                        for arg_k in 0..arity {
                            let differs_some_pos = v_occs
                                .iter()
                                .any(|&(_, p, ref t_args)| p && t_args[arg_k] != s_args[arg_k]);
                            if !differs_some_pos {
                                continue;
                            }
                            let leib_sym = match arity {
                                1 => ho.leibniz_eq1[&v.sort()],
                                2 => {
                                    let (s0, s1) = ho.leibniz_eq2[&v.sort()];
                                    if arg_k == 0 { s0 } else { s1 }
                                }
                                _ => continue,
                            };
                            let s_k = s_args[arg_k].clone();
                            res.push((
                                v,
                                neg_i,
                                false,
                                arg_k,
                                leib_sym,
                                s_k,
                                v_occs.clone(),
                                cl.deriv_dist,
                            ));
                            emitted_for_v += 1;
                            if res.len() >= 4 || emitted_for_v >= 2 {
                                break;
                            }
                        }
                    }
                    // Dual Leibniz (`+(P @ s̄)` pivot, `P := λz̄. sₖ ≠ zₖ`), strictly when `neg_cnt >= 2`.
                    if neg_cnt >= 2 && res.len() < 4 {
                        let mut dual_emitted = 0usize;
                        for &(pos_i, is_pos, ref s_args) in &v_occs {
                            if !is_pos || dual_emitted >= 1 {
                                continue;
                            }
                            for arg_k in 0..arity {
                                let differs_some_neg = v_occs.iter().any(|&(_, p, ref t_args)| {
                                    !p && t_args[arg_k] != s_args[arg_k]
                                });
                                if !differs_some_neg {
                                    continue;
                                }
                                let Some(leib_sym) = (match arity {
                                    1 => ho.leibniz_neq1.get(&v.sort()).copied(),
                                    2 => ho.leibniz_neq2.get(&v.sort()).map(|&(s0, s1)| {
                                        if arg_k == 0 { s0 } else { s1 }
                                    }),
                                    _ => None,
                                }) else {
                                    continue;
                                };
                                let s_k = s_args[arg_k].clone();
                                res.push((
                                    v,
                                    pos_i,
                                    true,
                                    arg_k,
                                    leib_sym,
                                    s_k,
                                    v_occs.clone(),
                                    cl.deriv_dist,
                                ));
                                dual_emitted += 1;
                                if res.len() >= 4 || dual_emitted >= 1 {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
        (res, eq_res)
    };

    for (v, lit_idx, leib_sym, s_k, t_k, dist) in eq_plans {
        let mut new_lits = arena.get(cid).lits.clone();
        new_lits[lit_idx] = FoLit {
            positive: true,
            atom: FoAtom::Eq(s_k.clone(), t_k),
        };
        let mut subst = FoSubst::new();
        subst.bind(v, FoTerm::app(leib_sym, vec![s_k]));
        out.push(arena.alloc(
            new_lits,
            StepOrigin::LeibnizElim(Box::new(LeibnizElimData {
                parent: cid,
                kind: LeibnizKind::PropEq { lit_idx },
                subst,
                converted: Vec::new(),
            })),
            age,
            dist,
        ));
    }

    for (v, pivot_i, dual, arg_k, leib_sym, s_k, v_occs, dist) in plans {
        let base_lits = arena.get(cid).lits.clone();
        let mut occ_map: BTreeMap<usize, (bool, FoTerm)> = BTreeMap::new();
        for (i, pos, args) in v_occs {
            occ_map.insert(i, (pos, args[arg_k].clone()));
        }
        let mut new_lits = Vec::with_capacity(base_lits.len() - 1);
        let mut converted = Vec::new();
        for (i, lit) in base_lits.into_iter().enumerate() {
            if i == pivot_i {
                continue;
            }
            let c_idx = new_lits.len();
            if let Some((pos, u_k)) = occ_map.get(&i) {
                let new_pos = if dual { !*pos } else { *pos };
                new_lits.push(FoLit {
                    positive: new_pos,
                    atom: FoAtom::Eq(s_k.clone(), u_k.clone()),
                });
                converted.push((i, c_idx));
            } else {
                new_lits.push(lit);
            }
        }
        let mut subst = FoSubst::new();
        subst.bind(v, FoTerm::app(leib_sym, vec![s_k]));
        let kind = if dual {
            LeibnizKind::Dual { pivot_lit: pivot_i }
        } else {
            LeibnizKind::Standard { pivot_lit: pivot_i }
        };
        out.push(arena.alloc(
            new_lits,
            StepOrigin::LeibnizElim(Box::new(LeibnizElimData {
                parent: cid,
                kind,
                subst,
                converted,
            })),
            age,
            dist,
        ));
    }
}

/// Peel a trailing variable argument `X` from `HoApp(f, X)` OR from a curried `Original`
/// application `f_{k+1}(ā, X)` that has `ho.curry_parent[f_{k+1}] = (f_k, arrow_sort)`.
#[inline]
fn peel_trailing_var_term(term: &FoTerm, ho: &HoMeta) -> Option<(FoTerm, VarId, u16)> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    if args.len() == 2 {
        if let Some(&(arrow_sort, _, _)) = ho.ho_app_by_sym.get(sym) {
            if let FoTerm::Var(x) = args[1] {
                return Some((args[0].clone(), x, arrow_sort));
            }
        }
    }
    if !args.is_empty() {
        if let Some(&(parent_sym, arrow_sort)) = ho.curry_parent.get(sym) {
            if let FoTerm::Var(x) = *args.last().unwrap() {
                let prefix = args[..args.len() - 1].to_vec();
                return Some((FoTerm::app(parent_sym, prefix), x, arrow_sort));
            }
        }
    }
    None
}

/// Peel a trailing variable argument `X` from a predicate atom `HoApp(P, X)`, `PropTrue(HoApp(P, X))`,
/// or `P_{k+1}(ā, X)` with `curry_parent`.
#[inline]
fn peel_trailing_var_pred(
    atom: &FoAtom,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
) -> Option<(FoTerm, VarId, u16)> {
    let FoAtom::Pred(pred_sym, args) = atom else {
        return None;
    };
    if fool.is_some_and(|fs| *pred_sym == fs.prop_true) && args.len() == 1 {
        return peel_trailing_var_term(&args[0], ho);
    }
    if args.len() == 2 {
        if let Some(&(arrow_sort, _, _)) = ho.ho_app_by_sym.get(pred_sym) {
            if let FoTerm::Var(x) = args[1] {
                return Some((args[0].clone(), x, arrow_sort));
            }
        }
    }
    if !args.is_empty() {
        if let Some(&(parent_sym, arrow_sort)) = ho.curry_parent.get(pred_sym) {
            if let FoTerm::Var(x) = *args.last().unwrap() {
                let prefix = args[..args.len() - 1].to_vec();
                return Some((FoTerm::app(parent_sym, prefix), x, arrow_sort));
            }
        }
    }
    None
}

/// Vampire `PositiveExtensionality` (`f @ X = g @ X ∨ C ⊢ f = g ∨ C` for `X ∉ fv(f, g, C)`),
/// working seamlessly on both `HoApp(f, X)` and bridged `f_{k+1}(ā, X)` with zero input axioms.
/// Processes up to 3 selected literals per given clause for completeness under `Maximal`.
pub(super) fn pos_ext_inferences(
    cid: ClauseId,
    sel: &[usize],
    ho: &HoMeta,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.ext_diff.is_empty() {
        return;
    }
    let hits = {
        let cl = arena.get(cid);
        if cl.lits.len() > 6 {
            return;
        }
        let mut found = Vec::new();
        for &idx in sel {
            if found.len() >= 3 {
                break;
            }
            let lit = &cl.lits[idx];
            if !lit.positive {
                continue;
            }
            let FoAtom::Eq(l, r) = &lit.atom else {
                continue;
            };
            if l == r {
                continue;
            }
            let (Some((f, x_l, s_l)), Some((g, x_r, s_r))) = (
                peel_trailing_var_term(l, ho),
                peel_trailing_var_term(r, ho),
            ) else {
                continue;
            };
            if x_l != x_r || s_l != s_r || f == g {
                continue;
            }
            let Some(&(_, diff_sym, _)) = ho.ext_diff.get(&s_l) else {
                continue;
            };
            if f.contains_var(x_l) || g.contains_var(x_l) {
                continue;
            }
            if cl
                .lits
                .iter()
                .enumerate()
                .any(|(j, other)| j != idx && atom_contains_var(&other.atom, x_l))
            {
                continue;
            }
            found.push((idx, f, g, x_l, diff_sym, cl.deriv_dist));
        }
        found
    };
    if hits.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (idx, f, g, ext_var, diff_sym, dist) in hits {
        let mut new_lits = base_lits.clone();
        new_lits[idx] = FoLit {
            positive: true,
            atom: FoAtom::Eq(f, g),
        };
        out.push(arena.alloc(
            new_lits,
            StepOrigin::PosExt {
                parent: cid,
                lit_idx: idx,
                ext_var,
                diff_sym,
            },
            age,
            dist,
        ));
    }
}

/// Startup seeding of positive predicate extensionality (`P = Q`) from exact complementary
/// biconditional input pairs `[¬P(X), +Q(X)]` + `[+P(Y), ¬Q(Y)]` (0 input extensionality axioms).
/// Matches across distinct trailing variable IDs (`X != Y`) and supports up to 4096 input clauses.
pub(super) fn seed_pos_pred_ext(
    inputs: &[ClauseId],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
) -> Vec<ClauseId> {
    if ho.ext_diff.is_empty() || inputs.len() > 4096 {
        return Vec::new();
    }
    // Map `(neg_fun, pos_fun, arrow_sort) -> (ClauseId, ext_var)` for binary `[¬f@X, +g@X]` clauses.
    let mut dir_map: BTreeMap<(FoTerm, FoTerm, u16), (ClauseId, VarId)> = BTreeMap::new();
    for &cid in inputs {
        let cl = arena.get(cid);
        if cl.lits.len() != 2 || cl.lits[0].positive == cl.lits[1].positive {
            continue;
        }
        let (neg_lit, pos_lit) = if !cl.lits[0].positive {
            (&cl.lits[0], &cl.lits[1])
        } else {
            (&cl.lits[1], &cl.lits[0])
        };
        let (Some((f, xf, sf)), Some((g, xg, sg))) = (
            peel_trailing_var_pred(&neg_lit.atom, ho, fool),
            peel_trailing_var_pred(&pos_lit.atom, ho, fool),
        ) else {
            continue;
        };
        if xf != xg || sf != sg || f == g || f.contains_var(xf) || g.contains_var(xf) {
            continue;
        }
        if !matches!(ho.ext_diff.get(&sf), Some(&(_, _, true))) {
            continue;
        }
        dir_map.entry((f, g, sf)).or_insert((cid, xf));
    }
    let mut out = Vec::new();
    let mut emitted: BTreeSet<(FoTerm, FoTerm)> = BTreeSet::new();
    for ((f, g, s), &(fwd, fwd_var)) in &dir_map {
        if out.len() >= 24 {
            break;
        }
        if let Some(&(bwd, bwd_var)) = dir_map.get(&(g.clone(), f.clone(), *s)) {
            let pair_key = if f <= g {
                (f.clone(), g.clone())
            } else {
                (g.clone(), f.clone())
            };
            if !emitted.insert(pair_key) {
                continue;
            }
            let (_, diff_sym, _) = ho.ext_diff[s];
            let dist = arena
                .get(fwd)
                .deriv_dist
                .min(arena.get(bwd).deriv_dist);
            out.push(arena.alloc(
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::Eq(f.clone(), g.clone()),
                }],
                StepOrigin::PosPredExt {
                    fwd,
                    bwd,
                    fwd_var,
                    bwd_var,
                    diff_sym,
                },
                0,
                dist,
            ));
        }
    }
    out
}

/// Vampire `NegativeExtensionality` (`s ≠_{A→B} t ∨ C ⊢ s @ d ≠_B t @ d ∨ C`,
/// or `±(s@d) ∨ ±(t@d) ∨ C` when `B == Prop` without FOOL).
/// Processes up to 3 selected literals per given clause for completeness under `AllNegative`/`Maximal`.
pub(super) fn neg_ext_inferences(
    cid: ClauseId,
    sel: &[usize],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.ext_diff.is_empty() {
        return;
    }
    let hits = {
        let cl = arena.get(cid);
        if cl.lits.len() > 6 {
            return;
        }
        let mut found = Vec::new();
        for &idx in sel {
            if found.len() >= 3 {
                break;
            }
            let lit = &cl.lits[idx];
            if lit.positive {
                continue;
            }
            let FoAtom::Eq(l, r) = &lit.atom else {
                continue;
            };
            if l == r || (matches!(l, FoTerm::Var(_)) && matches!(r, FoTerm::Var(_))) {
                continue;
            }
            if l.weight() + r.weight() > 48 {
                continue;
            }
            let s = term_sort(l, sym_sorts);
            let Some(&(ho_sym, diff_sym, cod_is_prop)) = ho.ext_diff.get(&s) else {
                continue;
            };
            found.push((idx, l.clone(), r.clone(), ho_sym, diff_sym, cod_is_prop, cl.deriv_dist));
        }
        found
    };
    if hits.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (idx, l, r, ho_sym, diff_sym, cod_is_prop, dist) in hits {
        let d = FoTerm::app(diff_sym, vec![l.clone(), r.clone()]);
        let ld = FoTerm::app(ho_sym, vec![l.clone(), d.clone()]);
        let rd = FoTerm::app(ho_sym, vec![r.clone(), d.clone()]);
        if !cod_is_prop || fool.is_some() {
            let mut nl = base_lits.clone();
            nl[idx] = FoLit {
                positive: false,
                atom: FoAtom::Eq(ld.clone(), rd.clone()),
            };
            let first_cid = arena.alloc(
                nl.clone(),
                StepOrigin::NegExt {
                    parent: cid,
                    lit_idx: idx,
                    diff_sym,
                    prop_branch: None,
                },
                age,
                dist,
            );
            out.push(first_cid);

            // Multi-arg `NegExt` eager spine unwinding (curried arrow disequalities of arity
            // `k = 2..=3`, e.g. `f ≠_{A1→(A2→B)} g`): immediately chain 0-TCB `StepOrigin::NegExt`
            // steps down to the base codomain so `f @ sk_1 @ sk_2 ≠ g @ sk_1 @ sk_2` is available
            // without waiting multiple passive-queue rounds!
            let mut cur_cid = first_cid;
            let mut cur_l = ld;
            let mut cur_r = rd;
            for _ in 0..2 {
                if cur_l.weight() + cur_r.weight() > 96 {
                    break;
                }
                let next_sort = term_sort(&cur_l, sym_sorts);
                let Some(&(next_ho, next_diff, next_is_prop)) = ho.ext_diff.get(&next_sort) else {
                    break;
                };
                let next_d = FoTerm::app(next_diff, vec![cur_l.clone(), cur_r.clone()]);
                if !next_is_prop || fool.is_some() {
                    let next_l = FoTerm::app(next_ho, vec![cur_l, next_d.clone()]);
                    let next_r = FoTerm::app(next_ho, vec![cur_r, next_d]);
                    nl[idx] = FoLit {
                        positive: false,
                        atom: FoAtom::Eq(next_l.clone(), next_r.clone()),
                    };
                    let next_cid = arena.alloc(
                        nl.clone(),
                        StepOrigin::NegExt {
                            parent: cur_cid,
                            lit_idx: idx,
                            diff_sym: next_diff,
                            prop_branch: None,
                        },
                        age,
                        dist,
                    );
                    out.push(next_cid);
                    cur_cid = next_cid;
                    cur_l = next_l;
                    cur_r = next_r;
                } else {
                    let a_l = FoAtom::pred(next_ho, [cur_l, next_d.clone()]);
                    let a_r = FoAtom::pred(next_ho, [cur_r, next_d]);
                    for (branch, pos) in [(0u8, true), (1u8, false)] {
                        let mut prop_nl = Vec::with_capacity(base_lits.len() + 1);
                        for (j, lit) in base_lits.iter().enumerate() {
                            if j == idx {
                                prop_nl.push(FoLit {
                                    positive: pos,
                                    atom: a_l.clone(),
                                });
                                prop_nl.push(FoLit {
                                    positive: pos,
                                    atom: a_r.clone(),
                                });
                            } else {
                                prop_nl.push(lit.clone());
                            }
                        }
                        out.push(arena.alloc(
                            prop_nl,
                            StepOrigin::NegExt {
                                parent: cur_cid,
                                lit_idx: idx,
                                diff_sym: next_diff,
                                prop_branch: Some(branch),
                            },
                            age,
                            dist,
                        ));
                    }
                    break;
                }
            }
        } else {
            let a_l = FoAtom::pred(ho_sym, [l, d.clone()]);
            let a_r = FoAtom::pred(ho_sym, [r, d]);
            for (branch, pos) in [(0u8, true), (1u8, false)] {
                let mut nl = Vec::with_capacity(base_lits.len() + 1);
                for (j, lit) in base_lits.iter().enumerate() {
                    if j == idx {
                        nl.push(FoLit {
                            positive: pos,
                            atom: a_l.clone(),
                        });
                        nl.push(FoLit {
                            positive: pos,
                            atom: a_r.clone(),
                        });
                    } else {
                        nl.push(lit.clone());
                    }
                }
                out.push(arena.alloc(
                    nl,
                    StepOrigin::NegExt {
                        parent: cid,
                        lit_idx: idx,
                        diff_sym,
                        prop_branch: Some(branch),
                    },
                    age,
                    dist,
                ));
            }
        }
    }
}

/// Recursive bottom-up β-reduction for `var` bound to a K-combinator (`λz̄. val`) or
/// projection (`λz₁..zₙ. zₖ`), returning `(reduced_term, did_beta_reduce)`.
#[derive(Clone)]
enum TermBetaTarget<'a> {
    ConstVal(&'a FoTerm),
    Proj(usize),
}

fn beta_subst_term(
    term: &FoTerm,
    var: VarId,
    arity: usize,
    raw_binding: &FoTerm,
    target: &TermBetaTarget<'_>,
    ho: &HoMeta,
) -> (FoTerm, bool) {
    if !term.contains_var(var) {
        return (term.clone(), false);
    }
    match term {
        FoTerm::Var(v) if *v == var => (raw_binding.clone(), false),
        FoTerm::Var(_) => (term.clone(), false),
        FoTerm::App(sym, args) => {
            // Check if this is an `arity`-step `HoApp` application headed by `var`.
            if arity == 1 && args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
                if matches!(args[0], FoTerm::Var(v) if v == var) {
                    let (a0, _) = beta_subst_term(&args[1], var, arity, raw_binding, target, ho);
                    let reduced = match target {
                        TermBetaTarget::ConstVal(val) => (*val).clone(),
                        TermBetaTarget::Proj(0) => a0,
                        _ => unreachable!(),
                    };
                    return (reduced, true);
                }
            } else if arity == 2 && args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
                if let FoTerm::App(sym_in, args_in) = &args[0] {
                    if args_in.len() == 2
                        && ho.ho_app_by_sym.contains_key(sym_in)
                        && matches!(args_in[0], FoTerm::Var(v) if v == var)
                    {
                        let (a0, _) =
                            beta_subst_term(&args_in[1], var, arity, raw_binding, target, ho);
                        let (a1, _) =
                            beta_subst_term(&args[1], var, arity, raw_binding, target, ho);
                        let reduced = match target {
                            TermBetaTarget::ConstVal(val) => (*val).clone(),
                            TermBetaTarget::Proj(0) => a0,
                            TermBetaTarget::Proj(1) => a1,
                            _ => unreachable!(),
                        };
                        return (reduced, true);
                    }
                }
            }
            let mut changed_beta = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args.iter() {
                let (na, cb) = beta_subst_term(a, var, arity, raw_binding, target, ho);
                changed_beta |= cb;
                new_args.push(na);
            }
            (FoTerm::app(*sym, new_args), changed_beta)
        }
    }
}

fn beta_subst_atom(
    atom: &FoAtom,
    var: VarId,
    arity: usize,
    raw_binding: &FoTerm,
    target: &TermBetaTarget<'_>,
    ho: &HoMeta,
) -> (FoAtom, bool) {
    match atom {
        FoAtom::Eq(l, r) => {
            let (nl, bl) = beta_subst_term(l, var, arity, raw_binding, target, ho);
            let (nr, br) = beta_subst_term(r, var, arity, raw_binding, target, ho);
            (FoAtom::Eq(nl, nr), bl || br)
        }
        FoAtom::Pred(p, args) => {
            let mut changed_beta = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args.iter() {
                let (na, cb) = beta_subst_term(a, var, arity, raw_binding, target, ho);
                changed_beta |= cb;
                new_args.push(na);
            }
            (FoAtom::pred(*p, new_args), changed_beta)
        }
    }
}

/// Vampire `ImitateProject` (K-combinator `λz̄. r` and projections `λz̄. zₖ`) on selected
/// negative flex-rigid equalities `F @ s₁..sₙ ≠ r ∨ C` (`n ∈ {1, 2}`).
pub(super) fn imitate_project_inferences(
    cid: ClauseId,
    sel: &[usize],
    ho: &HoMeta,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.const_k1.is_empty()
        && ho.const_k2.is_empty()
        && ho.proj1.is_empty()
        && ho.proj2.is_empty()
    {
        return;
    }
    let plans = {
        let cl = arena.get(cid);
        if cl.lits.len() > 6 || cl.age > 16 {
            return;
        }
        let mut cands: Vec<(VarId, usize, FoTerm, TermBetaTargetOwned, u8)> = Vec::new();
        for &idx in sel {
            if cands.len() >= 3 {
                break;
            }
            let lit = &cl.lits[idx];
            if lit.positive {
                continue;
            }
            let FoAtom::Eq(l, r) = &lit.atom else {
                continue;
            };
            let flex_rigid = match (extract_term_var_app(l, ho), extract_term_var_app(r, ho)) {
                (Some(al), None) if al.len <= 2 && !matches!(r, FoTerm::Var(v) if *v == al.var) => {
                    Some((al, r))
                }
                (None, Some(ar)) if ar.len <= 2 && !matches!(l, FoTerm::Var(v) if *v == ar.var) => {
                    Some((ar, l))
                }
                _ => None,
            };
            let Some((flex, rigid)) = flex_rigid else {
                continue;
            };
            let v = flex.var;
            if flex.iter_args().any(|a| a.contains_var(v)) {
                continue;
            }
            // 1. K-combinator `F := λz̄. rigid` (when `v ∉ fv(rigid)` and `rigid` is compact).
            if !rigid.contains_var(v) && rigid.weight() <= 16 {
                let ck_opt = match flex.len {
                    1 => ho.const_k1.get(&v.sort()).copied(),
                    2 => ho.const_k2.get(&v.sort()).copied(),
                    _ => None,
                };
                if let Some(ck_sym) = ck_opt {
                    cands.push((
                        v,
                        flex.len,
                        FoTerm::app(ck_sym, vec![rigid.clone()]),
                        TermBetaTargetOwned::ConstVal(rigid.clone()),
                        cl.deriv_dist,
                    ));
                }
            }
            // 2. Projections `F := λz̄. zₖ`.
            match flex.len {
                1 => {
                    if let Some(&p_sym) = ho.proj1.get(&v.sort()) {
                        cands.push((
                            v,
                            1,
                            FoTerm::constant(p_sym),
                            TermBetaTargetOwned::Proj(0),
                            cl.deriv_dist,
                        ));
                    }
                }
                2 => {
                    if let Some(&(p0, p1)) = ho.proj2.get(&v.sort()) {
                        if let Some(sym) = p0 {
                            cands.push((
                                v,
                                2,
                                FoTerm::constant(sym),
                                TermBetaTargetOwned::Proj(0),
                                cl.deriv_dist,
                            ));
                        }
                        if let Some(sym) = p1 {
                            cands.push((
                                v,
                                2,
                                FoTerm::constant(sym),
                                TermBetaTargetOwned::Proj(1),
                                cl.deriv_dist,
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
        cands.truncate(3);
        cands
    };

    if plans.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (v, arity, raw_binding, target_owned, dist) in plans {
        let target = match &target_owned {
            TermBetaTargetOwned::ConstVal(t) => TermBetaTarget::ConstVal(t),
            TermBetaTargetOwned::Proj(k) => TermBetaTarget::Proj(*k),
        };
        let mut new_lits = Vec::with_capacity(base_lits.len());
        let mut actions = Vec::with_capacity(base_lits.len());
        let mut is_taut = false;
        let mut any_reduced = false;
        for lit in &base_lits {
            let (new_atom, did_beta) = beta_subst_atom(&lit.atom, v, arity, &raw_binding, &target, ho);
            any_reduced |= did_beta;
            if let FoAtom::Eq(a, b) = &new_atom {
                if a == b {
                    if lit.positive {
                        is_taut = true;
                        break;
                    }
                    actions.push(HoLitAction::DeleteEqRefl);
                    continue;
                }
            }
            let c_idx = new_lits.len();
            new_lits.push(FoLit {
                positive: lit.positive,
                atom: new_atom,
            });
            actions.push(if did_beta {
                HoLitAction::BetaSame(c_idx)
            } else {
                HoLitAction::Keep(c_idx)
            });
        }
        if is_taut || !any_reduced {
            continue;
        }
        let mut subst = FoSubst::new();
        subst.bind(v, raw_binding);
        out.push(arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: cid,
                subst,
                actions,
            })),
            age,
            dist,
        ));
    }
}

enum TermBetaTargetOwned {
    ConstVal(FoTerm),
    Proj(usize),
}

#[derive(Clone, Copy)]
enum PrimPredKind {
    ConstTrue,
    ConstFalse,
    PropId,
    PropNot,
    Eq2,
    Neq2,
}

/// Vampire pragmatic `PrimitiveInstantiation` (0-parameter closed templates):
/// - Shielded `P` (occurs both as `±(P @ s̄)` and inside an argument `H(P)`): `λz̄. ⊤`, `λz̄. ⊥`
/// - `Prop → Prop`: `λz. z`, `λz. ¬z`
/// - `A → A → Prop`: `λz₁ z₂. z₁ = z₂`, `λz₁ z₂. z₁ ≠ z₂`
pub(super) fn prim_inst_inferences(
    cid: ClauseId,
    sel: &[usize],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
    age: u32,
    out: &mut Vec<ClauseId>,
) {
    if ho.pred_consts.is_empty() && ho.prim_prop1.is_none() && ho.prim_eq2.is_empty() {
        return;
    }
    let plans = {
        let cl = arena.get(cid);
        if cl.lits.len() > 6 || cl.age > 12 {
            return;
        }
        let mut seen_vars: Vec<VarId> = Vec::new();
        let mut res: Vec<(VarId, usize, SymId, PrimPredKind, u8)> = Vec::new();
        for &idx in sel {
            if res.len() >= 4 {
                break;
            }
            let Some(app) = extract_pred_var_app(&cl.lits[idx].atom, ho, fool) else {
                continue;
            };
            let v = app.var;
            if app.len == 0 || app.len > 2 || seen_vars.contains(&v) {
                continue;
            }
            if app.iter_args().any(|a| a.contains_var(v)) {
                continue;
            }
            seen_vars.push(v);

            // Detect whether `v` is shielded (appears outside top-level `P @ s̄` atoms).
            let mut shielded = false;
            for lit in &cl.lits {
                if let Some(a2) = extract_pred_var_app(&lit.atom, ho, fool) {
                    if a2.var == v {
                        if a2.iter_args().any(|a| a.contains_var(v)) {
                            shielded = true;
                            break;
                        }
                        continue;
                    }
                }
                if atom_contains_var(&lit.atom, v) {
                    shielded = true;
                    break;
                }
            }

            if shielded {
                if let Some(&(c_true, c_false)) = ho.pred_consts.get(&v.sort()) {
                    res.push((v, app.len, c_true, PrimPredKind::ConstTrue, cl.deriv_dist));
                    res.push((v, app.len, c_false, PrimPredKind::ConstFalse, cl.deriv_dist));
                }
            }
            if app.len == 1 {
                if let Some((ps, id_sym, not_sym)) = ho.prim_prop1 {
                    if v.sort() == ps {
                        res.push((v, 1, id_sym, PrimPredKind::PropId, cl.deriv_dist));
                        res.push((v, 1, not_sym, PrimPredKind::PropNot, cl.deriv_dist));
                    }
                }
            } else if app.len == 2 {
                if let Some(&(eq2_sym, neq2_sym)) = ho.prim_eq2.get(&v.sort()) {
                    res.push((v, 2, eq2_sym, PrimPredKind::Eq2, cl.deriv_dist));
                    res.push((v, 2, neq2_sym, PrimPredKind::Neq2, cl.deriv_dist));
                }
            }
        }
        res.truncate(4);
        res
    };

    if plans.is_empty() {
        return;
    }
    let base_lits = arena.get(cid).lits.clone();
    for (v, arity, tpl_sym, kind, dist) in plans {
        let raw_binding = FoTerm::constant(tpl_sym);
        let mut subst = FoSubst::new();
        subst.bind(v, raw_binding.clone());
        let mut new_lits = Vec::with_capacity(base_lits.len());
        let mut actions = Vec::with_capacity(base_lits.len());
        let mut is_taut = false;
        let mut any_reduced = false;
        let mut valid = true;

        for lit in &base_lits {
            if let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) {
                if app.var == v && app.len == arity {
                    any_reduced = true;
                    // Apply plain substitution inside argument terms first (handles `P @ (H(P))`).
                    let a0 = subst.apply_term(app.arg(0));
                    let a1_opt = (arity == 2).then(|| subst.apply_term(app.arg(1)));
                    match kind {
                        PrimPredKind::ConstTrue => {
                            if lit.positive {
                                is_taut = true;
                                break;
                            }
                            actions.push(HoLitAction::DeleteTrue);
                        }
                        PrimPredKind::ConstFalse => {
                            if !lit.positive {
                                is_taut = true;
                                break;
                            }
                            actions.push(HoLitAction::DeleteFalse);
                        }
                        PrimPredKind::PropId => {
                            let Some(fs) = fool else {
                                valid = false;
                                break;
                            };
                            let c_idx = new_lits.len();
                            new_lits.push(FoLit {
                                positive: lit.positive,
                                atom: FoAtom::pred(fs.prop_true, [a0]),
                            });
                            actions.push(HoLitAction::BetaSame(c_idx));
                        }
                        PrimPredKind::PropNot => {
                            let Some(fs) = fool else {
                                valid = false;
                                break;
                            };
                            let c_idx = new_lits.len();
                            new_lits.push(FoLit {
                                positive: !lit.positive,
                                atom: FoAtom::pred(fs.prop_true, [a0]),
                            });
                            actions.push(HoLitAction::BetaFlip(c_idx));
                        }
                        PrimPredKind::Eq2 => {
                            let a1 = a1_opt.unwrap();
                            if a0 == a1 {
                                if lit.positive {
                                    is_taut = true;
                                    break;
                                }
                                actions.push(HoLitAction::DeletePredRefl(a0));
                            } else {
                                let c_idx = new_lits.len();
                                new_lits.push(FoLit {
                                    positive: lit.positive,
                                    atom: FoAtom::Eq(a0, a1),
                                });
                                actions.push(HoLitAction::BetaSame(c_idx));
                            }
                        }
                        PrimPredKind::Neq2 => {
                            let a1 = a1_opt.unwrap();
                            if a0 == a1 {
                                if !lit.positive {
                                    is_taut = true;
                                    break;
                                }
                                actions.push(HoLitAction::DeletePredNotRefl(a0));
                            } else {
                                let c_idx = new_lits.len();
                                new_lits.push(FoLit {
                                    positive: !lit.positive,
                                    atom: FoAtom::Eq(a0, a1),
                                });
                                actions.push(HoLitAction::BetaFlip(c_idx));
                            }
                        }
                    }
                    continue;
                }
            }
            // Non-top-level occurrence (e.g. `H(P)` or `f(P @ a)`): apply pure substitution
            // (and β-reduce `HoApp(P, a)` to `⊤`/`⊥`/`a` in FOOL term position when sound).
            let (new_atom, did_beta) = match (kind, fool) {
                (PrimPredKind::ConstTrue, Some(fs)) => {
                    let top = FoTerm::constant(fs.top_sym);
                    beta_subst_atom(
                        &lit.atom,
                        v,
                        arity,
                        &raw_binding,
                        &TermBetaTarget::ConstVal(&top),
                        ho,
                    )
                }
                (PrimPredKind::ConstFalse, Some(fs)) => {
                    let bot = FoTerm::constant(fs.bot_sym);
                    beta_subst_atom(
                        &lit.atom,
                        v,
                        arity,
                        &raw_binding,
                        &TermBetaTarget::ConstVal(&bot),
                        ho,
                    )
                }
                (PrimPredKind::PropId, Some(_)) => beta_subst_atom(
                    &lit.atom,
                    v,
                    arity,
                    &raw_binding,
                    &TermBetaTarget::Proj(0),
                    ho,
                ),
                _ => (subst.apply_atom(&lit.atom), false),
            };
            let c_idx = new_lits.len();
            new_lits.push(FoLit {
                positive: lit.positive,
                atom: new_atom,
            });
            actions.push(if did_beta {
                HoLitAction::BetaSame(c_idx)
            } else {
                HoLitAction::Keep(c_idx)
            });
        }
        if !valid || is_taut || !any_reduced {
            continue;
        }
        out.push(arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: cid,
                subst,
                actions,
            })),
            age,
            dist,
        ));
    }
}

// ---------------------------------------------------------------------------
// Vampire `Choice.cpp`-style On-Demand Hilbert Choice Instantiation (0-TCB)
// ---------------------------------------------------------------------------

const MAX_CHOICE_INSTS_TOTAL: usize = 64;
const MAX_CHOICE_SET_WEIGHT: usize = 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ChoicePattern {
    /// Direct unary choice operator `eps(P)`.
    Direct(SymId),
    /// Curried choice operator `HoApp(eps_const, P)` where `eps_const` is ground.
    Curried { ho_sym: SymId, head: FoTerm },
}

#[derive(Clone, Debug)]
pub(super) struct ChoiceAxiom {
    pub cid: ClauseId,
    pub pred_var: VarId,
    pub pattern: ChoicePattern,
    pub max_var: u32,
    pub deriv_dist: u8,
}

/// Detect unguarded (`¬P @ X ∨ P @ (eps P)`) and guarded (`¬g(X) ∨ ... ∨ ¬P @ X ∨ P @ (eps P)`)
/// Hilbert choice axioms among age-0 input clauses.
pub(super) fn detect_choice_axiom(
    cid: ClauseId,
    cl: &FoClause,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
) -> Option<ChoiceAxiom> {
    if cl.age != 0 || !(2..=4).contains(&cl.lits.len()) || ho.ho_app_by_sym.is_empty() {
        return None;
    }
    let mut neg_app: Option<(usize, VarId, VarId)> = None;
    let mut pos_app: Option<(usize, VarId, ChoicePattern)> = None;

    for (idx, lit) in cl.lits.iter().enumerate() {
        let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) else {
            continue;
        };
        if app.len != 1 {
            continue;
        }
        let p = app.var;
        let arg = app.arg(0);
        if !lit.positive {
            if let FoTerm::Var(x) = arg {
                if *x != p && neg_app.is_none() {
                    neg_app = Some((idx, p, *x));
                }
            }
        } else if let FoTerm::App(sym, args) = arg {
            let pat = if args.len() == 1
                && !ho.ho_app_by_sym.contains_key(sym)
                && matches!(&args[0], FoTerm::Var(v) if *v == p)
            {
                Some(ChoicePattern::Direct(*sym))
            } else if args.len() == 2
                && ho.ho_app_by_sym.contains_key(sym)
                && args[0].is_ground()
                && matches!(&args[1], FoTerm::Var(v) if *v == p)
            {
                Some(ChoicePattern::Curried {
                    ho_sym: *sym,
                    head: args[0].clone(),
                })
            } else {
                None
            };
            if let Some(pat) = pat {
                if pos_app.is_none() {
                    pos_app = Some((idx, p, pat));
                }
            }
        }
    }
    let (neg_idx, p1, x_var) = neg_app?;
    let (pos_idx, p2, pattern) = pos_app?;
    if p1 != p2 {
        return None;
    }
    // Every remaining literal (if guarded) must be negative and only reference `{p1, x_var}`.
    let mut all_vars = BTreeSet::new();
    for (idx, lit) in cl.lits.iter().enumerate() {
        if idx == neg_idx || idx == pos_idx {
            continue;
        }
        if lit.positive {
            return None;
        }
        all_vars.clear();
        lit.collect_vars(&mut all_vars);
        if all_vars.is_empty() || all_vars.iter().any(|&v| v != p1 && v != x_var) {
            return None;
        }
    }
    Some(ChoiceAxiom {
        cid,
        pred_var: p1,
        pattern,
        max_var: cl.max_var(),
        deriv_dist: cl.deriv_dist,
    })
}

fn collect_choice_sets_in_term<'a>(
    term: &'a FoTerm,
    axioms: &[ChoiceAxiom],
    out: &mut Vec<(usize, &'a FoTerm)>,
) {
    let FoTerm::App(sym, args) = term else {
        return;
    };
    for (ax_i, ax) in axioms.iter().enumerate() {
        let matched = match &ax.pattern {
            ChoicePattern::Direct(eps_sym) if *sym == *eps_sym && args.len() == 1 => Some(&args[0]),
            ChoicePattern::Curried { ho_sym, head }
                if *sym == *ho_sym && args.len() == 2 && args[0] == *head =>
            {
                Some(&args[1])
            }
            _ => None,
        };
        if let Some(set_term) = matched {
            if !matches!(set_term, FoTerm::Var(_)) && set_term.weight() <= MAX_CHOICE_SET_WEIGHT {
                out.push((ax_i, set_term));
            }
        }
    }
    for a in args {
        collect_choice_sets_in_term(a, axioms, out);
    }
}

/// Canonicalize free variables of `term` to `0, 1, ...` in left-to-right order so
/// α-equivalent non-ground predicate terms deduplicate cleanly in `seen_choice_insts`.
/// Returns `(canonical_term, next_var_count)`.
fn alpha_canon_term(term: &FoTerm) -> (FoTerm, u32) {
    fn go(t: &FoTerm, map: &mut Vec<(VarId, VarId)>, next: &mut u32) -> FoTerm {
        if t.is_ground() {
            return t.clone();
        }
        match t {
            FoTerm::Var(v) => {
                for &(old, new) in map.iter() {
                    if old == *v {
                        return FoTerm::Var(new);
                    }
                }
                let nv = VarId::new(*next, v.sort());
                *next += 1;
                map.push((*v, nv));
                FoTerm::Var(nv)
            }
            FoTerm::App(sym, args) => {
                let na: Vec<FoTerm> = args.iter().map(|a| go(a, map, next)).collect();
                FoTerm::app(*sym, na)
            }
        }
    }
    let mut map = Vec::new();
    let mut next = 0u32;
    let canon = go(term, &mut map, &mut next);
    (canon, next)
}

/// Vampire `Choice.cpp`: whenever a given clause mentions `eps(set)` for a non-variable
/// predicate term `set`, instantiate the corresponding Hilbert choice axiom with `{P -> set}`
/// (deduplicated modulo α-renaming across the pass, 0-TCB via `StepOrigin::HoBetaSubst`).
#[allow(clippy::too_many_arguments)]
pub(super) fn choice_inferences(
    given_id: ClauseId,
    axioms: &[ChoiceAxiom],
    seen: &mut std::collections::HashSet<(usize, FoTerm)>,
    sym_sorts: &[u16],
    age: u32,
    max_arena: usize,
    arena: &mut ClauseArena,
    out: &mut Vec<ClauseId>,
) {
    if axioms.is_empty() || seen.len() >= MAX_CHOICE_INSTS_TOTAL {
        return;
    }
    let to_inst: Vec<(usize, FoTerm, u32)> = {
        let cl = arena.get(given_id);
        let mut raw_hits: Vec<(usize, &FoTerm)> = Vec::new();
        for lit in &cl.lits {
            match &lit.atom {
                FoAtom::Pred(_, args) => {
                    for a in args {
                        collect_choice_sets_in_term(a, axioms, &mut raw_hits);
                    }
                }
                FoAtom::Eq(l, r) => {
                    collect_choice_sets_in_term(l, axioms, &mut raw_hits);
                    collect_choice_sets_in_term(r, axioms, &mut raw_hits);
                }
            }
        }
        let mut unique = Vec::new();
        for (ax_i, set_t) in raw_hits {
            if seen.len() >= MAX_CHOICE_INSTS_TOTAL || unique.len() >= 8 {
                break;
            }
            if !sym_sorts.is_empty() && term_sort(set_t, sym_sorts) != axioms[ax_i].pred_var.sort() {
                continue;
            }
            let (canon, set_max) = alpha_canon_term(set_t);
            if seen.insert((ax_i, canon.clone())) {
                unique.push((ax_i, canon, set_max));
            }
        }
        unique
    };
    for (ax_i, set_t, set_max) in to_inst {
        if arena.len() >= max_arena {
            break;
        }
        let ax = &axioms[ax_i];
        let set_shifted = if set_max == 0 {
            set_t
        } else {
            if ax.max_var.saturating_add(set_max) > super::term::VAR_ID_MASK {
                continue;
            }
            set_t.rename(ax.max_var)
        };
        let mut subst = FoSubst::new();
        subst.bind(ax.pred_var, set_shifted);
        let mut new_lits: Vec<FoLit> = arena
            .get(ax.cid)
            .lits
            .iter()
            .map(|l| subst.apply_lit(l))
            .collect();
        super::calculus::compact_vars_in_place(&mut new_lits, &mut subst);
        let actions: Vec<HoLitAction> = (0..new_lits.len()).map(HoLitAction::Keep).collect();
        out.push(arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: ax.cid,
                subst,
                actions,
            })),
            age,
            ax.deriv_dist,
        ));
    }
}

// ---------------------------------------------------------------------------
// On-Demand Guarded Higher-Order Congruence Quarantine (0-TCB)
// ---------------------------------------------------------------------------

const MAX_CONG_GROUPS: usize = 64;
const MAX_CONG_INSTS_TOTAL: usize = 64;
const MAX_CONG_ARG_WEIGHT: usize = 24;
const MAX_CONG_OBSERVED_PER_HEAD: usize = 12;

struct CongClauseEntry {
    cid: ClauseId,
    max_var: u32,
    deriv_dist: u8,
    /// For each `diff_pos` in the group: `(u_var, v_var)`. In predicate form, `u_var` occurs
    /// in the negative literal `¬H(...)` and `v_var` occurs in the positive literal `+H(...)`.
    diff_vars: Vec<(VarId, VarId)>,
    /// `(arg_pos, var)` for non-differing argument positions.
    shared_vars: Vec<(usize, VarId)>,
    /// Auxiliary Tseitin definition clause sharing the same `root_source`.
    aux: bool,
}

struct CongGroup {
    source: InputSource,
    head: SymId,
    arity: usize,
    is_pred: bool,
    diff_positions: Vec<usize>,
    clauses: Vec<CongClauseEntry>,
    aux_released: bool,
}

/// Quarantine table for guarded higher-order extensionality congruence axioms keyed by
/// rigid head `H` (same on-demand pattern as `ChoiceAxiom` / Vampire `er=filter`):
/// clauses stay out of active/passive queues until saturation activates a negative equality
/// `H(ā, s, b̄) ≠ H(ā, t, b̄)`, opposite-polarity `±H(ā, s, b̄)` / `∓H(ā, t, b̄)`, or two
/// distinct `H(...)` subterms with matching context arguments, then instantiates concrete
/// function arguments via 0-TCB `StepOrigin::HoBetaSubst`.
#[derive(Default)]
pub(super) struct GuardedCongTable {
    groups: Vec<CongGroup>,
    by_head: std::collections::HashMap<SymId, Vec<usize>>,
    is_cong_head: Vec<bool>,
    has_func_group: bool,
    pred_feature_mask: u64,
    seen_insts: std::collections::HashSet<(usize, Vec<FoTerm>)>,
    observed_terms: std::collections::HashMap<SymId, Vec<Vec<FoTerm>>>,
    observed_pos_preds: std::collections::HashMap<SymId, Vec<Vec<FoTerm>>>,
    observed_neg_preds: std::collections::HashMap<SymId, Vec<Vec<FoTerm>>>,
}

#[inline]
fn pred_sym_feature_bits(sym: SymId) -> u64 {
    let b_pos = (sym.0.wrapping_mul(2654435761) % 62) as u64;
    let b_neg = ((sym.0.wrapping_mul(2654435761) ^ 31) % 62) as u64;
    (1u64 << b_pos) | (1u64 << b_neg)
}

fn alpha_canon_terms(terms: &[FoTerm]) -> (Vec<FoTerm>, u32) {
    fn go(t: &FoTerm, map: &mut Vec<(VarId, VarId)>, next: &mut u32) -> FoTerm {
        if t.is_ground() {
            return t.clone();
        }
        match t {
            FoTerm::Var(v) => {
                for &(old, new) in map.iter() {
                    if old == *v {
                        return FoTerm::Var(new);
                    }
                }
                let nv = VarId::new(*next, v.sort());
                *next += 1;
                map.push((*v, nv));
                FoTerm::Var(nv)
            }
            FoTerm::App(sym, args) => {
                let na: Vec<FoTerm> = args.iter().map(|a| go(a, map, next)).collect();
                FoTerm::app(*sym, na)
            }
        }
    }
    let mut map = Vec::new();
    let mut next = 0u32;
    let out = terms.iter().map(|t| go(t, &mut map, &mut next)).collect();
    (out, next)
}

fn extract_var_app_args(args: &[FoTerm]) -> Option<Vec<VarId>> {
    if args.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        let FoTerm::Var(v) = a else {
            return None;
        };
        out.push(*v);
    }
    Some(out)
}

fn match_cong_var_pair(
    a_vars: &[VarId],
    b_vars: &[VarId],
) -> Option<(Vec<usize>, Vec<(VarId, VarId)>, Vec<(usize, VarId)>)> {
    if a_vars.len() != b_vars.len() || a_vars.is_empty() {
        return None;
    }
    let mut diff_positions = Vec::new();
    let mut diff_vars = Vec::new();
    let mut shared_vars = Vec::new();
    for (pos, (&u, &v)) in a_vars.iter().zip(b_vars.iter()).enumerate() {
        if u != v {
            if u.sort() != v.sort() || diff_positions.len() >= 3 {
                return None;
            }
            diff_positions.push(pos);
            diff_vars.push((u, v));
        } else {
            shared_vars.push((pos, u));
        }
    }
    if diff_positions.is_empty() {
        return None;
    }
    Some((diff_positions, diff_vars, shared_vars))
}

fn unwrap_pred_app<'a>(
    atom: &'a FoAtom,
    fool: Option<FoolSyms>,
) -> Option<(SymId, &'a [FoTerm])> {
    let FoAtom::Pred(p, args) = atom else {
        return None;
    };
    if fool.is_some_and(|fs| *p == fs.prop_true) && args.len() == 1 {
        if let FoTerm::App(h, hargs) = &args[0] {
            return Some((*h, hargs.as_slice()));
        }
        return None;
    }
    Some((*p, args.as_slice()))
}

impl GuardedCongTable {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Inspect an age-0 clause from a pre-CNF tagged congruence axiom source and quarantine it.
    /// Returns `true` iff the clause was absorbed into the quarantine table.
    pub(super) fn register_clause(
        &mut self,
        root_source: InputSource,
        source: InputSource,
        cid: ClauseId,
        cl: &FoClause,
        fool: Option<FoolSyms>,
    ) -> bool {
        if cl.age != 0 || cl.lits.len() < 2 {
            return false;
        }
        // Auxiliary Tseitin definition clauses belonging to an already-quarantined congruence source.
        if matches!(source, InputSource::TseitinPos(_) | InputSource::TseitinNeg(_)) {
            let mut attached = false;
            for grp in &mut self.groups {
                if grp.source == root_source {
                    grp.clauses.push(CongClauseEntry {
                        cid,
                        max_var: cl.max_var(),
                        deriv_dist: cl.deriv_dist,
                        diff_vars: Vec::new(),
                        shared_vars: Vec::new(),
                        aux: true,
                    });
                    attached = true;
                }
            }
            return attached;
        }

        // 1. Equality conclusion form: `+Eq(H(ā), H(b̄))`
        let mut parsed: Option<(
            SymId,
            usize,
            bool,
            Vec<usize>,
            Vec<(VarId, VarId)>,
            Vec<(usize, VarId)>,
        )> = None;
        for lit in &cl.lits {
            if !lit.positive {
                continue;
            }
            if let FoAtom::Eq(FoTerm::App(h1, a1), FoTerm::App(h2, a2)) = &lit.atom {
                if h1 == h2 && a1.len() == a2.len() && !a1.is_empty() {
                    if let (Some(v1), Some(v2)) =
                        (extract_var_app_args(a1), extract_var_app_args(a2))
                    {
                        if let Some((dp, dv, sv)) = match_cong_var_pair(&v1, &v2) {
                            parsed = Some((*h1, a1.len(), false, dp, dv, sv));
                            break;
                        }
                    }
                }
            }
        }

        // 2. Predicate conclusion form: `¬H(ā) ∨ +H(b̄)` (including FOOL `±PropTrue(H(ā))`).
        if parsed.is_none() {
            'pred_scan: for (i, neg_lit) in cl.lits.iter().enumerate() {
                if neg_lit.positive {
                    continue;
                }
                let Some((hn, an)) = unwrap_pred_app(&neg_lit.atom, fool) else {
                    continue;
                };
                let Some(vn) = extract_var_app_args(an) else {
                    continue;
                };
                for (j, pos_lit) in cl.lits.iter().enumerate() {
                    if j == i || !pos_lit.positive {
                        continue;
                    }
                    let Some((hp, ap)) = unwrap_pred_app(&pos_lit.atom, fool) else {
                        continue;
                    };
                    if hp != hn || ap.len() != an.len() {
                        continue;
                    }
                    let Some(vp) = extract_var_app_args(ap) else {
                        continue;
                    };
                    if let Some((dp, dv, sv)) = match_cong_var_pair(&vn, &vp) {
                        parsed = Some((hn, an.len(), true, dp, dv, sv));
                        break 'pred_scan;
                    }
                }
            }
        }

        let Some((head, arity, is_pred, diff_positions, diff_vars, shared_vars)) = parsed else {
            return false;
        };

        let entry = CongClauseEntry {
            cid,
            max_var: cl.max_var(),
            deriv_dist: cl.deriv_dist,
            diff_vars,
            shared_vars,
            aux: false,
        };
        if let Some(grp_idx) = self.groups.iter().position(|g| {
            g.source == root_source
                && g.head == head
                && g.arity == arity
                && g.is_pred == is_pred
                && g.diff_positions == diff_positions
        }) {
            self.groups[grp_idx].clauses.push(entry);
            return true;
        }
        if self.groups.len() >= MAX_CONG_GROUPS {
            return false;
        }
        let grp_idx = self.groups.len();
        self.groups.push(CongGroup {
            source: root_source,
            head,
            arity,
            is_pred,
            diff_positions,
            clauses: vec![entry],
            aux_released: false,
        });
        self.by_head.entry(head).or_default().push(grp_idx);
        let h_idx = head.0 as usize;
        if h_idx >= self.is_cong_head.len() {
            self.is_cong_head.resize(h_idx + 1, false);
        }
        self.is_cong_head[h_idx] = true;
        if is_pred {
            self.pred_feature_mask |= pred_sym_feature_bits(head);
            if let Some(fs) = fool {
                self.pred_feature_mask |= pred_sym_feature_bits(fs.prop_true);
            }
        } else {
            self.has_func_group = true;
        }
        true
    }

    fn record_observed(
        map: &mut std::collections::HashMap<SymId, Vec<Vec<FoTerm>>>,
        head: SymId,
        args: &[FoTerm],
    ) {
        let vec = map.entry(head).or_default();
        if vec.len() >= MAX_CONG_OBSERVED_PER_HEAD
            || vec.iter().any(|existing| existing.as_slice() == args)
        {
            return;
        }
        vec.push(args.to_vec());
    }

    /// On-demand instantiation whenever an active given clause mentions a matching `H` conflict
    /// (`H(ā, s, b̄) ≠ H(ā, t, b̄)`, opposite-polarity `±H(ā, s, b̄)` / `∓H(ā, t, b̄)`, or two
    /// distinct `H(...)` subterms with matching shared arguments).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn derive_for_given(
        &mut self,
        given_id: ClauseId,
        given_sym_mask: u64,
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
        age: u32,
        max_arena: usize,
        arena: &mut ClauseArena,
        out: &mut Vec<ClauseId>,
    ) {
        if self.groups.is_empty()
            || self.seen_insts.len() >= MAX_CONG_INSTS_TOTAL
            || (!self.has_func_group && (given_sym_mask & self.pred_feature_mask) == 0)
        {
            return;
        }

        // Collect candidate `(group_idx, u_args, v_args)` pairs without holding arena borrow.
        let mut triggers: Vec<(usize, Vec<FoTerm>, Vec<FoTerm>)> = Vec::new();
        {
            let cl = arena.get(given_id);
            if cl.deriv_dist > 3 || cl.lits.len() > 8 {
                return;
            }
            let try_pair = |head: SymId,
                                u_args: &[FoTerm],
                                v_args: &[FoTerm],
                                want_pred: bool,
                                triggers: &mut Vec<(usize, Vec<FoTerm>, Vec<FoTerm>)>| {
                let Some(g_idxs) = self.by_head.get(&head) else {
                    return;
                };
                for &gi in g_idxs {
                    let g = &self.groups[gi];
                    if g.is_pred != want_pred
                        || u_args.len() != g.arity
                        || v_args.len() != g.arity
                    {
                        continue;
                    }
                    let mut ok = true;
                    let mut any_diff = false;
                    for pos in 0..g.arity {
                        if g.diff_positions.contains(&pos) {
                            if u_args[pos].weight() > MAX_CONG_ARG_WEIGHT
                                || v_args[pos].weight() > MAX_CONG_ARG_WEIGHT
                            {
                                ok = false;
                                break;
                            }
                            if u_args[pos] != v_args[pos] {
                                any_diff = true;
                            }
                        } else if u_args[pos] != v_args[pos]
                            || u_args[pos].weight() > MAX_CONG_ARG_WEIGHT
                        {
                            ok = false;
                            break;
                        }
                    }
                    if ok && any_diff && triggers.len() < 8 {
                        triggers.push((gi, u_args.to_vec(), v_args.to_vec()));
                    }
                }
            };

            let mut found_subterms: Vec<(SymId, &[FoTerm])> = Vec::new();
            fn scan_subterms<'a>(
                t: &'a FoTerm,
                is_cong_head: &[bool],
                out: &mut Vec<(SymId, &'a [FoTerm])>,
            ) {
                if let FoTerm::App(h, args) = t {
                    if !args.is_empty()
                        && is_cong_head.get(h.0 as usize).copied().unwrap_or(false)
                        && out.len() < 12
                    {
                        out.push((*h, args.as_slice()));
                    }
                    for a in args {
                        scan_subterms(a, is_cong_head, out);
                    }
                }
            }

            let is_cong_head = &self.is_cong_head;
            for lit in &cl.lits {
                match &lit.atom {
                    FoAtom::Eq(l, r) => {
                        if !lit.positive {
                            if let (FoTerm::App(h1, a1), FoTerm::App(h2, a2)) = (l, r) {
                                if h1 == h2
                                    && is_cong_head.get(h1.0 as usize).copied().unwrap_or(false)
                                {
                                    try_pair(
                                        *h1,
                                        a1.as_slice(),
                                        a2.as_slice(),
                                        false,
                                        &mut triggers,
                                    );
                                }
                            }
                        }
                        if self.has_func_group {
                            scan_subterms(l, is_cong_head, &mut found_subterms);
                            scan_subterms(r, is_cong_head, &mut found_subterms);
                        }
                    }
                    FoAtom::Pred(_, args) => {
                        if let Some((hp, pa)) = unwrap_pred_app(&lit.atom, fool) {
                            if is_cong_head.get(hp.0 as usize).copied().unwrap_or(false) {
                                let opp_list = if lit.positive {
                                    self.observed_neg_preds.get(&hp)
                                } else {
                                    self.observed_pos_preds.get(&hp)
                                };
                                if let Some(opps) = opp_list {
                                    for other in opps {
                                        let (u_a, v_a) = if lit.positive {
                                            (pa, other.as_slice())
                                        } else {
                                            (other.as_slice(), pa)
                                        };
                                        try_pair(hp, u_a, v_a, true, &mut triggers);
                                    }
                                }
                                if lit.positive {
                                    Self::record_observed(&mut self.observed_pos_preds, hp, pa);
                                } else {
                                    Self::record_observed(&mut self.observed_neg_preds, hp, pa);
                                }
                            }
                        }
                        if self.has_func_group {
                            for a in args {
                                scan_subterms(a, is_cong_head, &mut found_subterms);
                            }
                        }
                    }
                }
            }

            for (h, s_args) in found_subterms {
                if let Some(prev_list) = self.observed_terms.get(&h) {
                    for prev in prev_list {
                        try_pair(h, prev.as_slice(), s_args, false, &mut triggers);
                    }
                }
                Self::record_observed(&mut self.observed_terms, h, s_args);
            }
        }

        for (gi, u_args, v_args) in triggers {
            if self.seen_insts.len() >= MAX_CONG_INSTS_TOTAL || arena.len() >= max_arena {
                break;
            }
            let diff_positions = self.groups[gi].diff_positions.clone();
            let arity = self.groups[gi].arity;
            let mut key_terms = Vec::with_capacity(arity + diff_positions.len());
            for pos in 0..arity {
                if !diff_positions.contains(&pos) {
                    key_terms.push(u_args[pos].clone());
                }
            }
            // For equality congruence with >= 2 simultaneous differing arguments, orient the
            // WHOLE `(u_diff, v_diff)` tuple once lexicographically so `(u0,u1)/(v0,v1)` and
            // `(u0,v1)/(v0,u1)` never collide in `seen_insts`.
            let flip_whole = !self.groups[gi].is_pred
                && diff_positions
                    .iter()
                    .find_map(|&dp| match v_args[dp].cmp(&u_args[dp]) {
                        std::cmp::Ordering::Equal => None,
                        ord => Some(ord == std::cmp::Ordering::Less),
                    })
                    .unwrap_or(false);
            for &dp in &diff_positions {
                if flip_whole {
                    key_terms.push(v_args[dp].clone());
                    key_terms.push(u_args[dp].clone());
                } else {
                    key_terms.push(u_args[dp].clone());
                    key_terms.push(v_args[dp].clone());
                }
            }
            let (canon_key, _) = alpha_canon_terms(&key_terms);
            if !self.seen_insts.insert((gi, canon_key)) {
                continue;
            }

            // Build combined canonical `(u_args, v_args)` once so shared variables stay consistent.
            let mut combined = Vec::with_capacity(2 * arity);
            combined.extend(u_args);
            combined.extend(v_args);
            let (canon_all, tuple_max) = alpha_canon_terms(&combined);
            let (cu, cv) = canon_all.split_at(arity);

            let release_aux = !self.groups[gi].aux_released;
            self.groups[gi].aux_released = true;

            for entry in &self.groups[gi].clauses {
                if arena.len() >= max_arena {
                    break;
                }
                if entry.aux {
                    if release_aux {
                        let new_lits = arena.get(entry.cid).lits.clone();
                        let actions: Vec<HoLitAction> =
                            (0..new_lits.len()).map(HoLitAction::Keep).collect();
                        out.push(arena.alloc(
                            new_lits,
                            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                                parent: entry.cid,
                                subst: FoSubst::new(),
                                actions,
                            })),
                            age,
                            entry.deriv_dist,
                        ));
                    }
                    continue;
                }
                if entry.max_var.saturating_add(tuple_max) > super::term::VAR_ID_MASK {
                    continue;
                }
                let mut subst = FoSubst::new();
                let mut sorts_ok = true;
                for &(pos, svar) in &entry.shared_vars {
                    let val = if tuple_max == 0 {
                        cu[pos].clone()
                    } else {
                        cu[pos].rename(entry.max_var)
                    };
                    if !sym_sorts.is_empty() && term_sort(&val, sym_sorts) != svar.sort() {
                        sorts_ok = false;
                        break;
                    }
                    subst.bind(svar, val);
                }
                if !sorts_ok {
                    continue;
                }
                for (&dp, &(uvar, vvar)) in diff_positions.iter().zip(entry.diff_vars.iter()) {
                    let uval = if tuple_max == 0 {
                        cu[dp].clone()
                    } else {
                        cu[dp].rename(entry.max_var)
                    };
                    let vval = if tuple_max == 0 {
                        cv[dp].clone()
                    } else {
                        cv[dp].rename(entry.max_var)
                    };
                    if !sym_sorts.is_empty()
                        && (term_sort(&uval, sym_sorts) != uvar.sort()
                            || term_sort(&vval, sym_sorts) != vvar.sort())
                    {
                        sorts_ok = false;
                        break;
                    }
                    subst.bind(uvar, uval);
                    subst.bind(vvar, vval);
                }
                if !sorts_ok {
                    continue;
                }
                let mut new_lits: Vec<FoLit> = arena
                    .get(entry.cid)
                    .lits
                    .iter()
                    .map(|l| subst.apply_lit(l))
                    .collect();
                super::calculus::compact_vars_in_place(&mut new_lits, &mut subst);
                let actions: Vec<HoLitAction> =
                    (0..new_lits.len()).map(HoLitAction::Keep).collect();
                out.push(arena.alloc(
                    new_lits,
                    StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                        parent: entry.cid,
                        subst,
                        actions,
                    })),
                    age,
                    entry.deriv_dist,
                ));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// On-Demand Higher-Order Typing-Guard Quarantine (0-TCB)
// ---------------------------------------------------------------------------

const MAX_HO_TYPE_GROUPS: usize = 64;
const MAX_HO_TYPE_INSTS_TOTAL: usize = 64;
const MAX_HO_TYPE_INSTS_PER_GROUP: usize = 12;
const MAX_HO_TYPE_ARG_WEIGHT: usize = 24;

struct HoTypeClauseEntry {
    cid: ClauseId,
    max_var: u32,
    deriv_dist: u8,
    arg_vars: Vec<VarId>,
    aux: bool,
}

struct HoTypeGroup {
    source: InputSource,
    head: SymId,
    arity: usize,
    guard_pred: SymId,
    arrow_positions: Vec<usize>,
    clauses: Vec<HoTypeClauseEntry>,
    inst_count: usize,
    aux_released: bool,
}

/// Quarantine table for higher-order typing-guard axioms
/// `∀v̄. (... ∀x̄. G'(F_i @ x̄) ...) ⇒ G_out(H(v̄))` (0-TCB):
/// keeps Skolem-guard clauses out of active/passive queues until saturation activates either
/// a negative goal literal `¬G_out(H(s̄))` or a low-distance (`deriv_dist <= 3`) concrete
/// application `H(s̄)` with at least one non-variable arrow argument, then instantiates via
/// 0-TCB `StepOrigin::HoBetaSubst`.
#[derive(Default)]
pub(super) struct GuardedHoTypeTable {
    groups: Vec<HoTypeGroup>,
    by_head: std::collections::HashMap<SymId, Vec<usize>>,
    is_type_head: Vec<bool>,
    is_guard_pred: Vec<bool>,
    seen_insts: std::collections::HashSet<(usize, Vec<FoTerm>)>,
}

impl GuardedHoTypeTable {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Inspect an age-0 clause from a pre-CNF tagged HO typing-guard source and quarantine it.
    /// Returns `true` iff absorbed.
    pub(super) fn register_clause(
        &mut self,
        root_source: InputSource,
        source: InputSource,
        cid: ClauseId,
        cl: &FoClause,
        fool: Option<FoolSyms>,
    ) -> bool {
        if cl.age != 0 || cl.lits.len() < 2 {
            return false;
        }
        if matches!(source, InputSource::TseitinPos(_) | InputSource::TseitinNeg(_)) {
            let mut attached = false;
            for grp in &mut self.groups {
                if grp.source == root_source {
                    grp.clauses.push(HoTypeClauseEntry {
                        cid,
                        max_var: cl.max_var(),
                        deriv_dist: cl.deriv_dist,
                        arg_vars: Vec::new(),
                        aux: true,
                    });
                    attached = true;
                }
            }
            return attached;
        }

        let mut parsed: Option<(SymId, SymId, Vec<VarId>, Vec<usize>)> = None;
        for lit in &cl.lits {
            if !lit.positive {
                continue;
            }
            let Some((g_out, g_args)) = unwrap_pred_app(&lit.atom, fool) else {
                continue;
            };
            if g_args.len() != 1 {
                continue;
            }
            let FoTerm::App(head, h_args) = &g_args[0] else {
                continue;
            };
            if h_args.is_empty() || h_args.len() > 12 {
                continue;
            }
            let Some(arg_vars) = extract_var_app_args(h_args) else {
                continue;
            };
            // All argument variables must be distinct, with >= 1 arrow-sorted variable.
            let mut distinct = true;
            for i in 0..arg_vars.len() {
                if arg_vars[i + 1..].contains(&arg_vars[i]) {
                    distinct = false;
                    break;
                }
            }
            if !distinct {
                continue;
            }
            let arrow_positions: Vec<usize> = arg_vars
                .iter()
                .enumerate()
                .filter_map(|(pos, v)| {
                    let s = v.sort();
                    (s != super::term::SORT_SET && s != super::term::SORT_PROP).then_some(pos)
                })
                .collect();
            if arrow_positions.is_empty() {
                continue;
            }
            parsed = Some((*head, g_out, arg_vars, arrow_positions));
            break;
        }
        let Some((head, guard_pred, arg_vars, arrow_positions)) = parsed else {
            return false;
        };
        let arity = arg_vars.len();
        let entry = HoTypeClauseEntry {
            cid,
            max_var: cl.max_var(),
            deriv_dist: cl.deriv_dist,
            arg_vars,
            aux: false,
        };
        if let Some(gi) = self.groups.iter().position(|g| {
            g.source == root_source
                && g.head == head
                && g.arity == arity
                && g.guard_pred == guard_pred
        }) {
            self.groups[gi].clauses.push(entry);
            return true;
        }
        if self.groups.len() >= MAX_HO_TYPE_GROUPS {
            return false;
        }
        let gi = self.groups.len();
        self.groups.push(HoTypeGroup {
            source: root_source,
            head,
            arity,
            guard_pred,
            arrow_positions,
            clauses: vec![entry],
            inst_count: 0,
            aux_released: false,
        });
        self.by_head.entry(head).or_default().push(gi);
        let h_ix = head.0 as usize;
        if h_ix >= self.is_type_head.len() {
            self.is_type_head.resize(h_ix + 1, false);
        }
        self.is_type_head[h_ix] = true;
        let g_ix = guard_pred.0 as usize;
        if g_ix >= self.is_guard_pred.len() {
            self.is_guard_pred.resize(g_ix + 1, false);
        }
        self.is_guard_pred[g_ix] = true;
        true
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn derive_for_given(
        &mut self,
        given_id: ClauseId,
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
        age: u32,
        max_arena: usize,
        arena: &mut ClauseArena,
        out: &mut Vec<ClauseId>,
    ) {
        if self.groups.is_empty() || self.seen_insts.len() >= MAX_HO_TYPE_INSTS_TOTAL {
            return;
        }
        let mut triggers: Vec<(usize, Vec<FoTerm>)> = Vec::new();
        {
            let cl = arena.get(given_id);
            if cl.lits.len() > 10 {
                return;
            }
            let allow_subterms = cl.deriv_dist <= 3 && cl.lits.len() <= 8;
            let is_type_head = &self.is_type_head;
            let is_guard_pred = &self.is_guard_pred;

            let try_app = |head: SymId,
                           args: &[FoTerm],
                           req_guard: Option<SymId>,
                           require_nonvar_arrow: bool,
                           triggers: &mut Vec<(usize, Vec<FoTerm>)>| {
                let Some(g_idxs) = self.by_head.get(&head) else {
                    return;
                };
                for &gi in g_idxs {
                    if triggers.len() >= 8 {
                        return;
                    }
                    let g = &self.groups[gi];
                    if g.inst_count >= MAX_HO_TYPE_INSTS_PER_GROUP || args.len() != g.arity {
                        continue;
                    }
                    if let Some(gp) = req_guard {
                        if g.guard_pred != gp {
                            continue;
                        }
                    }
                    if args.iter().any(|a| a.weight() > MAX_HO_TYPE_ARG_WEIGHT) {
                        continue;
                    }
                    if require_nonvar_arrow
                        && !g
                            .arrow_positions
                            .iter()
                            .any(|&pos| !matches!(args[pos], FoTerm::Var(_)))
                    {
                        continue;
                    }
                    triggers.push((gi, args.to_vec()));
                }
            };

            let mut subterms: Vec<(SymId, &[FoTerm])> = Vec::new();
            fn scan_type_heads<'a>(
                t: &'a FoTerm,
                is_type_head: &[bool],
                out: &mut Vec<(SymId, &'a [FoTerm])>,
            ) {
                if let FoTerm::App(h, args) = t {
                    if !args.is_empty()
                        && is_type_head.get(h.0 as usize).copied().unwrap_or(false)
                        && out.len() < 12
                    {
                        out.push((*h, args.as_slice()));
                    }
                    for a in args {
                        scan_type_heads(a, is_type_head, out);
                    }
                }
            }

            for lit in &cl.lits {
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        if !lit.positive {
                            if let Some((gp, g_args)) = unwrap_pred_app(&lit.atom, fool) {
                                if g_args.len() == 1
                                    && is_guard_pred.get(gp.0 as usize).copied().unwrap_or(false)
                                {
                                    if let FoTerm::App(h, h_args) = &g_args[0] {
                                        if is_type_head.get(h.0 as usize).copied().unwrap_or(false)
                                        {
                                            try_app(
                                                *h,
                                                h_args.as_slice(),
                                                Some(gp),
                                                false,
                                                &mut triggers,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if allow_subterms {
                            for a in args {
                                scan_type_heads(a, is_type_head, &mut subterms);
                            }
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        if allow_subterms {
                            scan_type_heads(l, is_type_head, &mut subterms);
                            scan_type_heads(r, is_type_head, &mut subterms);
                        }
                    }
                }
            }
            for (h, s_args) in subterms {
                try_app(h, s_args, None, true, &mut triggers);
            }
        }

        for (gi, s_args) in triggers {
            if self.seen_insts.len() >= MAX_HO_TYPE_INSTS_TOTAL
                || self.groups[gi].inst_count >= MAX_HO_TYPE_INSTS_PER_GROUP
                || arena.len() >= max_arena
            {
                break;
            }
            let (canon_args, tuple_max) = alpha_canon_terms(&s_args);
            if !self.seen_insts.insert((gi, canon_args.clone())) {
                continue;
            }
            self.groups[gi].inst_count += 1;
            let release_aux = !self.groups[gi].aux_released;
            self.groups[gi].aux_released = true;

            for entry in &self.groups[gi].clauses {
                if arena.len() >= max_arena {
                    break;
                }
                if entry.aux {
                    if release_aux {
                        let new_lits = arena.get(entry.cid).lits.clone();
                        let actions: Vec<HoLitAction> =
                            (0..new_lits.len()).map(HoLitAction::Keep).collect();
                        out.push(arena.alloc(
                            new_lits,
                            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                                parent: entry.cid,
                                subst: FoSubst::new(),
                                actions,
                            })),
                            age,
                            entry.deriv_dist,
                        ));
                    }
                    continue;
                }
                if entry.max_var.saturating_add(tuple_max) > super::term::VAR_ID_MASK {
                    continue;
                }
                let mut subst = FoSubst::new();
                let mut sorts_ok = true;
                for (&v, val_raw) in entry.arg_vars.iter().zip(canon_args.iter()) {
                    let val = if tuple_max == 0 {
                        val_raw.clone()
                    } else {
                        val_raw.rename(entry.max_var)
                    };
                    if !sym_sorts.is_empty() && term_sort(&val, sym_sorts) != v.sort() {
                        sorts_ok = false;
                        break;
                    }
                    subst.bind(v, val);
                }
                if !sorts_ok {
                    continue;
                }
                let mut new_lits: Vec<FoLit> = arena
                    .get(entry.cid)
                    .lits
                    .iter()
                    .map(|l| subst.apply_lit(l))
                    .collect();
                super::calculus::compact_vars_in_place(&mut new_lits, &mut subst);
                let actions: Vec<HoLitAction> =
                    (0..new_lits.len()).map(HoLitAction::Keep).collect();
                out.push(arena.alloc(
                    new_lits,
                    StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                        parent: entry.cid,
                        subst,
                        actions,
                    })),
                    age,
                    entry.deriv_dist,
                ));
            }
        }
    }
}

/// Plan for a single demand-driven rigid-context predicate instantiation:
/// instantiate flex predicate variable `var : dom_sort -> Prop` in `parent_cid` with
/// `λz:dom_sort. Q(b_0, ..., z, ..., b_{m-2})` (or `λz. Eq(z, b_0)` / `λz. Eq(b_0, z)`),
/// together with the unification MGU `mgu` between the flex argument `s` and context arg `a_pos`.
pub(super) struct RigidCtxPlan {
    pub parent_cid: ClauseId,
    pub var: VarId,
    pub dom_sort: u16,
    pub target: PredCtxTarget,
    pub is_fool_prop: bool,
    pub mgu: FoSubst,
    pub other_args: Vec<FoTerm>,
    pub param_sorts: Vec<u16>,
    pub dist: u8,
}

/// Demand-driven two-way index pairing flex predicate clauses `±(P @ f_s(...))` with
/// goal-distance `<= 1` rigid contexts `±Q(..., f_s(...), ...)` / `±(f_s(...) = ...)`.
/// Completely empty on pure FOF problems (zero allocation, zero search overhead).
#[derive(Default)]
pub(super) struct RigidCtxIndex {
    /// Rigid goal-distance `<= 1` context entries indexed by compound argument head `f_s`.
    by_arg_head: HashMap<SymId, Vec<(PredCtxTarget, Vec<FoTerm>, bool)>>,
    /// Unconditional flex-pred clauses `(cid, var, dom_sort, arg_s)` indexed by `f_s`.
    flex_by_arg_head: HashMap<SymId, Vec<(ClauseId, VarId, u16, FoTerm)>>,
    total_rigid: usize,
    total_flex: usize,
    seen_insts: HashSet<Vec<FoLit>>,
}

const MAX_RIGID_CTX_ENTRIES: usize = 128;
const MAX_RIGID_CTX_PER_HEAD: usize = 12;
const MAX_FLEX_CTX_ENTRIES: usize = 32;
const MAX_CTX_PRED_INSTS_TOTAL: usize = 32;
const MAX_CTX_PRED_INSTS_PER_GIVEN: usize = 4;

impl RigidCtxIndex {
    #[inline]
    pub(super) fn has_room(&self) -> bool {
        self.seen_insts.len() < MAX_CTX_PRED_INSTS_TOTAL
    }

    fn collect_rigid_from_clause(
        cl: &FoClause,
        is_original: &[bool],
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
        out: &mut Vec<(SymId, PredCtxTarget, Vec<FoTerm>, bool)>,
    ) {
        if cl.deriv_dist > 1 || cl.lits.len() > 8 {
            return;
        }
        for lit in &cl.lits {
            match &lit.atom {
                FoAtom::Pred(p, args) => {
                    let (pred_sym, pred_args, is_fool_prop) =
                        if fool.is_some_and(|fs| *p == fs.prop_true) && args.len() == 1 {
                            match &args[0] {
                                FoTerm::App(q, qa)
                                    if !qa.is_empty()
                                        && is_original.get(q.0 as usize).copied().unwrap_or(false) =>
                                {
                                    (*q, qa.as_slice(), true)
                                }
                                _ => continue,
                            }
                        } else if !args.is_empty()
                            && is_original.get(p.0 as usize).copied().unwrap_or(false)
                        {
                            (*p, args.as_slice(), false)
                        } else {
                            continue;
                        };
                    if pred_args.len() > 6 {
                        continue;
                    }
                    for (pos, arg) in pred_args.iter().enumerate() {
                        if let FoTerm::App(f_s, _) = arg {
                            if arg.weight() >= 2 && arg.weight() <= 24 {
                                out.push((
                                    *f_s,
                                    PredCtxTarget::Pred {
                                        pred_sym,
                                        arity: pred_args.len(),
                                        hole_pos: pos,
                                    },
                                    pred_args.to_vec(),
                                    is_fool_prop,
                                ));
                            }
                        }
                    }
                }
                FoAtom::Eq(l, r) => {
                    let arg_sort = term_sort(l, sym_sorts);
                    if fool.is_some_and(|fs| arg_sort == fs.prop_sort) {
                        continue;
                    }
                    for (pos, arg) in [(0usize, l), (1usize, r)] {
                        if let FoTerm::App(f_s, _) = arg {
                            if arg.weight() >= 2 && arg.weight() <= 24 {
                                out.push((
                                    *f_s,
                                    PredCtxTarget::Eq {
                                        arg_sort,
                                        hole_pos: pos,
                                    },
                                    vec![l.clone(), r.clone()],
                                    false,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    fn record_rigid(
        &mut self,
        f_s: SymId,
        target: PredCtxTarget,
        args: Vec<FoTerm>,
        is_fool_prop: bool,
    ) -> bool {
        if self.total_rigid >= MAX_RIGID_CTX_ENTRIES {
            return false;
        }
        let bucket = self.by_arg_head.entry(f_s).or_default();
        if bucket.len() >= MAX_RIGID_CTX_PER_HEAD {
            return false;
        }
        let entry = (target, args, is_fool_prop);
        if bucket.contains(&entry) {
            return false;
        }
        bucket.push(entry);
        self.total_rigid += 1;
        true
    }

    /// Observe a newly activated goal-distance `<= 1` clause (e.g. from SoS `seed()`).
    pub(super) fn observe_clause(
        &mut self,
        cl: &FoClause,
        is_original: &[bool],
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
    ) {
        if self.total_rigid >= MAX_RIGID_CTX_ENTRIES || cl.deriv_dist > 1 || cl.lits.len() > 8 {
            return;
        }
        let mut items = Vec::new();
        Self::collect_rigid_from_clause(cl, is_original, fool, sym_sorts, &mut items);
        for (f_s, target, args, is_fool_prop) in items {
            self.record_rigid(f_s, target, args, is_fool_prop);
        }
    }

    fn try_build_plan(
        parent_cid: ClauseId,
        parent_cl: &FoClause,
        var: VarId,
        dom_sort: u16,
        arg_s: &FoTerm,
        target: &PredCtxTarget,
        ctx_args: &[FoTerm],
        is_fool_prop: bool,
        sym_sorts: &[u16],
    ) -> Option<RigidCtxPlan> {
        let hole_pos = match target {
            PredCtxTarget::Pred { hole_pos, .. } | PredCtxTarget::Eq { hole_pos, .. } => *hole_pos,
        };
        if hole_pos >= ctx_args.len() {
            return None;
        }
        if !sym_sorts.is_empty() && term_sort(&ctx_args[hole_pos], sym_sorts) != dom_sort {
            return None;
        }
        let offset = parent_cl.max_var();
        let mut ctx_vars = BTreeSet::new();
        for a in ctx_args {
            a.collect_vars(&mut ctx_vars);
        }
        let ctx_max_var = ctx_vars
            .iter()
            .map(|v| v.index())
            .max()
            .map_or(0, |m| m + 1);
        if offset.saturating_add(ctx_max_var) > super::term::VAR_ID_MASK {
            return None;
        }
        let renamed_args: Vec<FoTerm> = if ctx_max_var == 0 {
            ctx_args.to_vec()
        } else {
            ctx_args.iter().map(|a| a.rename(offset)).collect()
        };
        let mgu = super::unify::unify(arg_s, &renamed_args[hole_pos], sym_sorts)?;
        let mut other_args = Vec::with_capacity(renamed_args.len().saturating_sub(1));
        let mut param_sorts = Vec::with_capacity(renamed_args.len().saturating_sub(1));
        for (i, a) in renamed_args.iter().enumerate() {
            if i == hole_pos {
                continue;
            }
            let b = mgu.apply_term(a);
            if b.weight() > 24 {
                return None;
            }
            param_sorts.push(term_sort(&b, sym_sorts));
            other_args.push(b);
        }
        Some(RigidCtxPlan {
            parent_cid,
            var,
            dom_sort,
            target: target.clone(),
            is_fool_prop,
            mgu,
            other_args,
            param_sorts,
            dist: parent_cl.deriv_dist.min(1),
        })
    }

    /// Collect up to `MAX_CTX_PRED_INSTS_PER_GIVEN` instantiation plans for a newly activated
    /// given clause `cid` (checking both flex `cid` against recorded rigid contexts AND rigid
    /// `cid` against previously recorded unconditional flex clauses!).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_plans_for_given(
        &mut self,
        cid: ClauseId,
        sel: &[usize],
        unconditional: bool,
        arena: &ClauseArena,
        ho: &HoMeta,
        is_original: &[bool],
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
    ) -> Vec<RigidCtxPlan> {
        let mut plans = Vec::new();
        if !self.has_room() || ho.ho_app_by_sym.is_empty() {
            return plans;
        }
        let cl = arena.get(cid);

        // Direction 1: `cid` is a flex predicate clause (`lits.len() <= 6`, `age <= 6`) with
        // selected (or small-clause) flex literal `±(P @ f_s(...))` (`weight(s) >= 2`).
        if cl.lits.len() <= 6 && cl.age <= 6 {
            let scan_all = cl.lits.len() <= 4;
            let mut seen_vars: Vec<VarId> = Vec::new();
            for (idx, lit) in cl.lits.iter().enumerate() {
                if !scan_all && !sel.contains(&idx) {
                    continue;
                }
                let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) else {
                    continue;
                };
                if app.len != 1 {
                    continue;
                }
                let v = app.var;
                let s = app.arg(0);
                if seen_vars.contains(&v) || s.contains_var(v) || s.weight() < 2 {
                    continue;
                }
                let FoTerm::App(f_s, _) = s else {
                    continue;
                };
                // Confirm `v.sort()` is a unary `dom_sort -> Prop` arrow sort via `ext_diff` + `ho_app_by_sym`.
                if !ho
                    .ext_diff
                    .get(&v.sort())
                    .is_some_and(|&(_, _, is_prop)| is_prop)
                {
                    continue;
                }
                let Some(dom_sort) = ho.ho_app_by_sym.values().find_map(|&(arr_s, ds, _)| {
                    (arr_s == v.sort()).then_some(ds)
                }) else {
                    continue;
                };
                if !sym_sorts.is_empty() && term_sort(s, sym_sorts) != dom_sort {
                    continue;
                }
                seen_vars.push(v);

                if let Some(rigids) = self.by_arg_head.get(f_s) {
                    for (target, ctx_args, is_fool_prop) in rigids {
                        if plans.len() >= MAX_CTX_PRED_INSTS_PER_GIVEN {
                            break;
                        }
                        if let Some(plan) = Self::try_build_plan(
                            cid,
                            cl,
                            v,
                            dom_sort,
                            s,
                            target,
                            ctx_args,
                            *is_fool_prop,
                            sym_sorts,
                        ) {
                            plans.push(plan);
                        }
                    }
                }
                if unconditional && self.total_flex < MAX_FLEX_CTX_ENTRIES {
                    let bucket = self.flex_by_arg_head.entry(*f_s).or_default();
                    if bucket.len() < 8
                        && !bucket.iter().any(|(prev_c, prev_v, _, _)| *prev_c == cid && *prev_v == v)
                    {
                        bucket.push((cid, v, dom_sort, s.clone()));
                        self.total_flex += 1;
                    }
                }
            }
        }

        // Direction 2: `cid` is a goal-distance `<= 1` rigid clause; record its rigid contexts
        // and fire against any already-recorded unconditional flex clauses sharing head `f_s`.
        if cl.deriv_dist <= 1 && cl.lits.len() <= 8 {
            let mut rigid_items = Vec::new();
            Self::collect_rigid_from_clause(cl, is_original, fool, sym_sorts, &mut rigid_items);
            for (f_s, target, ctx_args, is_fool_prop) in rigid_items {
                let is_new = self.record_rigid(f_s, target.clone(), ctx_args.clone(), is_fool_prop);
                if !is_new || plans.len() >= MAX_CTX_PRED_INSTS_PER_GIVEN {
                    continue;
                }
                if let Some(flexes) = self.flex_by_arg_head.get(&f_s) {
                    for &(flex_cid, v, dom_sort, ref arg_s) in flexes {
                        if plans.len() >= MAX_CTX_PRED_INSTS_PER_GIVEN {
                            break;
                        }
                        if flex_cid == cid {
                            continue;
                        }
                        let flex_cl = arena.get(flex_cid);
                        if let Some(plan) = Self::try_build_plan(
                            flex_cid,
                            flex_cl,
                            v,
                            dom_sort,
                            arg_s,
                            &target,
                            &ctx_args,
                            is_fool_prop,
                            sym_sorts,
                        ) {
                            plans.push(plan);
                        }
                    }
                }
            }
        }
        plans
    }

    /// Materialize a `RigidCtxPlan` using its allocated dynamic `t_ctx_sym` via 0-TCB
    /// `StepOrigin::HoBetaSubst` (α-deduplicated against `self.seen_insts`).
    pub(super) fn materialize_plan(
        &mut self,
        plan: RigidCtxPlan,
        t_ctx_sym: SymId,
        ho: &HoMeta,
        fool: Option<FoolSyms>,
        age: u32,
        arena: &mut ClauseArena,
    ) -> Option<ClauseId> {
        if !self.has_room() {
            return None;
        }
        let RigidCtxPlan {
            parent_cid,
            var,
            target,
            is_fool_prop,
            mut mgu,
            other_args,
            dist,
            ..
        } = plan;
        let raw_binding = FoTerm::app(t_ctx_sym, other_args.clone());
        mgu.bind(var, raw_binding);
        let base_lits = arena.get(parent_cid).lits.clone();
        let mut new_lits = Vec::with_capacity(base_lits.len());
        let mut actions = Vec::with_capacity(base_lits.len());
        let mut any_reduced = false;

        for lit in &base_lits {
            if let Some(app) = extract_pred_var_app(&lit.atom, ho, fool) {
                if app.var == var && app.len == 1 {
                    let t_sub = mgu.apply_term(app.arg(0));
                    let reduced_atom = match &target {
                        PredCtxTarget::Pred {
                            pred_sym,
                            arity,
                            hole_pos,
                        } => {
                            let mut args = Vec::with_capacity(*arity);
                            for i in 0..*arity {
                                if i == *hole_pos {
                                    args.push(t_sub.clone());
                                } else if i < *hole_pos {
                                    args.push(other_args[i].clone());
                                } else {
                                    args.push(other_args[i - 1].clone());
                                }
                            }
                            if is_fool_prop {
                                let fs = fool?;
                                FoAtom::pred(fs.prop_true, [FoTerm::app(*pred_sym, args)])
                            } else {
                                FoAtom::pred(*pred_sym, args)
                            }
                        }
                        PredCtxTarget::Eq { hole_pos, .. } => {
                            if *hole_pos == 0 {
                                FoAtom::Eq(t_sub, other_args[0].clone())
                            } else {
                                FoAtom::Eq(other_args[0].clone(), t_sub)
                            }
                        }
                    };
                    let c_idx = new_lits.len();
                    new_lits.push(FoLit {
                        positive: lit.positive,
                        atom: reduced_atom,
                    });
                    actions.push(HoLitAction::BetaSame(c_idx));
                    any_reduced = true;
                    continue;
                }
            }
            let c_idx = new_lits.len();
            new_lits.push(mgu.apply_lit(lit));
            actions.push(HoLitAction::Keep(c_idx));
        }
        if !any_reduced {
            return None;
        }
        super::calculus::compact_vars_in_place(&mut new_lits, &mut mgu);
        let temp_cl = FoClause::new(
            new_lits.clone(),
            StepOrigin::GroundEufLemma,
            age,
            dist,
        );
        if temp_cl.is_tautology() || is_bool_tautology(&temp_cl, fool) {
            return None;
        }
        if !self.seen_insts.insert(new_lits.clone()) {
            return None;
        }
        Some(arena.alloc(
            new_lits,
            StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
                parent: parent_cid,
                subst: mgu,
                actions,
            })),
            age,
            dist,
        ))
    }
}
