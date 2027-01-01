//! 0-TCB Post-Demodulation Structural Induction Injection inside `superposition`.
//!
//! Inspired by Vampire (`Inferences/Induction.cpp`) and Zipperposition (`Ind_lits`):
//! after the main superposition portfolio has simplified and demodulated the negated goal
//! into active ground negative literals (`demod_goals`), this module:
//! 1. Detects plain, parameterized, or strong induction schemas from `ref_ctx` and `premises`
//!    (fast-skipping non-inductive problems and never running on Tier-1).
//! 2. Synthesizes up to 3 ranked induction predicates `P : Set -> Prop` over BOTH demodulated
//!    ground goals and the original negated goal, supporting variable/Skolem generalization,
//!    common-subterm generalization, and neural `Advisor::synthesize(SynthesisTask::InductionPred)`
//!    when `guidance::synthesizes()`.
//! 3. Materializes each instantiated induction schema in `felix-kernel`, β-normalizes it to
//!    a 100% first-order theorem (`Base => Step => ∀x. P(x)`), injects it as a local hypothesis
//!    in `ext_ctx`, runs a focused AVATAR + Exhaustion superposition sub-pass (stripping HO
//!    premises when `ext_ctx` is pure FO), and discharges the hypothesis via standard `Cut`
//!    (`prove_imp_intro` + `prove_imp_elim`). Zero new kernel rules, 100% 0-TCB.

use std::collections::BTreeSet;
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::{BuiltProof, ProofContext};

use crate::engines::ho_reduce::induction::{
    beta_norm_ind_term, collect_schema_rec_positions, collect_set_subterms, contains_subterm_at0,
    count_term_occurrences, is_quantifier_free_term, is_unary_sort_guard, match_schema_guards,
    materialize_ind_fact, parse_induction_schema, schema_hyp_ref, score_ind_target_positions,
    substitute_outer_slots, term_size_le, GuardLookup, InductionSchema, PrePostStep,
};
use crate::engines::{percent, BudgetTracker};
use crate::reconstruct::ProofReconstructor;
use crate::{IncompleteReason, SolverPremise};

use super::avatar_loop::saturate_pass_avatar;
use super::cnf::clausify_problem;
use super::ordering::{LitSelection, OrderingKind, SymPrecedenceKind};
use super::progress::{Progress, SearchResult};
use super::reconstruct_clausal::reconstruct_refutation_in_ctx;
use super::search::{prune_pure_literal_clauses, SaturationOutcome, StrategySpec};
use super::semantic_split::collect_canonical_demod_goals;
use super::term::{SymKind, SymTable};

const MAX_SCHEMAS: usize = 8;
const MAX_BINARY_SCHEMAS: usize = 4;
const MAX_INJECT_ATTEMPTS: usize = 4;
const MAX_INJECT_ATTEMPTS_T3: usize = 6;
const MAX_INJECT_ATTEMPTS_T3_RICH: usize = 8;
const MAX_GUARD_SIZE: usize = 48;
const MAX_GEN_TERMS: usize = 3;
const MAX_IND_GOAL_SIZE: usize = 160;
const MAX_IND_GOAL_BINDER_DEPTH: usize = 6;
const MAX_IND_PRED_SIZE: usize = 256;

/// Check whether `root` is an eligible negated goal body for structural induction
/// (including quantified goals `∃`/`∀` up to bounded size and binder depth).
fn is_inductive_goal_term<G>(root: &CanonicalTerm<G>) -> bool {
    if !term_size_le(root, MAX_IND_GOAL_SIZE) {
        return false;
    }
    let mut stack = vec![(root, 0usize)];
    let mut visits = 0usize;
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 || d > MAX_IND_GOAL_BINDER_DEPTH {
            return false;
        }
        match node {
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) | CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), d + 1));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            _ => {}
        }
    }
    true
}

/// Unshift `node` past `depth` enclosing local binders (`0..depth`), returning `None` if `node`
/// references any locally bound variable (`Bound(i)` with `i < inner + depth`).
fn unshift_free_term<G: Clone>(node: &CanonicalTerm<G>, depth: usize) -> Option<CanonicalTerm<G>> {
    if depth == 0 {
        return Some(node.clone());
    }
    crate::dag::scoped_replace(node, 0, |n, inner| {
        let CanonicalTerm::Bound(i) = n else {
            return Ok(None);
        };
        if *i < inner {
            Ok(None)
        } else if *i < inner + depth {
            Err(())
        } else {
            Ok(Some(CanonicalTerm::Bound(*i - depth)))
        }
    })
}

/// Collect free subterms of exact type `want_ty` occurring anywhere in `root` (including
/// inside `∀`/`∃` bodies, strictly outside inner bound variables!).
fn collect_free_typed_subterms<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    root: &CanonicalTerm<G>,
    want_ty: &CoreType,
    out: &mut BTreeSet<CanonicalTerm<G>>,
) {
    let mut stack = vec![(root, 0usize)];
    let mut visits = 0usize;
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 || out.len() >= 24 {
            break;
        }
        if matches!(
            node,
            CanonicalTerm::Bound(_) | CanonicalTerm::Global(_) | CanonicalTerm::App(_, _)
        ) {
            if let Some(unsh) = unshift_free_term(node, d) {
                if ctx
                    .scoped_term(&unsh)
                    .is_ok_and(|sc| sc.core_type() == want_ty)
                {
                    out.insert(unsh);
                }
            }
        }
        match node {
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) | CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), d + 1));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            _ => {}
        }
    }
}

/// Abstract every free occurrence of `target` in `root` into a new outermost `Bound(0)` (shifting
/// all other ambient `Bound` variables by `+1` and preserving inner binder indices cleanly).
/// Returns `None` if `target` never occurs free in `root`.
fn abstract_free_subterm<G: Clone + PartialEq>(
    root: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
) -> Option<CanonicalTerm<G>> {
    fn go<G: Clone + PartialEq>(
        node: &CanonicalTerm<G>,
        target: &CanonicalTerm<G>,
        d: usize,
        replaced: &mut bool,
    ) -> CanonicalTerm<G> {
        if let Some(unsh) = unshift_free_term(node, d) {
            if &unsh == target {
                *replaced = true;
                return CanonicalTerm::Bound(d);
            }
        }
        match node {
            CanonicalTerm::Bound(i) => {
                if *i < d {
                    CanonicalTerm::Bound(*i)
                } else {
                    CanonicalTerm::Bound(*i + 1)
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => node.clone(),
            CanonicalTerm::Not(a) => CanonicalTerm::Not(Arc::new(go(a, target, d, replaced))),
            CanonicalTerm::App(a, b) => CanonicalTerm::App(
                Arc::new(go(a, target, d, replaced)),
                Arc::new(go(b, target, d, replaced)),
            ),
            CanonicalTerm::And(a, b) => CanonicalTerm::And(
                Arc::new(go(a, target, d, replaced)),
                Arc::new(go(b, target, d, replaced)),
            ),
            CanonicalTerm::Or(a, b) => CanonicalTerm::Or(
                Arc::new(go(a, target, d, replaced)),
                Arc::new(go(b, target, d, replaced)),
            ),
            CanonicalTerm::Imp(a, b) => CanonicalTerm::Imp(
                Arc::new(go(a, target, d, replaced)),
                Arc::new(go(b, target, d, replaced)),
            ),
            CanonicalTerm::Eq(ty, a, b) => CanonicalTerm::Eq(
                ty.clone(),
                Arc::new(go(a, target, d, replaced)),
                Arc::new(go(b, target, d, replaced)),
            ),
            CanonicalTerm::Lam(ty, b) => {
                CanonicalTerm::Lam(ty.clone(), Arc::new(go(b, target, d + 1, replaced)))
            }
            CanonicalTerm::Forall(ty, b) => {
                CanonicalTerm::Forall(ty.clone(), Arc::new(go(b, target, d + 1, replaced)))
            }
            CanonicalTerm::Exists(ty, b) => {
                CanonicalTerm::Exists(ty.clone(), Arc::new(go(b, target, d + 1, replaced)))
            }
        }
    }
    let mut replaced = false;
    let out = go(root, target, 0, &mut replaced);
    replaced.then_some(out)
}

/// Build `λx:target_ty. ∀y_1:Set. ... ∀y_r:Set. (H_1 => ... => H_q => goal)[target := x, g_j := y_j]`,
/// safely supporting quantified `goal` formulas (`∀`/`∃`) and non-`Set` target types (`Set → Prop`).
fn build_typed_generalized_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target_ty: &CoreType,
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    gen_terms: &[CanonicalTerm<G>],
    guard_terms: &[CanonicalTerm<G>],
) -> Option<CanonicalTerm<G>> {
    let mut body = goal.clone();
    for h in guard_terms.iter().rev() {
        body = CanonicalTerm::Imp(Arc::new(h.clone()), Arc::new(body));
    }
    let mut cur = abstract_free_subterm(&body, target)?;
    for (k, g_term) in gen_terms.iter().enumerate() {
        let shifted = felix_core::shift_canonical(k + 1, 0, g_term);
        cur = abstract_free_subterm(&cur, &shifted)?;
    }
    for _ in 0..gen_terms.len() {
        cur = CanonicalTerm::Forall(CoreType::Set, Arc::new(cur));
    }
    let lam = CanonicalTerm::Lam(target_ty.clone(), Arc::new(cur));
    if term_size_le(&lam, MAX_IND_PRED_SIZE) && ctx.scoped_term(&lam).is_ok() {
        Some(lam)
    } else {
        None
    }
}

/// Classify each free occurrence of `target` in `root` (in deterministic left-to-right pre-order)
/// as `true` (active: sitting inside a recursive argument position `(g, pos) ∈ rec_pos`) or
/// `false` (passive). Stops after 8 occurrences.
fn classify_target_occurrences<G: Clone + Ord>(
    root: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    rec_pos: &BTreeSet<(G, usize)>,
) -> Vec<bool> {
    fn go<G: Clone + Ord>(
        node: &CanonicalTerm<G>,
        target: &CanonicalTerm<G>,
        rec_pos: &BTreeSet<(G, usize)>,
        d: usize,
        in_active: bool,
        out: &mut Vec<bool>,
    ) {
        if out.len() >= 8 {
            return;
        }
        if let Some(unsh) = unshift_free_term(node, d) {
            if &unsh == target {
                out.push(in_active);
                return;
            }
        }
        match node {
            CanonicalTerm::App(_, _) => {
                let (head, args) = node.application_spine();
                go(head, target, rec_pos, d, false, out);
                let head_g = match head {
                    CanonicalTerm::Global(g) => Some(g),
                    _ => None,
                };
                for (pos, &arg) in args.iter().enumerate() {
                    let arg_active = head_g
                        .is_some_and(|g| rec_pos.contains(&(g.clone(), pos)));
                    go(arg, target, rec_pos, d, arg_active, out);
                }
            }
            CanonicalTerm::Not(a) => go(a, target, rec_pos, d, false, out),
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                go(a, target, rec_pos, d, false, out);
                go(b, target, rec_pos, d, false, out);
            }
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
            | CanonicalTerm::Lam(_, b) => {
                go(b, target, rec_pos, d + 1, false, out);
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(root, target, rec_pos, 0, false, &mut out);
    out
}

/// Abstract a subset of free occurrences of `target` in `root` selected by bitmask `mask`
/// (matching the exact pre-order of `classify_target_occurrences`):
/// - When `universalize_unmasked == true`: selected bits become outer `λz` (`Bound(d + 1)`),
///   unselected bits become inner `∀y` (`Bound(d)`), and all ambient binders shift by `+2`.
/// - When `universalize_unmasked == false`: selected bits become `λz` (`Bound(d)`), unselected
///   bits remain the fixed `target` (ambient-shifted by `+1`), and ambient binders shift by `+1`.
fn abstract_occurrence_mask<G: Clone + PartialEq>(
    root: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    mask: u8,
    universalize_unmasked: bool,
) -> Option<CanonicalTerm<G>> {
    fn go<G: Clone + PartialEq>(
        node: &CanonicalTerm<G>,
        target: &CanonicalTerm<G>,
        mask: u8,
        universalize_unmasked: bool,
        d: usize,
        occ_idx: &mut usize,
        replaced_sel: &mut bool,
        replaced_unsel: &mut bool,
    ) -> CanonicalTerm<G> {
        if let Some(unsh) = unshift_free_term(node, d) {
            if &unsh == target {
                let idx = *occ_idx;
                *occ_idx += 1;
                let selected = idx < 8 && (mask & (1u8 << idx)) != 0;
                return if universalize_unmasked {
                    if selected {
                        *replaced_sel = true;
                        CanonicalTerm::Bound(d + 1)
                    } else {
                        *replaced_unsel = true;
                        CanonicalTerm::Bound(d)
                    }
                } else if selected {
                    *replaced_sel = true;
                    CanonicalTerm::Bound(d)
                } else {
                    *replaced_unsel = true;
                    felix_core::shift_canonical(1, d, node)
                };
            }
        }
        let shift_amt = if universalize_unmasked { 2 } else { 1 };
        match node {
            CanonicalTerm::Bound(i) => {
                if *i < d {
                    CanonicalTerm::Bound(*i)
                } else {
                    CanonicalTerm::Bound(*i + shift_amt)
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => node.clone(),
            CanonicalTerm::Not(a) => CanonicalTerm::Not(Arc::new(go(
                a,
                target,
                mask,
                universalize_unmasked,
                d,
                occ_idx,
                replaced_sel,
                replaced_unsel,
            ))),
            CanonicalTerm::App(a, b) => {
                let na = go(
                    a,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                let nb = go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                CanonicalTerm::App(Arc::new(na), Arc::new(nb))
            }
            CanonicalTerm::And(a, b) => {
                let na = go(
                    a,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                let nb = go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                CanonicalTerm::And(Arc::new(na), Arc::new(nb))
            }
            CanonicalTerm::Or(a, b) => {
                let na = go(
                    a,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                let nb = go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                CanonicalTerm::Or(Arc::new(na), Arc::new(nb))
            }
            CanonicalTerm::Imp(a, b) => {
                let na = go(
                    a,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                let nb = go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                CanonicalTerm::Imp(Arc::new(na), Arc::new(nb))
            }
            CanonicalTerm::Eq(ty, a, b) => {
                let na = go(
                    a,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                let nb = go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                );
                CanonicalTerm::Eq(ty.clone(), Arc::new(na), Arc::new(nb))
            }
            CanonicalTerm::Lam(ty, b) => CanonicalTerm::Lam(
                ty.clone(),
                Arc::new(go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d + 1,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                )),
            ),
            CanonicalTerm::Forall(ty, b) => CanonicalTerm::Forall(
                ty.clone(),
                Arc::new(go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d + 1,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                )),
            ),
            CanonicalTerm::Exists(ty, b) => CanonicalTerm::Exists(
                ty.clone(),
                Arc::new(go(
                    b,
                    target,
                    mask,
                    universalize_unmasked,
                    d + 1,
                    occ_idx,
                    replaced_sel,
                    replaced_unsel,
                )),
            ),
        }
    }
    let mut occ_idx = 0usize;
    let mut replaced_sel = false;
    let mut replaced_unsel = false;
    let out = go(
        root,
        target,
        mask,
        universalize_unmasked,
        0,
        &mut occ_idx,
        &mut replaced_sel,
        &mut replaced_unsel,
    );
    (replaced_sel && replaced_unsel).then_some(out)
}

/// Build an `indgen` masked predicate `λz:Set. ∀y:Set. [target_guards(y) ⇒] Φ(z_masked, y_unmasked)`
/// (when `universalize_unmasked == true`) or `λz:Set. Φ(z_masked, target_unmasked)`.
fn build_masked_indgen_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    mask: u8,
    universalize_unmasked: bool,
    target_guard_terms: &[CanonicalTerm<G>],
) -> Option<CanonicalTerm<G>> {
    let mut body = abstract_occurrence_mask(goal, target, mask, universalize_unmasked)?;
    let lam = if universalize_unmasked {
        for tg in target_guard_terms.iter().rev() {
            if let Some(tg_y) = abstract_free_subterm(tg, target) {
                let tg_y_sh = felix_core::shift_canonical(1, 1, &tg_y);
                body = CanonicalTerm::Imp(Arc::new(tg_y_sh), Arc::new(body));
            }
        }
        CanonicalTerm::Lam(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(body))),
        )
    } else {
        CanonicalTerm::Lam(CoreType::Set, Arc::new(body))
    };
    if term_size_le(&lam, MAX_IND_PRED_SIZE) && ctx.scoped_term(&lam).is_ok() {
        Some(lam)
    } else {
        None
    }
}

/// On Tier-3, collect up to 2 single-occurrence compound `App` subterms (`size <= 10`,
/// non-constructor, non-guard head) sitting directly in an active `rec_pos` argument slot of `gp`.
fn collect_active_single_compound_apps<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    gp: &CanonicalTerm<G>,
    rec_pos: &BTreeSet<(G, usize)>,
    ctor_heads: &[G],
    guard_heads: &[G],
) -> Vec<CanonicalTerm<G>> {
    if rec_pos.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut stack = vec![(gp, 0usize)];
    let mut visits = 0usize;
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 || out.len() >= 2 {
            break;
        }
        if matches!(node, CanonicalTerm::App(_, _)) {
            let (head, args) = node.application_spine();
            if let CanonicalTerm::Global(g) = head {
                for (pos, &arg) in args.iter().enumerate() {
                    if out.len() >= 2 {
                        break;
                    }
                    if rec_pos.contains(&(g.clone(), pos)) && matches!(arg, CanonicalTerm::App(_, _))
                    {
                        if let Some(unsh) = unshift_free_term(arg, d) {
                            let arg_head_ok = match unsh.application_spine().0 {
                                CanonicalTerm::Global(ag) => {
                                    !ctor_heads.contains(ag) && !guard_heads.contains(ag)
                                }
                                _ => false,
                            };
                            if arg_head_ok
                                && term_size_le(&unsh, 10)
                                && count_term_occurrences(gp, &unsh) == 1
                                && !out.contains(&unsh)
                                && ctx
                                    .scoped_term(&unsh)
                                    .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
                            {
                                out.push(unsh);
                            }
                        }
                    }
                }
            }
            for &arg in args.iter().rev() {
                stack.push((arg, d));
            }
            continue;
        }
        match node {
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
            | CanonicalTerm::Lam(_, b) => stack.push((b.as_ref(), d + 1)),
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            _ => {}
        }
    }
    out
}

/// Check if `other` appears as a sibling argument alongside `target` in an application headed
/// by a known recursive function symbol of the induction schema (classic accumulator pattern
/// `rev_acc(xs, acc)` / `add_acc(n, acc)`!).
fn occurs_as_rec_accumulator<G: Clone + Ord>(
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    other: &CanonicalTerm<G>,
    rec_pos: &BTreeSet<(G, usize)>,
) -> bool {
    if rec_pos.is_empty() {
        return false;
    }
    let mut stack = vec![(goal, 0usize)];
    let mut visits = 0usize;
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 {
            break;
        }
        if matches!(node, CanonicalTerm::App(_, _)) {
            let (head, args) = node.application_spine();
            if let CanonicalTerm::Global(g) = head {
                let mut target_in_rec = false;
                let mut other_in_sib = false;
                for (pos, &arg) in args.iter().enumerate() {
                    if let Some(unsh) = unshift_free_term(arg, d) {
                        if &unsh == target && rec_pos.contains(&(g.clone(), pos)) {
                            target_in_rec = true;
                        } else if &unsh == other && !rec_pos.contains(&(g.clone(), pos)) {
                            other_in_sib = true;
                        }
                    }
                }
                if target_in_rec && other_in_sib {
                    return true;
                }
            }
            for &arg in args.iter().rev() {
                stack.push((arg, d));
            }
            continue;
        }
        match node {
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) | CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), d + 1));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            _ => {}
        }
    }
    false
}

fn has_free_bound_idx<G>(root: &CanonicalTerm<G>, target_idx: usize) -> bool {
    let mut stack = vec![(root, 0usize)];
    let mut visits = 0usize;
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 {
            return true;
        }
        match node {
            CanonicalTerm::Bound(i) => {
                if *i == target_idx + d {
                    return true;
                }
            }
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) | CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), d + 1));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            _ => {}
        }
    }
    false
}

enum ClassPreStep {
    ForallP,
    ForallTarget,
    TargetGuard { guard_index: usize },
}

/// Structural class-typed (`Set → Prop`) induction schema parsed locally inside
/// `superposition/induction.rs` (e.g. TH0/ZF finite-set or class induction over `(Set → Prop) → Prop`).
struct ClassIndSchema<G> {
    source: crate::engines::ho_reduce::FactRef,
    pre_steps: Vec<ClassPreStep>,
    target_guards: Vec<(CanonicalTerm<G>, usize, usize)>, // (template, depth_at_guard, x_slot)
    ctor_heads: Vec<G>,
    is_strong: bool,
}

fn parse_class_induction_schema<G: Clone + Ord>(
    source: crate::engines::ho_reduce::FactRef,
    formula: &CanonicalTerm<G>,
    s2o_ty: &CoreType,
    class_pred_ty: &CoreType,
) -> Option<ClassIndSchema<G>> {
    let mut cur = formula;
    let mut d = 0usize;
    let mut p_slot: Option<usize> = None;
    let mut x_slot: Option<usize> = None;
    let mut seen_obligation = false;
    let mut in_post = false;
    let mut pre_steps: Vec<ClassPreStep> = Vec::new();
    let mut target_guards: Vec<(CanonicalTerm<G>, usize, usize)> = Vec::new();
    let mut raw_obligations: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();

    for _ in 0..16 {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if ty == class_pred_ty && p_slot.is_none() && !seen_obligation {
                    p_slot = Some(d);
                    pre_steps.push(ClassPreStep::ForallP);
                    d += 1;
                    cur = body.as_ref();
                } else if ty == s2o_ty && x_slot.is_none() {
                    x_slot = Some(d);
                    if seen_obligation {
                        in_post = true;
                    } else {
                        pre_steps.push(ClassPreStep::ForallTarget);
                    }
                    d += 1;
                    cur = body.as_ref();
                } else {
                    return None;
                }
            }
            CanonicalTerm::Imp(ant, rest) => {
                let p_idx = p_slot.map(|s| d - 1 - s);
                let x_idx = x_slot.map(|s| d - 1 - s);
                if p_idx.is_some_and(|pi| has_free_bound_idx(ant, pi)) {
                    if in_post
                        || raw_obligations.len() >= 4
                        || x_idx.is_some_and(|xi| has_free_bound_idx(ant, xi))
                        || !term_size_le(ant, 512)
                    {
                        return None;
                    }
                    seen_obligation = true;
                    raw_obligations.push((ant.as_ref(), p_idx?));
                } else if let Some(xs) = x_slot {
                    let xi = d - 1 - xs;
                    if !has_free_bound_idx(ant, xi) || !term_size_le(ant, MAX_GUARD_SIZE) {
                        return None;
                    }
                    let gi = target_guards.len();
                    target_guards.push((ant.as_ref().clone(), d, xs));
                    if seen_obligation {
                        in_post = true;
                    } else {
                        pre_steps.push(ClassPreStep::TargetGuard { guard_index: gi });
                    }
                } else {
                    return None;
                }
                cur = rest.as_ref();
            }
            _ => break,
        }
    }

    let (ps, xs) = (p_slot?, x_slot?);
    if d != 2 || raw_obligations.is_empty() {
        return None;
    }
    let p_end = d - 1 - ps;
    let x_end = d - 1 - xs;
    let CanonicalTerm::App(concl_f, concl_a) = cur else {
        return None;
    };
    if !matches!(concl_f.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_end)
        || !matches!(concl_a.as_ref(), CanonicalTerm::Bound(xi) if *xi == x_end)
    {
        return None;
    }

    let mut base_cnt = 0usize;
    let mut step_cnt = 0usize;
    let mut strong_cnt = 0usize;
    let mut total_branches = 0usize;
    let mut ctor_heads: Vec<G> = Vec::new();
    for (ob, p_idx) in raw_obligations {
        let mut leaves = Vec::new();
        let mut st = vec![ob];
        while let Some(n) = st.pop() {
            if let CanonicalTerm::And(a, b) = n {
                if leaves.len() + st.len() < 8 {
                    st.push(b.as_ref());
                    st.push(a.as_ref());
                    continue;
                }
            }
            leaves.push(n);
        }
        for leaf in leaves {
            let mut lc = leaf;
            let mut inner_d = 0usize;
            let mut neg_p = 0usize;
            let mut has_strong_ih = false;
            for _ in 0..16 {
                match lc {
                    CanonicalTerm::Forall(_, b) => {
                        inner_d += 1;
                        lc = b.as_ref();
                    }
                    CanonicalTerm::Imp(a, r) => {
                        let pi = p_idx + inner_d;
                        if has_free_bound_idx(a, pi) {
                            neg_p += 1;
                            if matches!(a.as_ref(), CanonicalTerm::Forall(_, _)) {
                                has_strong_ih = true;
                            }
                        }
                        lc = r.as_ref();
                    }
                    _ => break,
                }
            }
            let pi = p_idx + inner_d;
            let CanonicalTerm::App(hf, ha) = lc else {
                return None;
            };
            if !matches!(hf.as_ref(), CanonicalTerm::Bound(bi) if *bi == pi)
                || has_free_bound_idx(ha, pi)
            {
                return None;
            }
            if let CanonicalTerm::Global(g) = ha.application_spine().0 {
                if !ctor_heads.contains(g) {
                    ctor_heads.push(g.clone());
                }
            }
            total_branches += 1;
            if neg_p == 0 {
                base_cnt += 1;
            } else {
                step_cnt += 1;
                if has_strong_ih && matches!(ha.as_ref(), CanonicalTerm::Bound(bi) if *bi < inner_d)
                {
                    strong_cnt += 1;
                }
            }
        }
    }
    let is_strong = total_branches == 1 && strong_cnt == 1;
    if !is_strong && (total_branches < 2 || base_cnt == 0 || step_cnt == 0) {
        return None;
    }
    Some(ClassIndSchema {
        source,
        pre_steps,
        target_guards,
        ctor_heads,
        is_strong,
    })
}

fn match_class_schema_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &ClassIndSchema<G>,
    target: &CanonicalTerm<G>,
) -> Option<Vec<crate::engines::ho_reduce::FactRef>> {
    let mut refs = Vec::with_capacity(schema.target_guards.len());
    for (template, depth, x_slot) in &schema.target_guards {
        let mut vals: Vec<Option<&CanonicalTerm<G>>> = vec![None; *depth];
        if *x_slot < *depth {
            vals[*x_slot] = Some(target);
        }
        let guard_t = substitute_outer_slots(template, *depth, &vals)?;
        if ctx.scoped_term(&guard_t).is_err() {
            return None;
        }
        refs.push(lookup.find(ctx, &guard_t)?);
    }
    Some(refs)
}

fn materialize_class_schema<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    schema: &ClassIndSchema<G>,
    target: &CanonicalTerm<G>,
    target_guard_refs: &[crate::engines::ho_reduce::FactRef],
    pred_lam: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let pred_sc = ctx.scoped_term(pred_lam).ok()?;
    let target_sc = ctx.scoped_term(target).ok()?;
    let mut pf = materialize_ind_fact(schema.source, ctx, rec).ok()?;
    for step in &schema.pre_steps {
        pf = match step {
            ClassPreStep::ForallP => rec.prove_forall_elim(pf, pred_sc.clone()).ok()?,
            ClassPreStep::ForallTarget => rec.prove_forall_elim(pf, target_sc.clone()).ok()?,
            ClassPreStep::TargetGuard { guard_index } => {
                let g_pf =
                    materialize_ind_fact(*target_guard_refs.get(*guard_index)?, ctx, rec).ok()?;
                rec.prove_imp_elim(pf, g_pf).ok()?
            }
        };
    }
    let raw = pf.statement().term().clone();
    if let Some(norm) = beta_norm_ind_term(&raw, budget) {
        if norm != raw {
            let norm_sc = ctx.scoped_term(&norm).ok()?;
            pf = rec.prove_convert_in(ctx, pf, &norm_sc).ok()?;
        }
    }
    Some(pf)
}

#[derive(Clone, Copy)]
enum BinPreStep {
    ForallParam { param_index: usize },
    ParamGuard { guard_index: usize },
    ForallP,
    ForallTarget { target_idx: usize },
    TargetGuard { guard_index: usize },
}

/// Local binary relational induction schema (`∀params. ∀P:Set→Set→Prop. Base ∧ Step ⇒ ∀a b. R(a, b) ⇒ P a b`
/// or pre-target `∀params. ∀a b. R(a, b) ⇒ ∀P. Base ∧ Step ⇒ P a b`), strictly inside `superposition/induction.rs`.
struct BinaryRelIndSchema<G> {
    source: crate::engines::ho_reduce::FactRef,
    param_tys: Vec<CoreType>,
    param_slots: Vec<usize>,
    x_slots: [usize; 2],
    pre_steps: Vec<BinPreStep>,
    param_guards: Vec<(CanonicalTerm<G>, usize)>,
    target_guards: Vec<(CanonicalTerm<G>, usize)>,
    has_pred_guard: bool,
    is_strong: bool,
}

fn parse_binary_rel_ind_schema<G: Clone + Ord>(
    source: crate::engines::ho_reduce::FactRef,
    formula: &CanonicalTerm<G>,
    s2s2o_ty: &CoreType,
) -> Option<BinaryRelIndSchema<G>> {
    enum RawStep<'a, G> {
        Forall { slot: usize, ty: &'a CoreType },
        Imp { depth: usize, ant: &'a CanonicalTerm<G> },
    }
    let mut raw_steps: Vec<RawStep<'_, G>> = Vec::new();
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut cur = formula;
    let mut d = 0usize;
    for _ in 0..20 {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                raw_steps.push(RawStep::Forall { slot: d, ty });
                binder_tys.push(ty);
                d += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                raw_steps.push(RawStep::Imp {
                    depth: d,
                    ant: ant.as_ref(),
                });
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    if d < 3 || d > 7 {
        return None;
    }
    let CanonicalTerm::App(concl_pa, concl_b) = cur else {
        return None;
    };
    let CanonicalTerm::App(concl_p, concl_a) = concl_pa.as_ref() else {
        return None;
    };
    let (
        CanonicalTerm::Bound(p_end),
        CanonicalTerm::Bound(a_end),
        CanonicalTerm::Bound(b_end),
    ) = (concl_p.as_ref(), concl_a.as_ref(), concl_b.as_ref())
    else {
        return None;
    };
    if *p_end >= d
        || *a_end >= d
        || *b_end >= d
        || p_end == a_end
        || p_end == b_end
        || a_end == b_end
    {
        return None;
    }
    let p_slot = d - 1 - *p_end;
    let a_slot = d - 1 - *a_end;
    let b_slot = d - 1 - *b_end;
    if binder_tys[p_slot] != s2s2o_ty
        || *binder_tys[a_slot] != CoreType::Set
        || *binder_tys[b_slot] != CoreType::Set
    {
        return None;
    }

    let mut param_tys: Vec<CoreType> = Vec::new();
    let mut param_slots: Vec<usize> = Vec::new();
    let mut pre_steps: Vec<BinPreStep> = Vec::new();
    let mut param_guards: Vec<(CanonicalTerm<G>, usize)> = Vec::new();
    let mut target_guards: Vec<(CanonicalTerm<G>, usize)> = Vec::new();
    let mut raw_obligations: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut seen_obligation = false;
    let mut in_post = false;

    for ev in raw_steps {
        match ev {
            RawStep::Forall { slot, ty } => {
                if slot == p_slot {
                    if seen_obligation {
                        return None;
                    }
                    pre_steps.push(BinPreStep::ForallP);
                } else if slot == a_slot || slot == b_slot {
                    let target_idx = usize::from(slot == b_slot);
                    if seen_obligation {
                        in_post = true;
                    } else {
                        pre_steps.push(BinPreStep::ForallTarget { target_idx });
                    }
                } else {
                    if seen_obligation || param_tys.len() >= 4 {
                        return None;
                    }
                    let pidx = param_tys.len();
                    param_tys.push(ty.clone());
                    param_slots.push(slot);
                    pre_steps.push(BinPreStep::ForallParam { param_index: pidx });
                }
            }
            RawStep::Imp { depth, ant } => {
                let p_idx = (p_slot < depth).then(|| depth - 1 - p_slot);
                let a_idx = (a_slot < depth).then(|| depth - 1 - a_slot);
                let b_idx = (b_slot < depth).then(|| depth - 1 - b_slot);
                if p_idx.is_some_and(|pi| has_free_bound_idx(ant, pi)) {
                    if in_post
                        || raw_obligations.len() >= 6
                        || a_idx.is_some_and(|ai| has_free_bound_idx(ant, ai))
                        || b_idx.is_some_and(|bi| has_free_bound_idx(ant, bi))
                        || !term_size_le(ant, 512)
                    {
                        return None;
                    }
                    seen_obligation = true;
                    raw_obligations.push((ant, p_idx?));
                } else if a_idx.is_some_and(|ai| has_free_bound_idx(ant, ai))
                    || b_idx.is_some_and(|bi| has_free_bound_idx(ant, bi))
                {
                    if !term_size_le(ant, MAX_GUARD_SIZE) || target_guards.len() >= 6 {
                        return None;
                    }
                    let gi = target_guards.len();
                    target_guards.push((ant.clone(), depth));
                    if seen_obligation {
                        in_post = true;
                    } else {
                        pre_steps.push(BinPreStep::TargetGuard { guard_index: gi });
                    }
                } else if !seen_obligation
                    && !param_slots.is_empty()
                    && param_guards.len() < 4
                    && term_size_le(ant, MAX_GUARD_SIZE)
                    && param_slots
                        .iter()
                        .any(|&ps| ps < depth && has_free_bound_idx(ant, depth - 1 - ps))
                {
                    let gi = param_guards.len();
                    param_guards.push((ant.clone(), depth));
                    pre_steps.push(BinPreStep::ParamGuard { guard_index: gi });
                } else {
                    return None;
                }
            }
        }
    }

    if raw_obligations.is_empty() {
        return None;
    }
    let has_binary_rel_guard = target_guards.iter().any(|(tpl, depth)| {
        a_slot < *depth
            && b_slot < *depth
            && has_free_bound_idx(tpl, *depth - 1 - a_slot)
            && has_free_bound_idx(tpl, *depth - 1 - b_slot)
    });
    if !has_binary_rel_guard {
        return None;
    }

    let mut base_cnt = 0usize;
    let mut step_cnt = 0usize;
    let mut strong_cnt = 0usize;
    let mut pred_guard_cnt = 0usize;
    let mut total_branches = 0usize;
    for (ob, p_idx) in raw_obligations {
        let mut leaves = Vec::new();
        let mut st = vec![ob];
        while let Some(n) = st.pop() {
            if let CanonicalTerm::And(a, b) = n {
                if leaves.len() + st.len() < 8 {
                    st.push(b.as_ref());
                    st.push(a.as_ref());
                    continue;
                }
            }
            leaves.push(n);
        }
        for leaf in leaves {
            let mut lc = leaf;
            let mut inner_d = 0usize;
            let mut neg_p = 0usize;
            let mut has_strong_ih = false;
            for _ in 0..16 {
                match lc {
                    CanonicalTerm::Forall(_, b) => {
                        inner_d += 1;
                        lc = b.as_ref();
                    }
                    CanonicalTerm::Imp(a, r) => {
                        let pi = p_idx + inner_d;
                        if has_free_bound_idx(a, pi) {
                            neg_p += 1;
                            if matches!(a.as_ref(), CanonicalTerm::Forall(_, _)) {
                                has_strong_ih = true;
                            }
                        }
                        lc = r.as_ref();
                    }
                    _ => break,
                }
            }
            let pi = p_idx + inner_d;
            if let CanonicalTerm::App(hpa, hb) = lc {
                if let CanonicalTerm::App(hp, ha) = hpa.as_ref() {
                    if matches!(hp.as_ref(), CanonicalTerm::Bound(bi) if *bi == pi)
                        && !has_free_bound_idx(ha, pi)
                        && !has_free_bound_idx(hb, pi)
                    {
                        total_branches += 1;
                        if neg_p == 0 {
                            base_cnt += 1;
                        } else {
                            step_cnt += 1;
                            if has_strong_ih {
                                strong_cnt += 1;
                            }
                        }
                        continue;
                    }
                }
            }
            // Allow up to 2 predicate-compatibility guard obligations (e.g. `Proper`).
            if pred_guard_cnt < 2 && has_free_bound_idx(leaf, p_idx) {
                pred_guard_cnt += 1;
            } else {
                return None;
            }
        }
    }
    let is_strong = strong_cnt >= 1 && base_cnt == 0;
    if !is_strong && (total_branches < 2 || base_cnt == 0 || step_cnt == 0) {
        return None;
    }

    // Ensure every parameter occurs in at least one guard so bindings are inferable.
    if !param_tys.is_empty() {
        let mut covered = vec![false; param_tys.len()];
        for (tpl, depth) in param_guards.iter().chain(target_guards.iter()) {
            for (pidx, &pslot) in param_slots.iter().enumerate() {
                if pslot < *depth && has_free_bound_idx(tpl, *depth - 1 - pslot) {
                    covered[pidx] = true;
                }
            }
        }
        if !covered.iter().all(|&c| c) {
            return None;
        }
    }

    Some(BinaryRelIndSchema {
        source,
        param_tys,
        param_slots,
        x_slots: [a_slot, b_slot],
        pre_steps,
        param_guards,
        target_guards,
        has_pred_guard: pred_guard_cnt > 0,
        is_strong,
    })
}

/// First-order pattern match `template` (with binder slots `0..depth_at_guard`) against
/// concrete `term` in `ctx`, accumulating matched slot bindings into `slots`.
fn match_template_slots<G: Clone + PartialEq>(
    template: &CanonicalTerm<G>,
    term: &CanonicalTerm<G>,
    depth_at_guard: usize,
    inner_d: usize,
    slots: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    match (template, term) {
        (CanonicalTerm::Bound(i), _) => {
            if *i < inner_d {
                matches!(term, CanonicalTerm::Bound(j) if j == i)
            } else if *i < inner_d + depth_at_guard {
                let slot = depth_at_guard - 1 - (*i - inner_d);
                let Some(val) = unshift_free_term(term, inner_d) else {
                    return false;
                };
                if let Some(existing) = &slots[slot] {
                    existing == &val
                } else {
                    slots[slot] = Some(val);
                    true
                }
            } else {
                let expected = *i - depth_at_guard;
                matches!(term, CanonicalTerm::Bound(j) if *j == expected)
            }
        }
        (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => a == b,
        (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => a == b,
        (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => a == b,
        (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => a == b,
        (CanonicalTerm::Truth, CanonicalTerm::Truth)
        | (CanonicalTerm::Falsum, CanonicalTerm::Falsum) => true,
        (CanonicalTerm::Not(a), CanonicalTerm::Not(b)) => {
            match_template_slots(a, b, depth_at_guard, inner_d, slots)
        }
        (CanonicalTerm::App(a1, a2), CanonicalTerm::App(b1, b2))
        | (CanonicalTerm::And(a1, a2), CanonicalTerm::And(b1, b2))
        | (CanonicalTerm::Or(a1, a2), CanonicalTerm::Or(b1, b2))
        | (CanonicalTerm::Imp(a1, a2), CanonicalTerm::Imp(b1, b2)) => {
            match_template_slots(a1, b1, depth_at_guard, inner_d, slots)
                && match_template_slots(a2, b2, depth_at_guard, inner_d, slots)
        }
        (CanonicalTerm::Eq(t1, a1, a2), CanonicalTerm::Eq(t2, b1, b2)) => {
            t1 == t2
                && match_template_slots(a1, b1, depth_at_guard, inner_d, slots)
                && match_template_slots(a2, b2, depth_at_guard, inner_d, slots)
        }
        (CanonicalTerm::Forall(t1, b1), CanonicalTerm::Forall(t2, b2))
        | (CanonicalTerm::Exists(t1, b1), CanonicalTerm::Exists(t2, b2))
        | (CanonicalTerm::Lam(t1, b1), CanonicalTerm::Lam(t2, b2)) => {
            t1 == t2 && match_template_slots(b1, b2, depth_at_guard, inner_d + 1, slots)
        }
        _ => false,
    }
}

struct MatchedBinaryRel<G> {
    param_vals: Vec<CanonicalTerm<G>>,
    param_guard_refs: Vec<crate::engines::ho_reduce::FactRef>,
    targets: [CanonicalTerm<G>; 2],
    target_guard_refs: Vec<crate::engines::ho_reduce::FactRef>,
    target_guard_terms: Vec<CanonicalTerm<G>>,
}

fn match_binary_rel_schema<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &BinaryRelIndSchema<G>,
    local_hyps: &[(CanonicalTerm<G>, bool)],
) -> Vec<MatchedBinaryRel<G>> {
    let [a_slot, b_slot] = schema.x_slots;
    let Some((rel_tpl, rel_depth)) = schema.target_guards.iter().find(|(tpl, depth)| {
        a_slot < *depth
            && b_slot < *depth
            && has_free_bound_idx(tpl, *depth - 1 - a_slot)
            && has_free_bound_idx(tpl, *depth - 1 - b_slot)
    }) else {
        return Vec::new();
    };
    let max_slot = schema
        .param_slots
        .iter()
        .copied()
        .chain([a_slot, b_slot])
        .max()
        .unwrap_or(0)
        + 1;
    let mut out = Vec::new();
    for (ht, _) in local_hyps {
        if out.len() >= 4 {
            break;
        }
        let mut slots: Vec<Option<CanonicalTerm<G>>> = vec![None; max_slot.max(*rel_depth)];
        if !match_template_slots(rel_tpl, ht, *rel_depth, 0, &mut slots) {
            continue;
        }
        let (Some(a_val), Some(b_val)) = (slots[a_slot].clone(), slots[b_slot].clone()) else {
            continue;
        };
        if a_val == b_val
            || !ctx
                .scoped_term(&a_val)
                .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
            || !ctx
                .scoped_term(&b_val)
                .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
        {
            continue;
        }
        let mut param_vals = Vec::with_capacity(schema.param_tys.len());
        let mut params_ok = true;
        for (pidx, &pslot) in schema.param_slots.iter().enumerate() {
            let Some(pv) = slots.get(pslot).and_then(|v| v.clone()) else {
                params_ok = false;
                break;
            };
            if !ctx
                .scoped_term(&pv)
                .is_ok_and(|sc| *sc.core_type() == schema.param_tys[pidx])
            {
                params_ok = false;
                break;
            }
            param_vals.push(pv);
        }
        if !params_ok {
            continue;
        }
        let mut p_refs = Vec::with_capacity(schema.param_guards.len());
        let mut guards_ok = true;
        for (tpl, depth) in &schema.param_guards {
            let vals: Vec<Option<&CanonicalTerm<G>>> = (0..*depth)
                .map(|s| slots.get(s).and_then(|v| v.as_ref()))
                .collect();
            let Some(gt) = substitute_outer_slots(tpl, *depth, &vals) else {
                guards_ok = false;
                break;
            };
            let Some(fref) = lookup.find(ctx, &gt) else {
                guards_ok = false;
                break;
            };
            p_refs.push(fref);
        }
        if !guards_ok {
            continue;
        }
        let mut t_refs = Vec::with_capacity(schema.target_guards.len());
        let mut t_terms = Vec::with_capacity(schema.target_guards.len());
        for (tpl, depth) in &schema.target_guards {
            let vals: Vec<Option<&CanonicalTerm<G>>> = (0..*depth)
                .map(|s| slots.get(s).and_then(|v| v.as_ref()))
                .collect();
            let Some(gt) = substitute_outer_slots(tpl, *depth, &vals) else {
                guards_ok = false;
                break;
            };
            let Some(fref) = lookup.find(ctx, &gt) else {
                guards_ok = false;
                break;
            };
            t_refs.push(fref);
            t_terms.push(gt);
        }
        if !guards_ok {
            continue;
        }
        if !out
            .iter()
            .any(|m: &MatchedBinaryRel<G>| m.param_vals == param_vals && m.targets == [a_val.clone(), b_val.clone()])
        {
            out.push(MatchedBinaryRel {
                param_vals,
                param_guard_refs: p_refs,
                targets: [a_val, b_val],
                target_guard_refs: t_refs,
                target_guard_terms: t_terms,
            });
        }
    }
    out
}

/// Build `λx:Set. λy:Set. (H_1 ⇒ ... ⇒ H_m ⇒ goal)[a := x, b := y]`.
fn build_binary_rel_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    a: &CanonicalTerm<G>,
    b: &CanonicalTerm<G>,
    guard_terms: &[CanonicalTerm<G>],
    s2s2o_ty: &CoreType,
) -> Option<CanonicalTerm<G>> {
    let mut body = goal.clone();
    for h in guard_terms.iter().rev() {
        body = CanonicalTerm::Imp(Arc::new(h.clone()), Arc::new(body));
    }
    let after_a = abstract_free_subterm(&body, a)
        .unwrap_or_else(|| felix_core::shift_canonical(1, 0, &body));
    let b_sh = felix_core::shift_canonical(1, 0, b);
    let after_b = abstract_free_subterm(&after_a, &b_sh)
        .unwrap_or_else(|| felix_core::shift_canonical(1, 0, &after_a));
    let lam = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(after_b))),
    );
    if term_size_le(&lam, MAX_IND_PRED_SIZE)
        && ctx
            .scoped_term(&lam)
            .is_ok_and(|sc| sc.core_type() == s2s2o_ty)
    {
        Some(lam)
    } else {
        None
    }
}

fn materialize_binary_rel_schema<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    schema: &BinaryRelIndSchema<G>,
    cand: &SupIndCand<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut param_scs = Vec::with_capacity(cand.param_vals.len());
    for pv in &cand.param_vals {
        param_scs.push(ctx.scoped_term(pv).ok()?);
    }
    let pred_sc = ctx.scoped_term(&cand.pred_lam).ok()?;
    let mut pf = materialize_ind_fact(schema.source, ctx, rec).ok()?;
    for step in &schema.pre_steps {
        pf = match step {
            BinPreStep::ForallParam { param_index } => {
                rec.prove_forall_elim(pf, param_scs.get(*param_index)?.clone())
                    .ok()?
            }
            BinPreStep::ParamGuard { guard_index } => {
                let g_pf =
                    materialize_ind_fact(*cand.param_guard_refs.get(*guard_index)?, ctx, rec)
                        .ok()?;
                rec.prove_imp_elim(pf, g_pf).ok()?
            }
            BinPreStep::ForallP => rec.prove_forall_elim(pf, pred_sc.clone()).ok()?,
            BinPreStep::ForallTarget { target_idx } => {
                let t = if *target_idx == 0 {
                    cand.target.as_ref()?
                } else {
                    cand.target2.as_ref()?
                };
                let t_sc = ctx.scoped_term(t).ok()?;
                rec.prove_forall_elim(pf, t_sc).ok()?
            }
            BinPreStep::TargetGuard { guard_index } => {
                let g_pf =
                    materialize_ind_fact(*cand.target_guard_refs.get(*guard_index)?, ctx, rec)
                        .ok()?;
                rec.prove_imp_elim(pf, g_pf).ok()?
            }
        };
    }
    let raw = pf.statement().term().clone();
    if let Some(norm) = beta_norm_ind_term(&raw, budget) {
        if norm != raw {
            let norm_sc = ctx.scoped_term(&norm).ok()?;
            pf = rec.prove_convert_in(ctx, pf, &norm_sc).ok()?;
        }
    }
    Some(pf)
}

/// Fast zero-allocation prefix check: returns `true` iff `formula` binds a `Set → Prop`
/// predicate within its outer `Forall`/`Imp` spine (instant O(1) reject on pure FO axioms).
#[inline]
fn has_s2o_binder_prefix<G>(mut cur: &CanonicalTerm<G>, set_to_prop: &CoreType) -> bool {
    for _ in 0..10 {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if ty == set_to_prop {
                    return true;
                }
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(_, rest) => cur = rest.as_ref(),
            _ => return false,
        }
    }
    false
}

/// Fast Tier-2/3 check for whether `ref_ctx` or `premises` contains an induction schema whose
/// target guards actually match at least one `CoreType::Set` term in `ref_ctx`'s negated goal
/// hypotheses (allowing outer non-`Set` / HO binders in `ref_ctx`).
/// Prevents reserving induction budget on non-inductive problems and meters all scan work.
pub(super) fn has_induction_schema<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    budget: &mut BudgetTracker,
    progress: &mut Progress,
) -> bool {
    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let class_pred_ty = CoreType::Arrow(Arc::new(set_to_prop.clone()), Arc::new(CoreType::Prop));
    let s2s2o_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_prop.clone()));
    // Zero-allocation fast reject when no hypothesis or premise has an outer `Set → Prop`,
    // `(Set → Prop) → Prop`, or `Set → Set → Prop` binder.
    let any_schema_cand = ref_ctx.hypotheses().iter().take(16).any(|h| {
        has_s2o_binder_prefix(h.term(), &set_to_prop)
            || has_s2o_binder_prefix(h.term(), &class_pred_ty)
            || has_s2o_binder_prefix(h.term(), &s2s2o_ty)
    }) || premises.iter().take(384).any(|p| {
        has_s2o_binder_prefix(p.fact.term(), &set_to_prop)
            || has_s2o_binder_prefix(p.fact.term(), &class_pred_ty)
            || has_s2o_binder_prefix(p.fact.term(), &s2s2o_ty)
    });
    if !any_schema_cand {
        return false;
    }
    let mut set_goal_terms: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
    let mut class_goal_terms: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
    for h in ref_ctx.hypotheses().iter().take(16) {
        if let CanonicalTerm::Not(inner) = h.term() {
            if is_inductive_goal_term(inner) {
                collect_free_typed_subterms(ref_ctx, inner, &CoreType::Set, &mut set_goal_terms);
                collect_free_typed_subterms(ref_ctx, inner, &set_to_prop, &mut class_goal_terms);
            }
        }
    }
    let targets: Vec<CanonicalTerm<G>> = set_goal_terms
        .into_iter()
        .filter(|t| matches!(t, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)))
        .take(6)
        .collect();
    let class_targets: Vec<CanonicalTerm<G>> = class_goal_terms
        .into_iter()
        .filter(|t| matches!(t, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)))
        .take(4)
        .collect();
    let mut probe = budget.with_work_cap(512);
    let allowance = probe.remaining_work();
    let mut credit = 0usize;
    let mut found = false;
    'scan: {
        let mut schemas = Vec::new();
        let mut class_schemas = Vec::new();
        let mut binary_schemas = Vec::new();
        for (ix, h) in ref_ctx.hypotheses().iter().take(16).enumerate() {
            if !probe.prepay(2, &mut credit) {
                break;
            }
            let ht = h.term();
            if schemas.len() < 4 && has_s2o_binder_prefix(ht, &set_to_prop) {
                if let Some(s) =
                    parse_induction_schema(schema_hyp_ref(ref_ctx, ix), ht, &set_to_prop)
                {
                    schemas.push(s);
                }
            }
            if !class_targets.is_empty()
                && class_schemas.len() < 4
                && has_s2o_binder_prefix(ht, &class_pred_ty)
            {
                if let Some(cs) = parse_class_induction_schema(
                    schema_hyp_ref(ref_ctx, ix),
                    ht,
                    &set_to_prop,
                    &class_pred_ty,
                ) {
                    class_schemas.push(cs);
                }
            }
            if binary_schemas.len() < MAX_BINARY_SCHEMAS && has_s2o_binder_prefix(ht, &s2s2o_ty) {
                if let Some(bs) =
                    parse_binary_rel_ind_schema(schema_hyp_ref(ref_ctx, ix), ht, &s2s2o_ty)
                {
                    binary_schemas.push(bs);
                }
            }
        }
        for (ix, p) in premises.iter().take(384).enumerate() {
            if schemas.len() >= 4
                && (class_schemas.len() >= 4 || class_targets.is_empty())
                && binary_schemas.len() >= MAX_BINARY_SCHEMAS
            {
                break;
            }
            if !probe.prepay(1, &mut credit) {
                break;
            }
            let pt = p.fact.term();
            if schemas.len() < 4 && has_s2o_binder_prefix(pt, &set_to_prop) {
                if !probe.prepay(2, &mut credit) {
                    break;
                }
                if let Some(s) = parse_induction_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &set_to_prop,
                ) {
                    schemas.push(s);
                }
            }
            if !class_targets.is_empty()
                && class_schemas.len() < 4
                && has_s2o_binder_prefix(pt, &class_pred_ty)
            {
                if !probe.prepay(2, &mut credit) {
                    break;
                }
                if let Some(cs) = parse_class_induction_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &set_to_prop,
                    &class_pred_ty,
                ) {
                    class_schemas.push(cs);
                }
            }
            if binary_schemas.len() < MAX_BINARY_SCHEMAS && has_s2o_binder_prefix(pt, &s2s2o_ty) {
                if !probe.prepay(2, &mut credit) {
                    break;
                }
                if let Some(bs) = parse_binary_rel_ind_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &s2s2o_ty,
                ) {
                    binary_schemas.push(bs);
                }
            }
        }
        if schemas.is_empty() && class_schemas.is_empty() && binary_schemas.is_empty() {
            break 'scan;
        }
        // Pure universal `ForallP`-only induction schemas (`∀P. Base ∧ Step ⇒ ∀x. P(x)`) can
        // also fire on Skolem-abstracted derived ground negative units even when the top-level
        // negated goal has no free `Set` target (e.g. `¬((∀m n. ...) ⇔ (∀n. ...))`).
        if schemas
            .iter()
            .any(|s| s.pre_steps.iter().all(|st| matches!(st, PrePostStep::ForallP)))
        {
            found = true;
            break 'scan;
        }
        let lookup = GuardLookup::build(ref_ctx, premises, &[], &mut probe, &mut credit);
        for s in &schemas {
            for t in &targets {
                if let CanonicalTerm::Global(g) = t {
                    if s.ctor_heads.contains(g) {
                        continue;
                    }
                }
                if !match_schema_guards(ref_ctx, &lookup, s, t, &mut probe, &mut credit).is_empty()
                {
                    found = true;
                    break 'scan;
                }
            }
        }
        for cs in &class_schemas {
            for t in &class_targets {
                if let CanonicalTerm::Global(g) = t {
                    if cs.ctor_heads.contains(g) {
                        continue;
                    }
                }
                if match_class_schema_guards(ref_ctx, &lookup, cs, t).is_some() {
                    found = true;
                    break 'scan;
                }
            }
        }
        if !binary_schemas.is_empty() {
            let local_hyps: Vec<(CanonicalTerm<G>, bool)> = ref_ctx
                .hypotheses()
                .iter()
                .take(24)
                .filter(|h| term_size_le(h.term(), MAX_GUARD_SIZE) && is_quantifier_free_term(h.term()))
                .map(|h| (h.term().clone(), false))
                .collect();
            for bs in &binary_schemas {
                if !match_binary_rel_schema(ref_ctx, &lookup, bs, &local_hyps).is_empty() {
                    found = true;
                    break 'scan;
                }
            }
        }
    }
    let spent = allowance.saturating_sub(probe.remaining_work());
    budget.settle(allowance, &probe);
    progress.charge(spent, 0);
    found
}

enum SupIndSchemaKind {
    Set(usize),
    Class(usize),
    Binary(usize),
}

struct SupIndCand<G> {
    schema_kind: SupIndSchemaKind,
    param_vals: Vec<CanonicalTerm<G>>,
    param_guard_refs: Vec<crate::engines::ho_reduce::FactRef>,
    target: Option<CanonicalTerm<G>>,
    target2: Option<CanonicalTerm<G>>,
    target_guard_refs: Vec<crate::engines::ho_reduce::FactRef>,
    pred_lam: CanonicalTerm<G>,
    priority: (u8, usize, usize),
}

/// Collect `(function_head, arg_index)` recursive positions for `schema`, starting from
/// `collect_schema_rec_positions` and also recursively flattening `Forall`/`Imp`/`And`-packed
/// defining axioms (e.g. HOL4 `∀n m. (0+m=m) & (m+0=m) & (SUC(m)+n=...) & (m+SUC(n)=...)`)
/// across up to 192 premises.
fn collect_rec_positions_flat_and<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    schema: &InductionSchema<G>,
    budget: &mut BudgetTracker,
) -> BTreeSet<(G, usize)> {
    let mut positions = collect_schema_rec_positions(ref_ctx, premises, schema, budget);
    if schema.ctor_heads.is_empty() {
        return positions;
    }
    let mut credit = 0usize;
    let scan_term = |root: &CanonicalTerm<G>,
                     positions: &mut BTreeSet<(G, usize)>,
                     budget: &mut BudgetTracker,
                     credit: &mut usize| {
        let mut todo: Vec<&CanonicalTerm<G>> = vec![root];
        let mut visits = 0usize;
        while let Some(node) = todo.pop() {
            visits += 1;
            if visits > 512 || !budget.prepay(1, credit) {
                break;
            }
            match node {
                CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b)
                | CanonicalTerm::Lam(_, b) => todo.push(b.as_ref()),
                CanonicalTerm::And(a, b)
                | CanonicalTerm::Or(a, b)
                | CanonicalTerm::Imp(a, b)
                | CanonicalTerm::Eq(_, a, b) => {
                    todo.push(b.as_ref());
                    todo.push(a.as_ref());
                }
                CanonicalTerm::Not(a) => todo.push(a.as_ref()),
                CanonicalTerm::App(_, _) => {
                    let (head, args) = node.application_spine();
                    if let CanonicalTerm::Global(f) = head {
                        if args.len() <= 4
                            && !schema.ctor_heads.contains(f)
                            && !schema.guard_heads.contains(f)
                        {
                            for (k, arg) in args.iter().enumerate() {
                                if let CanonicalTerm::Global(c) = arg.application_spine().0 {
                                    if schema.ctor_heads.contains(c) {
                                        positions.insert((f.clone(), k));
                                    }
                                }
                            }
                        }
                    }
                    for arg in args.into_iter().rev() {
                        todo.push(arg);
                    }
                    if !matches!(head, CanonicalTerm::App(_, _)) {
                        todo.push(head);
                    }
                }
                _ => {}
            }
        }
    };
    for h in ref_ctx.hypotheses().iter().take(24) {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        scan_term(h.term(), &mut positions, budget, &mut credit);
    }
    for (ix, p) in premises.iter().take(192).enumerate() {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        if schema.source == crate::engines::ho_reduce::FactRef::Premise(ix) {
            continue;
        }
        scan_term(p.fact.term(), &mut positions, budget, &mut credit);
    }
    positions
}

/// Attempt post-demodulation structural induction injection in `ref_ctx`, returning a proof
/// of `ref_ctx ⊢ Falsum` if any instantiated induction schema unlocks a refutation.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_post_demod_induction<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    demod_goals: &[CanonicalTerm<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
) -> SearchResult<G> {
    try_post_demod_induction_inner(
        ref_ctx, premises, demod_goals, budget, rec, progress, 0, None, None,
    )
}

/// Fast early mid-saturation induction probe (`<= 2` top candidates, no nested recursion)
/// triggered on Tier-3 after `strategy[0]` harvests fresh `demod_goals`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_early_induction_probe<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    demod_goals: &[CanonicalTerm<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
) -> SearchResult<G> {
    try_post_demod_induction_inner(
        ref_ctx,
        premises,
        demod_goals,
        budget,
        rec,
        progress,
        1,
        Some(2),
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_post_demod_induction_inner<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    demod_goals: &[CanonicalTerm<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
    ind_depth: u8,
    max_attempts_override: Option<usize>,
    skip_pred: Option<&CanonicalTerm<G>>,
) -> SearchResult<G> {
    let min_entry_work = if ind_depth == 0 { 2_048 } else { 1_024 };
    if !budget.is_tier2() || budget.remaining_work() < min_entry_work {
        return Ok(None);
    }

    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let class_pred_ty = CoreType::Arrow(Arc::new(set_to_prop.clone()), Arc::new(CoreType::Prop));
    let s2s2o_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_prop.clone()));
    let mut acct_start = budget.remaining_work();
    let flush_work = |budget: &BudgetTracker, progress: &mut Progress, mark: &mut usize| {
        let now = budget.remaining_work();
        progress.charge(mark.saturating_sub(now), 0);
        *mark = now;
    };
    let mut credit = 0usize;
    let mut schemas: Vec<InductionSchema<G>> = Vec::new();
    let mut class_schemas: Vec<ClassIndSchema<G>> = Vec::new();
    let mut binary_schemas: Vec<BinaryRelIndSchema<G>> = Vec::new();
    for (ix, h) in ref_ctx.hypotheses().iter().take(24).enumerate() {
        if !budget.prepay(2, &mut credit) {
            break;
        }
        let ht = h.term();
        if matches!(ht, CanonicalTerm::Forall(_, _)) {
            if schemas.len() < MAX_SCHEMAS && has_s2o_binder_prefix(ht, &set_to_prop) {
                if let Some(s) =
                    parse_induction_schema(schema_hyp_ref(ref_ctx, ix), ht, &set_to_prop)
                {
                    schemas.push(s);
                }
            }
            if class_schemas.len() < 4 && has_s2o_binder_prefix(ht, &class_pred_ty) {
                if let Some(cs) = parse_class_induction_schema(
                    schema_hyp_ref(ref_ctx, ix),
                    ht,
                    &set_to_prop,
                    &class_pred_ty,
                ) {
                    class_schemas.push(cs);
                }
            }
            if binary_schemas.len() < MAX_BINARY_SCHEMAS && has_s2o_binder_prefix(ht, &s2s2o_ty) {
                if let Some(bs) =
                    parse_binary_rel_ind_schema(schema_hyp_ref(ref_ctx, ix), ht, &s2s2o_ty)
                {
                    binary_schemas.push(bs);
                }
            }
        }
    }
    for (ix, p) in premises.iter().take(384).enumerate() {
        if (schemas.len() >= MAX_SCHEMAS
            && class_schemas.len() >= 4
            && binary_schemas.len() >= MAX_BINARY_SCHEMAS)
            || !budget.prepay(1, &mut credit)
        {
            break;
        }
        let pt = p.fact.term();
        if matches!(pt, CanonicalTerm::Forall(_, _)) {
            if schemas.len() < MAX_SCHEMAS && has_s2o_binder_prefix(pt, &set_to_prop) {
                if !budget.prepay(2, &mut credit) {
                    break;
                }
                if let Some(s) = parse_induction_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &set_to_prop,
                ) {
                    schemas.push(s);
                }
            }
            if class_schemas.len() < 4 && has_s2o_binder_prefix(pt, &class_pred_ty) {
                if !budget.prepay(2, &mut credit) {
                    break;
                }
                if let Some(cs) = parse_class_induction_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &set_to_prop,
                    &class_pred_ty,
                ) {
                    class_schemas.push(cs);
                }
            }
            if binary_schemas.len() < MAX_BINARY_SCHEMAS && has_s2o_binder_prefix(pt, &s2s2o_ty) {
                if !budget.prepay(2, &mut credit) {
                    break;
                }
                if let Some(bs) = parse_binary_rel_ind_schema(
                    crate::engines::ho_reduce::FactRef::Premise(ix),
                    pt,
                    &s2s2o_ty,
                ) {
                    binary_schemas.push(bs);
                }
            }
        }
    }
    if schemas.is_empty() && class_schemas.is_empty() && binary_schemas.is_empty() {
        flush_work(budget, progress, &mut acct_start);
        return Ok(None);
    }

    // Collect positive goal formulas `Φ` (Skolem-free demodulated goals + negated hypotheses in
    // `ref_ctx`) AND closed Skolem-abstracted induction predicates `λx:Set. ∀ȳ:Set. Φ(x, ȳ)`
    // harvested from derived ground negative units during saturation!
    let mut goal_props: Vec<(CanonicalTerm<G>, bool)> = Vec::new();
    let mut demod_lams: Vec<CanonicalTerm<G>> = Vec::new();
    let is_nested = skip_pred.is_some();
    let ctx_has_neg_goal = |g: &CanonicalTerm<G>| -> bool {
        let mut concl = g;
        while let CanonicalTerm::Imp(_, r) = concl {
            concl = r.as_ref();
        }
        ref_ctx.hypotheses().iter().any(|h| {
            matches!(
                h.term(),
                CanonicalTerm::Not(inner) if inner.as_ref() == g || inner.as_ref() == concl
            )
        })
    };
    for g in demod_goals {
        if matches!(g, CanonicalTerm::Lam(CoreType::Set, _)) {
            if demod_lams.len() < 24
                && term_size_le(g, MAX_IND_PRED_SIZE)
                && !demod_lams.contains(g)
                && ref_ctx
                    .scoped_term(g)
                    .is_ok_and(|sc| *sc.core_type() == set_to_prop)
            {
                demod_lams.push(g.clone());
            }
        } else if goal_props.len() < 4
            && is_inductive_goal_term(g)
            && !(is_nested && ctx_has_neg_goal(g))
            && !goal_props.iter().any(|(x, _)| x == g)
        {
            goal_props.push((g.clone(), true));
        }
    }
    if !(is_nested && (!demod_lams.is_empty() || !goal_props.is_empty())) {
        for h in ref_ctx.hypotheses() {
            if goal_props.len() >= 6 {
                break;
            }
            if let CanonicalTerm::Not(inner) = h.term() {
                if is_inductive_goal_term(inner)
                    && !goal_props.iter().any(|(x, _)| x == inner.as_ref())
                {
                    goal_props.push((inner.as_ref().clone(), false));
                }
            }
        }
    }
    if goal_props.is_empty() && demod_lams.is_empty() {
        flush_work(budget, progress, &mut acct_start);
        return Ok(None);
    }

    // Collect compact QF local hypotheses for guard folding (excluding `Not(Φ)` goal negations).
    let mut local_qf_hyps: Vec<(CanonicalTerm<G>, bool)> = Vec::new();
    for h in ref_ctx.hypotheses() {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        let ht = h.term();
        if !term_size_le(ht, MAX_GUARD_SIZE) || !is_quantifier_free_term(ht) {
            continue;
        }
        if let CanonicalTerm::Not(inner) = ht {
            if goal_props.iter().any(|(gp, _)| gp == inner.as_ref()) {
                continue;
            }
        }
        let is_sort = is_unary_sort_guard(ht).is_some();
        local_qf_hyps.push((ht.clone(), is_sort));
    }

    let guard_lookup = GuardLookup::build(ref_ctx, premises, &[], budget, &mut credit);
    let rec_positions: Vec<BTreeSet<(G, usize)>> = schemas
        .iter()
        .map(|s| collect_rec_positions_flat_and(ref_ctx, premises, s, budget))
        .collect();

    let mut cands: Vec<SupIndCand<G>> = Vec::new();
    let mut seen: BTreeSet<(
        u8,
        usize,
        Vec<CanonicalTerm<G>>,
        Option<CanonicalTerm<G>>,
        Option<CanonicalTerm<G>>,
        CanonicalTerm<G>,
    )> = BTreeSet::new();
    let schema_has_pre_target = |s: &InductionSchema<G>| {
        s.pre_steps
            .iter()
            .any(|st| matches!(st, PrePostStep::ForallTarget))
    };

    // Optional neural `Advisor::synthesize(SynthesisTask::InductionPred)` inside superposition!
    // Strictly zero overhead when unguided (`crate::guidance::synthesizes()` check).
    #[cfg(feature = "guidance")]
    if crate::guidance::synthesizes() && !schemas.is_empty() {
        if let Some((lead_goal, _)) = goal_props.first() {
            if let Ok(lead_sc) = ref_ctx.scoped_term(lead_goal) {
                let tier = if budget.is_tier3() { 3 } else { 2 };
                let prem_refs: Vec<&CanonicalTerm<G>> = premises
                    .iter()
                    .take(crate::guidance::MAX_SYNTH_PREMISES)
                    .map(|p| p.fact.term())
                    .collect();
                let prem_trunc = premises.len() > prem_refs.len();
                let verified = crate::guidance::suggest_terms(
                    crate::guidance::SynthesisTask::InductionPred,
                    tier,
                    ref_ctx,
                    &lead_sc,
                    &prem_refs,
                    premises.len(),
                    prem_trunc,
                    &set_to_prop,
                );
                let mut lead_sets = BTreeSet::new();
                collect_free_typed_subterms(ref_ctx, lead_goal, &CoreType::Set, &mut lead_sets);
                let lead_targets: Vec<CanonicalTerm<G>> = lead_sets
                    .into_iter()
                    .filter(|t| {
                        matches!(t, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_))
                            && ref_ctx
                                .scoped_term(t)
                                .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
                    })
                    .take(4)
                    .collect();
                for (rank, lam_sc) in verified.into_iter().take(4).enumerate() {
                    let lam = lam_sc.term().clone();
                    for (s_idx, schema) in schemas.iter().enumerate() {
                        let pre_t = schema_has_pre_target(schema);
                        for target in &lead_targets {
                            if let CanonicalTerm::Global(g) = target {
                                if schema.ctor_heads.contains(g) {
                                    continue;
                                }
                            }
                            for mg in match_schema_guards(
                                ref_ctx,
                                &guard_lookup,
                                schema,
                                target,
                                budget,
                                &mut credit,
                            ) {
                                let t_key = pre_t.then(|| target.clone());
                                if seen.insert((
                                    0,
                                    s_idx,
                                    mg.param_vals.clone(),
                                    t_key,
                                    None,
                                    lam.clone(),
                                )) {
                                    cands.push(SupIndCand {
                                        schema_kind: SupIndSchemaKind::Set(s_idx),
                                        param_vals: mg.param_vals,
                                        param_guard_refs: mg.param_guard_refs,
                                        target: Some(target.clone()),
                                        target2: None,
                                        target_guard_refs: mg.target_guard_refs,
                                        pred_lam: lam.clone(),
                                        priority: (0, rank, s_idx),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    for (gp_idx, (gp, is_demod)) in goal_props.iter().enumerate() {
        let mut set_terms = BTreeSet::new();
        if !schemas.is_empty() {
            if is_quantifier_free_term(gp) {
                collect_set_subterms(ref_ctx, gp, &mut set_terms);
            } else {
                collect_free_typed_subterms(ref_ctx, gp, &CoreType::Set, &mut set_terms);
            }
        }
        let atom_terms: Vec<CanonicalTerm<G>> = set_terms
            .iter()
            .filter(|t| {
                matches!(t, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_))
                    && ref_ctx
                        .scoped_term(t)
                        .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
            })
            .take(6)
            .cloned()
            .collect();
        let repeated_apps: Vec<CanonicalTerm<G>> = set_terms
            .iter()
            .filter(|t| {
                matches!(t, CanonicalTerm::App(_, _))
                    && count_term_occurrences(gp, t) >= 2
                    && ref_ctx
                        .scoped_term(t)
                        .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
            })
            .take(2)
            .cloned()
            .collect();

        for (s_idx, schema) in schemas.iter().enumerate() {
            let rec_pos = &rec_positions[s_idx];
            let strong_pen = u8::from(schema.is_strong);
            let pred_guard_pen = u8::from(schema.has_pred_guard);
            let schema_pen = strong_pen + pred_guard_pen;
            let demod_tier = if *is_demod { 1 } else { 2 };
            let pre_t = schema_has_pre_target(schema);
            let is_ctor_const = |t: &CanonicalTerm<G>| {
                matches!(t, CanonicalTerm::Global(g) if schema.ctor_heads.contains(g))
            };

            for (t_rank, target) in atom_terms.iter().enumerate() {
                if is_ctor_const(target) {
                    continue;
                }
                if !budget.prepay(1, &mut credit) {
                    break;
                }
                let matched = match_schema_guards(
                    ref_ctx,
                    &guard_lookup,
                    schema,
                    target,
                    budget,
                    &mut credit,
                );
                if matched.is_empty() {
                    continue;
                }
                let rec_score = score_ind_target_positions(gp, target, rec_pos);
                let inv_score = 64usize.saturating_sub(rec_score.min(64));
                let occs = classify_target_occurrences(gp, target, rec_pos);

                let target_is_bound = matches!(target, CanonicalTerm::Bound(_));
                let mut gen_terms: Vec<CanonicalTerm<G>> = atom_terms
                    .iter()
                    .filter(|other| {
                        *other != target
                            && !is_ctor_const(other)
                            && (!target_is_bound || matches!(other, CanonicalTerm::Bound(_)))
                    })
                    .take(MAX_GEN_TERMS)
                    .cloned()
                    .collect();
                // Rank accumulator variables (appearing alongside `target` in a recursive-head
                // application) first so single-accumulator generalization fires before blind subsets.
                gen_terms.sort_by_key(|other| {
                    std::cmp::Reverse(occurs_as_rec_accumulator(gp, target, other, rec_pos))
                });
                let has_rec_acc = gen_terms
                    .first()
                    .is_some_and(|g| occurs_as_rec_accumulator(gp, target, g, rec_pos));

                for mg in matched {
                    let t_key = pre_t.then(|| target.clone());
                    let guard_terms = collect_fold_guards(
                        target,
                        &gen_terms,
                        &mg.target_guard_terms,
                        &local_qf_hyps,
                    );
                    if !gen_terms.is_empty() {
                        if let Some(pred_lam) = build_typed_generalized_pred(
                            ref_ctx,
                            &CoreType::Set,
                            gp,
                            target,
                            &gen_terms,
                            &guard_terms,
                        ) {
                            if seen.insert((
                                0,
                                s_idx,
                                mg.param_vals.clone(),
                                t_key.clone(),
                                None,
                                pred_lam.clone(),
                            )) {
                                // Prioritize accumulator generalization when `target` is in a
                                // recursive position alongside an accumulator variable.
                                let acc_bonus = usize::from(has_rec_acc && rec_score > 0);
                                cands.push(SupIndCand {
                                    schema_kind: SupIndSchemaKind::Set(s_idx),
                                    param_vals: mg.param_vals.clone(),
                                    param_guard_refs: mg.param_guard_refs.clone(),
                                    target: Some(target.clone()),
                                    target2: None,
                                    target_guard_refs: mg.target_guard_refs.clone(),
                                    pred_lam,
                                    priority: (
                                        demod_tier + schema_pen,
                                        inv_score.saturating_sub(acc_bonus * 4),
                                        gp_idx * 8 + t_rank,
                                    ),
                                });
                            }
                        }
                        // When 2..=3 auxiliary variables exist, also emit single-variable
                        // accumulator generalization `λx. ∀y. [g(y) ⇒] Φ(x, y)` for the top
                        // accumulator candidate so fixed parameters are not over-generalized.
                        if gen_terms.len() >= 2 {
                            for (a_rank, acc_var) in gen_terms.iter().take(2).enumerate() {
                                let single = std::slice::from_ref(acc_var);
                                let single_guards = collect_fold_guards(
                                    target,
                                    single,
                                    &mg.target_guard_terms,
                                    &local_qf_hyps,
                                );
                                if let Some(pred_lam) = build_typed_generalized_pred(
                                    ref_ctx,
                                    &CoreType::Set,
                                    gp,
                                    target,
                                    single,
                                    &single_guards,
                                ) {
                                    if seen.insert((
                                        0,
                                        s_idx,
                                        mg.param_vals.clone(),
                                        t_key.clone(),
                                        None,
                                        pred_lam.clone(),
                                    )) {
                                        let is_acc =
                                            occurs_as_rec_accumulator(gp, target, acc_var, rec_pos);
                                        cands.push(SupIndCand {
                                            schema_kind: SupIndSchemaKind::Set(s_idx),
                                            param_vals: mg.param_vals.clone(),
                                            param_guard_refs: mg.param_guard_refs.clone(),
                                            target: Some(target.clone()),
                                            target2: None,
                                            target_guard_refs: mg.target_guard_refs.clone(),
                                            pred_lam,
                                            priority: (
                                                demod_tier + schema_pen,
                                                inv_score.saturating_sub(usize::from(is_acc) * 2)
                                                    + a_rank,
                                                gp_idx * 8 + t_rank + 1,
                                            ),
                                        });
                                    }
                                }
                            }
                        }
                    }

                    // Pillar D1 (`indgen`): automatic active/passive subterm generalization when
                    // `target` occurs `2..=5` times in `gp` (e.g. `add_acc(n, n) = add(n, n)`,
                    // `rev(app(xs, xs)) = app(rev(xs), rev(xs))`, `dvd(x, x + x)`).
                    if (2..=5).contains(&occs.len()) {
                        let all_mask: u8 = (1u8 << occs.len()) - 1;
                        let active_mask: u8 = occs
                            .iter()
                            .enumerate()
                            .filter(|(_, &a)| a)
                            .fold(0u8, |m, (i, _)| m | (1u8 << i));
                        // On equalities `LHS = RHS`, detect how many occurrences of `target` fall
                        // in `LHS` so balanced masks (where both `z` and `y` appear on both sides
                        // of `=`, and all `z`-occurrences sit in active slots) rank first!
                        let lhs_occ_count: Option<usize> = match gp {
                            CanonicalTerm::Eq(_, l, _) => {
                                let l_occs = classify_target_occurrences(l, target, rec_pos);
                                (l_occs.len() > 0 && l_occs.len() < occs.len())
                                    .then_some(l_occs.len())
                            }
                            _ => None,
                        };
                        let is_balanced_eq_mask = |m: u8| -> bool {
                            let Some(lc) = lhs_occ_count else {
                                return false;
                            };
                            let l_mask: u8 = (1u8 << lc) - 1;
                            let r_mask: u8 = all_mask ^ l_mask;
                            let un = all_mask ^ m;
                            (m & l_mask) != 0
                                && (m & r_mask) != 0
                                && (un & l_mask) != 0
                                && (un & r_mask) != 0
                        };
                        let mut emitted_univ: Vec<u8> = Vec::new();
                        // (0) Balanced active-subset masks on equalities (`z` & `y` on both sides,
                        //     every `z` bit active): e.g. `add_acc(z, y) = add(z, y)` and
                        //     `rev(app(z, y)) = app(rev(y), rev(z))`.
                        if lhs_occ_count.is_some() {
                            for m in 1u8..all_mask {
                                if emitted_univ.len() >= 3 {
                                    break;
                                }
                                if (m & !active_mask) == 0 && is_balanced_eq_mask(m) {
                                    if let Some(pred_lam) = build_masked_indgen_pred(
                                        ref_ctx,
                                        gp,
                                        target,
                                        m,
                                        true,
                                        &mg.target_guard_terms,
                                    ) {
                                        if seen.insert((
                                            0,
                                            s_idx,
                                            mg.param_vals.clone(),
                                            t_key.clone(),
                                            None,
                                            pred_lam.clone(),
                                        )) {
                                            let rank_off = emitted_univ.len();
                                            cands.push(SupIndCand {
                                                schema_kind: SupIndSchemaKind::Set(s_idx),
                                                param_vals: mg.param_vals.clone(),
                                                param_guard_refs: mg.param_guard_refs.clone(),
                                                target: Some(target.clone()),
                                                target2: None,
                                                target_guard_refs: mg.target_guard_refs.clone(),
                                                pred_lam,
                                                priority: (
                                                    demod_tier + schema_pen,
                                                    inv_score.saturating_sub(3) + rank_off,
                                                    gp_idx * 8 + t_rank + 1,
                                                ),
                                            });
                                            emitted_univ.push(m);
                                        }
                                    }
                                }
                            }
                        }
                        if active_mask != 0 && active_mask != all_mask {
                            // (i) Active occurrences -> `z`, passive occurrences -> `∀y. [tg(y) ⇒]`.
                            let unbalanced_pen = u8::from(
                                lhs_occ_count.is_some() && !is_balanced_eq_mask(active_mask),
                            );
                            if !emitted_univ.contains(&active_mask) {
                                if let Some(pred_lam) = build_masked_indgen_pred(
                                    ref_ctx,
                                    gp,
                                    target,
                                    active_mask,
                                    true,
                                    &mg.target_guard_terms,
                                ) {
                                    if seen.insert((
                                        0,
                                        s_idx,
                                        mg.param_vals.clone(),
                                        t_key.clone(),
                                        None,
                                        pred_lam.clone(),
                                    )) {
                                        cands.push(SupIndCand {
                                            schema_kind: SupIndSchemaKind::Set(s_idx),
                                            param_vals: mg.param_vals.clone(),
                                            param_guard_refs: mg.param_guard_refs.clone(),
                                            target: Some(target.clone()),
                                            target2: None,
                                            target_guard_refs: mg.target_guard_refs.clone(),
                                            pred_lam,
                                            priority: (
                                                demod_tier + schema_pen + unbalanced_pen,
                                                inv_score.saturating_sub(2),
                                                gp_idx * 8 + t_rank + 2,
                                            ),
                                        });
                                        emitted_univ.push(active_mask);
                                    }
                                }
                            }
                            // (ii) Active occurrences -> `z`, passive occurrences stay fixed `target`.
                            if let Some(pred_lam) = build_masked_indgen_pred(
                                ref_ctx,
                                gp,
                                target,
                                active_mask,
                                false,
                                &mg.target_guard_terms,
                            ) {
                                if seen.insert((
                                    0,
                                    s_idx,
                                    mg.param_vals.clone(),
                                    t_key.clone(),
                                    None,
                                    pred_lam.clone(),
                                )) {
                                    cands.push(SupIndCand {
                                        schema_kind: SupIndSchemaKind::Set(s_idx),
                                        param_vals: mg.param_vals.clone(),
                                        param_guard_refs: mg.param_guard_refs.clone(),
                                        target: Some(target.clone()),
                                        target2: None,
                                        target_guard_refs: mg.target_guard_refs.clone(),
                                        pred_lam,
                                        priority: (
                                            demod_tier + schema_pen + 1,
                                            inv_score,
                                            gp_idx * 8 + t_rank + 3,
                                        ),
                                    });
                                }
                            }
                        }
                        // (iii) Up to 4 bounded subset masks (skipping `0`, `all_mask`, already emitted).
                        if budget.is_tier3() || active_mask == 0 || active_mask == all_mask {
                            let mut emitted = 0usize;
                            let mut sub_masks: Vec<u8> = Vec::new();
                            if lhs_occ_count.is_some() {
                                for m in 1u8..all_mask {
                                    if is_balanced_eq_mask(m) && !emitted_univ.contains(&m) {
                                        sub_masks.push(m);
                                    }
                                }
                            }
                            for i in 0..occs.len() {
                                let m = 1u8 << i;
                                if m != active_mask
                                    && m != all_mask
                                    && !emitted_univ.contains(&m)
                                    && !sub_masks.contains(&m)
                                {
                                    sub_masks.push(m);
                                }
                            }
                            if occs.len() >= 3 {
                                for m in 1u8..all_mask {
                                    if m.count_ones() == 2
                                        && m != active_mask
                                        && !emitted_univ.contains(&m)
                                        && !sub_masks.contains(&m)
                                    {
                                        sub_masks.push(m);
                                    }
                                }
                            }
                            for m in sub_masks {
                                if emitted >= 4 {
                                    break;
                                }
                                let univ = occs.len() <= 4;
                                if let Some(pred_lam) = build_masked_indgen_pred(
                                    ref_ctx,
                                    gp,
                                    target,
                                    m,
                                    univ,
                                    &mg.target_guard_terms,
                                ) {
                                    if seen.insert((
                                        0,
                                        s_idx,
                                        mg.param_vals.clone(),
                                        t_key.clone(),
                                        None,
                                        pred_lam.clone(),
                                    )) {
                                        cands.push(SupIndCand {
                                            schema_kind: SupIndSchemaKind::Set(s_idx),
                                            param_vals: mg.param_vals.clone(),
                                            param_guard_refs: mg.param_guard_refs.clone(),
                                            target: Some(target.clone()),
                                            target2: None,
                                            target_guard_refs: mg.target_guard_refs.clone(),
                                            pred_lam,
                                            priority: (
                                                demod_tier + schema_pen + 1,
                                                inv_score + 2 + emitted,
                                                gp_idx * 8 + t_rank + 4,
                                            ),
                                        });
                                        emitted += 1;
                                    }
                                }
                            }
                        }
                    }

                    let direct_guards =
                        collect_fold_guards(target, &[], &mg.target_guard_terms, &local_qf_hyps);
                    if let Some(pred_lam) = build_typed_generalized_pred(
                        ref_ctx,
                        &CoreType::Set,
                        gp,
                        target,
                        &[],
                        &direct_guards,
                    ) {
                        if seen.insert((
                            0,
                            s_idx,
                            mg.param_vals.clone(),
                            t_key,
                            None,
                            pred_lam.clone(),
                        )) {
                            cands.push(SupIndCand {
                                schema_kind: SupIndSchemaKind::Set(s_idx),
                                param_vals: mg.param_vals,
                                param_guard_refs: mg.param_guard_refs,
                                target: Some(target.clone()),
                                target2: None,
                                target_guard_refs: mg.target_guard_refs,
                                pred_lam,
                                priority: (
                                    demod_tier + schema_pen + u8::from(!gen_terms.is_empty()),
                                    inv_score,
                                    gp_idx * 8 + t_rank,
                                ),
                            });
                        }
                    }
                }
            }

            // Common-subterm generalization: replace repeated `App` subterm `sub` with `z`,
            // plus on Tier-3 up to 2 single-occurrence compound `App` subterms sitting directly
            // in an active `rec_pos` argument slot (e.g. `drop(n, xs)` inside `last(drop(n, xs))`).
            let mut app_cands: Vec<(CanonicalTerm<G>, bool)> = repeated_apps
                .iter()
                .map(|s| (s.clone(), false))
                .collect();
            if budget.is_tier3() {
                for single_app in collect_active_single_compound_apps(
                    ref_ctx,
                    gp,
                    rec_pos,
                    &schema.ctor_heads,
                    &schema.guard_heads,
                ) {
                    if !app_cands.iter().any(|(x, _)| x == &single_app) {
                        app_cands.push((single_app, true));
                    }
                }
            }
            for (c_rank, (sub, is_single)) in app_cands.iter().enumerate() {
                for mg in match_schema_guards(
                    ref_ctx,
                    &guard_lookup,
                    schema,
                    sub,
                    budget,
                    &mut credit,
                ) {
                    let sub_guards =
                        collect_fold_guards(sub, &[], &mg.target_guard_terms, &local_qf_hyps);
                    if let Some(pred_lam) = build_typed_generalized_pred(
                        ref_ctx,
                        &CoreType::Set,
                        gp,
                        sub,
                        &[],
                        &sub_guards,
                    ) {
                        let t_key = pre_t.then(|| sub.clone());
                        if seen.insert((
                            0,
                            s_idx,
                            mg.param_vals.clone(),
                            t_key,
                            None,
                            pred_lam.clone(),
                        )) {
                            cands.push(SupIndCand {
                                schema_kind: SupIndSchemaKind::Set(s_idx),
                                param_vals: mg.param_vals,
                                param_guard_refs: mg.param_guard_refs,
                                target: Some(sub.clone()),
                                target2: None,
                                target_guard_refs: mg.target_guard_refs,
                                pred_lam,
                                priority: (
                                    demod_tier + schema_pen + u8::from(*is_single),
                                    if *is_single { 12 + c_rank } else { 8 + c_rank },
                                    gp_idx,
                                ),
                            });
                        }
                    }
                }
            }
        }

        // Class-typed (`Set → Prop`) structural induction candidates (e.g. TH0/ZF class schemas).
        if !class_schemas.is_empty() {
            let mut class_terms = BTreeSet::new();
            collect_free_typed_subterms(ref_ctx, gp, &set_to_prop, &mut class_terms);
            let class_atoms: Vec<CanonicalTerm<G>> = class_terms
                .into_iter()
                .filter(|t| matches!(t, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)))
                .take(4)
                .collect();
            for (cs_idx, cschema) in class_schemas.iter().enumerate() {
                let strong_pen = u8::from(cschema.is_strong);
                let demod_tier = if *is_demod { 1 } else { 2 };
                let pre_t = cschema
                    .pre_steps
                    .iter()
                    .any(|st| matches!(st, ClassPreStep::ForallTarget));
                for (t_rank, target) in class_atoms.iter().enumerate() {
                    if let CanonicalTerm::Global(g) = target {
                        if cschema.ctor_heads.contains(g) {
                            continue;
                        }
                    }
                    let Some(guard_refs) =
                        match_class_schema_guards(ref_ctx, &guard_lookup, cschema, target)
                    else {
                        continue;
                    };
                    if let Some(pred_lam) =
                        build_typed_generalized_pred(ref_ctx, &set_to_prop, gp, target, &[], &[])
                    {
                        let t_key = pre_t.then(|| target.clone());
                        if seen.insert((1, cs_idx, Vec::new(), t_key, None, pred_lam.clone())) {
                            cands.push(SupIndCand {
                                schema_kind: SupIndSchemaKind::Class(cs_idx),
                                param_vals: Vec::new(),
                                param_guard_refs: Vec::new(),
                                target: Some(target.clone()),
                                target2: None,
                                target_guard_refs: guard_refs,
                                pred_lam,
                                priority: (demod_tier + strong_pen, 16 + t_rank, gp_idx),
                            });
                        }
                    }
                }
            }
        }

        // Pillar D3: Binary relational induction candidates (`∀P:Set→Set→Prop. ... ⇒ R(a, b) ⇒ P a b`).
        if !binary_schemas.is_empty() {
            let demod_tier = if *is_demod { 1 } else { 2 };
            for (bs_idx, bschema) in binary_schemas.iter().enumerate() {
                let schema_pen = u8::from(bschema.is_strong) + u8::from(bschema.has_pred_guard);
                let pre_t = bschema
                    .pre_steps
                    .iter()
                    .any(|st| matches!(st, BinPreStep::ForallTarget { .. }));
                for (m_rank, mb) in
                    match_binary_rel_schema(ref_ctx, &guard_lookup, bschema, &local_qf_hyps)
                        .into_iter()
                        .enumerate()
                {
                    let [ref a_t, ref b_t] = mb.targets;
                    if !contains_subterm_at0(gp, a_t) && !contains_subterm_at0(gp, b_t) {
                        continue;
                    }
                    let extra_guards: Vec<CanonicalTerm<G>> = local_qf_hyps
                        .iter()
                        .filter(|(ht, _)| {
                            !mb.target_guard_terms.contains(ht)
                                && (contains_subterm_at0(ht, a_t) || contains_subterm_at0(ht, b_t))
                        })
                        .take(3)
                        .map(|(ht, _)| ht.clone())
                        .collect();
                    let variants: [&[CanonicalTerm<G>]; 2] = [&extra_guards, &[]];
                    for (v_idx, g_slice) in variants.iter().enumerate() {
                        if v_idx == 1 && extra_guards.is_empty() {
                            continue;
                        }
                        if let Some(pred_lam) = build_binary_rel_pred(
                            ref_ctx,
                            gp,
                            a_t,
                            b_t,
                            g_slice,
                            &s2s2o_ty,
                        ) {
                            let t1_k = pre_t.then(|| a_t.clone());
                            let t2_k = pre_t.then(|| b_t.clone());
                            if seen.insert((
                                2,
                                bs_idx,
                                mb.param_vals.clone(),
                                t1_k,
                                t2_k,
                                pred_lam.clone(),
                            )) {
                                cands.push(SupIndCand {
                                    schema_kind: SupIndSchemaKind::Binary(bs_idx),
                                    param_vals: mb.param_vals.clone(),
                                    param_guard_refs: mb.param_guard_refs.clone(),
                                    target: Some(a_t.clone()),
                                    target2: Some(b_t.clone()),
                                    target_guard_refs: mb.target_guard_refs.clone(),
                                    pred_lam,
                                    priority: (
                                        demod_tier + schema_pen,
                                        6 + m_rank * 2 + v_idx,
                                        gp_idx,
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // Skolem-abstracted closed predicates `λx:Set. ∀ȳ:Set. Φ(x, ȳ)` from derived ground
    // negative units (e.g. `hol4_th0__005306` `¬(f(m) < f(m + (sk_p + 1)))` ->
    // `λx. ∀m. f(m) < f(m + (x + 1))`): instantiate pure `ForallP`-only universal schemas directly!
    if !demod_lams.is_empty() && !schemas.is_empty() {
        for (l_rank, lam) in demod_lams.iter().enumerate() {
            let CanonicalTerm::Lam(_, lam_body) = lam else {
                continue;
            };
            let mut inner: &CanonicalTerm<G> = lam_body.as_ref();
            let mut inner_foralls = 0usize;
            while let CanonicalTerm::Forall(CoreType::Set, body) = inner {
                inner_foralls += 1;
                inner = body.as_ref();
            }
            let lam_var = CanonicalTerm::Bound(inner_foralls);
            for (s_idx, schema) in schemas.iter().enumerate() {
                if !schema
                    .pre_steps
                    .iter()
                    .all(|st| matches!(st, PrePostStep::ForallP))
                {
                    continue;
                }
                let rec_score = score_ind_target_positions(inner, &lam_var, &rec_positions[s_idx]);
                let total_occs = count_term_occurrences(inner, &lam_var);
                let occ_pen = total_occs.saturating_sub(1).min(4);
                let mut sz = 0usize;
                let mut st = vec![inner];
                while let Some(n) = st.pop() {
                    sz += 1;
                    if sz >= 48 {
                        break;
                    }
                    match n {
                        CanonicalTerm::Forall(_, b)
                        | CanonicalTerm::Exists(_, b)
                        | CanonicalTerm::Lam(_, b) => st.push(b.as_ref()),
                        CanonicalTerm::Not(a) => st.push(a.as_ref()),
                        CanonicalTerm::App(a, b)
                        | CanonicalTerm::And(a, b)
                        | CanonicalTerm::Or(a, b)
                        | CanonicalTerm::Imp(a, b)
                        | CanonicalTerm::Eq(_, a, b) => {
                            st.push(b.as_ref());
                            st.push(a.as_ref());
                        }
                        _ => {}
                    }
                }
                let inv_score = 64usize
                    .saturating_sub(rec_score.min(60))
                    .saturating_add(occ_pen);
                let schema_pen = u8::from(schema.is_strong) + u8::from(schema.has_pred_guard);
                if seen.insert((0, s_idx, Vec::new(), None, None, lam.clone())) {
                    cands.push(SupIndCand {
                        schema_kind: SupIndSchemaKind::Set(s_idx),
                        param_vals: Vec::new(),
                        param_guard_refs: Vec::new(),
                        target: None,
                        target2: None,
                        target_guard_refs: Vec::new(),
                        pred_lam: lam.clone(),
                        priority: (1 + schema_pen, inv_score, sz * 64 + l_rank),
                    });
                }
            }
        }
    }

    if let Some(sp) = skip_pred {
        cands.retain(|c| &c.pred_lam != sp);
    }
    if cands.is_empty() {
        flush_work(budget, progress, &mut acct_start);
        return Ok(None);
    }
    cands.sort_by_key(|c| c.priority);
    let has_rich_schemas =
        schemas.iter().any(|s| s.is_strong || s.has_pred_guard) || !binary_schemas.is_empty();
    let default_max = if budget.is_tier3() {
        if has_rich_schemas {
            MAX_INJECT_ATTEMPTS_T3_RICH
        } else {
            MAX_INJECT_ATTEMPTS_T3
        }
    } else {
        MAX_INJECT_ATTEMPTS
    };
    let max_attempts = max_attempts_override.unwrap_or(default_max);
    cands.truncate(max_attempts);

    // Lazily precompute FO-only premise indices if `ref_ctx` itself is pure FO so injected FO
    // induction passes avoid HO `HoApp` premise noise.
    let mut ho_credit = 0usize;
    let mut ctx_has_ho = ref_ctx.types().iter().any(|ty| *ty != CoreType::Set);
    if !ctx_has_ho {
        for h in ref_ctx.hypotheses() {
            if crate::dag::term_is_higher_order(ref_ctx, h.term(), budget, &mut ho_credit)
                != Some(false)
            {
                ctx_has_ho = true;
                break;
            }
        }
    }
    let fo_keep: Option<Vec<usize>> = if !ctx_has_ho && premises.len() <= 1_024 {
        let mut keep = Vec::with_capacity(premises.len());
        let mut ok = true;
        for (ix, p) in premises.iter().enumerate() {
            match crate::dag::term_is_higher_order(ref_ctx, p.fact.term(), budget, &mut ho_credit) {
                Some(false) => keep.push(ix),
                Some(true) => {}
                None => {
                    ok = false;
                    break;
                }
            }
        }
        (ok && !keep.is_empty() && keep.len() < premises.len()).then_some(keep)
    } else {
        None
    };

    let total = cands.len();
    let top_tied = cands.len() >= 2
        && cands[0].priority.0 == cands[1].priority.0
        && cands[0].priority.1 == cands[1].priority.1
        && (cands[0].priority.2 / 64) == (cands[1].priority.2 / 64);
    let min_cand_work = if ind_depth == 0 { 1_024 } else { 512 };
    for (idx, cand) in cands.into_iter().enumerate() {
        let rem = budget.remaining_work();
        if rem < min_cand_work {
            break;
        }
        let left = total - idx;
        let share = if left == 1 {
            rem
        } else if idx == 0 && !top_tied {
            percent(rem, 50).clamp(min_cand_work, rem)
        } else if top_tied && idx <= 1 {
            percent(rem, if idx == 0 { 35 } else { 45 }).clamp(min_cand_work, rem)
        } else {
            (rem / left).clamp(min_cand_work, rem)
        };

        let mut trial = rec.clone();
        let Some(ind_pf) = (match cand.schema_kind {
            SupIndSchemaKind::Set(s_idx) => materialize_instantiated_schema(
                ref_ctx,
                &schemas[s_idx],
                &cand,
                budget,
                &mut trial,
            ),
            SupIndSchemaKind::Class(cs_idx) => cand.target.as_ref().and_then(|t| {
                materialize_class_schema(
                    ref_ctx,
                    &class_schemas[cs_idx],
                    t,
                    &cand.target_guard_refs,
                    &cand.pred_lam,
                    budget,
                    &mut trial,
                )
            }),
            SupIndSchemaKind::Binary(bs_idx) => materialize_binary_rel_schema(
                ref_ctx,
                &binary_schemas[bs_idx],
                &cand,
                budget,
                &mut trial,
            ),
        }) else {
            flush_work(budget, progress, &mut acct_start);
            if let Some(why) = trial.rejection() {
                progress.failed::<G>(why)?;
            }
            continue;
        };
        let ind_stmt = ind_pf.statement().clone();
        // Check if `ind_stmt` is pure FO to decide whether FO-only premise subset is safe.
        let use_fo_keep = fo_keep.as_deref().filter(|_| {
            crate::dag::term_is_higher_order(ref_ctx, ind_stmt.term(), budget, &mut ho_credit)
                == Some(false)
        });
        flush_work(budget, progress, &mut acct_start);
        let ext_ctx = ref_ctx.extend_hypothesis(ind_stmt.clone());

        let mut child = budget.with_work_cap(share);
        let allowance = child.remaining_work();
        // Pillar D4: On Tier-3 at `ind_depth == 0`, reserve ~25% of `child` (at least 1_536w)
        // for depth-2 nested induction whenever `s1`/`s2` exhaust while harvesting fresh
        // `inner_demod_goals`.
        let allow_nested = ind_depth == 0 && child.is_tier3() && allowance >= 3_072;
        let sat_cap = if allow_nested {
            let nested_res = percent(allowance, 28).max(1_536).min(allowance / 2);
            allowance.saturating_sub(nested_res).max(1_536)
        } else {
            allowance
        };
        let mut sat_budget = child.with_work_cap(sat_cap);
        let sat_allow = sat_budget.remaining_work();
        let sat_res = if let Some(keep) = use_fo_keep {
            let sub_prems: Vec<SolverPremise<'_, G>> = keep
                .iter()
                .map(|&ix| SolverPremise {
                    name: premises[ix].name,
                    fact: premises[ix].fact,
                    source: premises[ix].source,
                })
                .collect();
            match trial.with_premise_subset(keep) {
                Ok(mut sub_rec) => {
                    let res = refute_injected_ctx(
                        &ext_ctx,
                        &sub_prems,
                        &mut sat_budget,
                        &mut sub_rec,
                        progress,
                        allow_nested,
                    );
                    if matches!(res, Ok((Some(_), _))) {
                        trial.commit_context_child(sub_rec);
                    }
                    res
                }
                Err(err) => {
                    progress.failed::<G>(err.reason())?;
                    Ok((None, Vec::new()))
                }
            }
        } else {
            refute_injected_ctx(
                &ext_ctx,
                premises,
                &mut sat_budget,
                &mut trial,
                progress,
                allow_nested,
            )
        };
        child.settle(sat_allow, &sat_budget);
        let (mut refuted, inner_demod_goals) = sat_res?;
        if refuted.is_none()
            && allow_nested
            && !inner_demod_goals.is_empty()
            && child.remaining_work() >= 1_024
        {
            refuted = try_post_demod_induction_inner(
                &ext_ctx,
                premises,
                &inner_demod_goals,
                &mut child,
                &mut trial,
                progress,
                1,
                Some(2),
                Some(&cand.pred_lam),
            )?;
        }
        budget.settle(allowance, &child);
        acct_start = budget.remaining_work();

        if let Some(fal_pf) = refuted {
            let discharged = trial
                .prove_imp_intro(ind_stmt, fal_pf)
                .and_then(|imp| trial.prove_imp_elim(imp, ind_pf));
            match discharged {
                Ok(pf) => {
                    *rec = trial;
                    return Ok(Some(pf));
                }
                Err(err) => {
                    progress.failed::<G>(err.reason())?;
                }
            }
        }
    }

    flush_work(budget, progress, &mut acct_start);
    Ok(None)
}

fn collect_fold_guards<G: Clone + Eq>(
    target: &CanonicalTerm<G>,
    gen_terms: &[CanonicalTerm<G>],
    target_guard_terms: &[CanonicalTerm<G>],
    local_qf_hyps: &[(CanonicalTerm<G>, bool)],
) -> Vec<CanonicalTerm<G>> {
    let mut out: Vec<CanonicalTerm<G>> = Vec::new();
    let mut non_sort_cnt = 0usize;
    for (ht, is_sort) in local_qf_hyps {
        if !*is_sort || out.len() >= 6 {
            continue;
        }
        if target_guard_terms.contains(ht) || out.contains(ht) {
            continue;
        }
        if let Some(arg) = is_unary_sort_guard(ht) {
            if gen_terms.contains(arg) {
                out.push(ht.clone());
            }
        }
    }
    for (ht, is_sort) in local_qf_hyps {
        if *is_sort || non_sort_cnt >= 3 || out.len() >= 6 {
            continue;
        }
        if target_guard_terms.contains(ht) || out.contains(ht) {
            continue;
        }
        if contains_subterm_at0(ht, target)
            || gen_terms.iter().any(|gt| contains_subterm_at0(ht, gt))
        {
            out.push(ht.clone());
            non_sort_cnt += 1;
        }
    }
    out
}

/// Instantiate `schema` with `cand`'s parameters, `pred_lam`, and any `pre_steps` guards,
/// then β-normalize the resulting implication (`Base => Step => ∀x. P(x)`) into pure FO.
fn materialize_instantiated_schema<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    schema: &InductionSchema<G>,
    cand: &SupIndCand<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut param_scs = Vec::with_capacity(cand.param_vals.len());
    for pv in &cand.param_vals {
        param_scs.push(ctx.scoped_term(pv).ok()?);
    }
    let pred_sc = ctx.scoped_term(&cand.pred_lam).ok()?;

    let mut pf = materialize_ind_fact(schema.source, ctx, rec).ok()?;
    for step in &schema.pre_steps {
        pf = match step {
            PrePostStep::ForallParam { param_index } => {
                rec.prove_forall_elim(pf, param_scs.get(*param_index)?.clone())
                    .ok()?
            }
            PrePostStep::ParamGuard { guard_index, .. } => {
                let g_pf =
                    materialize_ind_fact(*cand.param_guard_refs.get(*guard_index)?, ctx, rec)
                        .ok()?;
                rec.prove_imp_elim(pf, g_pf).ok()?
            }
            PrePostStep::ForallP => rec.prove_forall_elim(pf, pred_sc.clone()).ok()?,
            PrePostStep::ForallTarget => {
                let target_sc = ctx.scoped_term(cand.target.as_ref()?).ok()?;
                rec.prove_forall_elim(pf, target_sc).ok()?
            }
            PrePostStep::TargetGuard { guard_index, .. } => {
                let g_pf =
                    materialize_ind_fact(*cand.target_guard_refs.get(*guard_index)?, ctx, rec)
                        .ok()?;
                rec.prove_imp_elim(pf, g_pf).ok()?
            }
        };
    }

    let raw = pf.statement().term().clone();
    if let Some(norm) = beta_norm_ind_term(&raw, budget) {
        if norm != raw {
            let norm_sc = ctx.scoped_term(&norm).ok()?;
            pf = rec.prove_convert_in(ctx, pf, &norm_sc).ok()?;
        }
    }
    Some(pf)
}

fn refute_injected_ctx<G: Clone + Ord>(
    ext_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
    harvest_demod_goals: bool,
) -> Result<(Option<BuiltProof<G>>, Vec<CanonicalTerm<G>>), crate::RejectionReason> {
    let mut table = SymTable::new();
    let before = budget.remaining_work();
    let prepared = clausify_problem(ext_ctx, premises, &mut table, budget);
    progress.charge(before - budget.remaining_work(), 0);
    let (inputs, _) = match prepared {
        Ok(p) if !p.0.is_empty() => p,
        Err(IncompleteReason::Rejected(why)) => return Err(why),
        _ => return Ok((None, Vec::new())),
    };
    let surviving = prune_pure_literal_clauses(&inputs, table.len(), |s| {
        matches!(table.kind(s), SymKind::HoApp | SymKind::PropTrue)
    });
    if surviving.is_empty() {
        return Ok((None, Vec::new()));
    }
    let very_large = surviving.len() >= 256;
    let meta = table.snapshot_meta();

    let mut s1 = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Lookahead,
        true,
        true,
        true,
        if very_large { 4 } else { 0 },
        15,
        false,
        false,
    );
    let has_ho = table.has_ho_app();
    s1.use_avatar = true;
    s1.use_urr = true;
    s1.relaxed_dom = 2;
    s1.cost_normalize = true;
    s1.ext_res = has_ho;
    s1.demand_choice = has_ho;

    let mut s2 = StrategySpec::tier1(
        OrderingKind::Lpo,
        LitSelection::BestNegEq,
        true,
        false,
        true,
        if very_large { 4 } else { 0 },
        20,
        false,
        false,
    );
    s2.prec_kind = SymPrecedenceKind::Arity;
    s2.awr_age = 1;
    s2.awr_weight = 5;
    s2.use_avatar = true;
    s2.relaxed_dom = 2;
    s2.cost_normalize = true;
    s2.ext_res = has_ho;
    s2.demand_choice = has_ho;

    let mut inner_demod_goals: Vec<CanonicalTerm<G>> = Vec::new();
    for (i, strat) in [s1, s2].into_iter().enumerate() {
        let rem = budget.remaining_work();
        if rem < 256 {
            break;
        }
        let pass_cap = if i == 0 {
            percent(rem, 55).clamp(256, rem)
        } else {
            rem
        };
        let outcome = saturate_pass_avatar(&inputs, &surviving, &[], strat, &meta, budget, pass_cap);
        progress.record(&outcome);
        match outcome {
            SaturationOutcome::Refuted {
                arena,
                empty_clause,
                ..
            } => {
                let proof = progress.rebuild(ext_ctx, rec, budget, |trial, budget| {
                    reconstruct_refutation_in_ctx(
                        empty_clause,
                        &arena,
                        ext_ctx,
                        &table,
                        trial,
                        budget,
                    )
                })?;
                if proof.is_some() {
                    return Ok((proof, Vec::new()));
                }
            }
            SaturationOutcome::BudgetExhausted { demod_goals, .. }
            | SaturationOutcome::ClauseLimit { demod_goals, .. }
                if harvest_demod_goals =>
            {
                collect_canonical_demod_goals(&demod_goals, &table, ext_ctx, &mut inner_demod_goals);
            }
            _ => {}
        }
    }
    Ok((None, inner_demod_goals))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::cnf::enter_refutation_context;
    use crate::engines::EngineResult;
    use crate::{PremiseSource, SolverBudget, SolverProblem, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};

    #[test]
    fn post_demod_induction_solves_and_replays_with_outer_ho_binder() {
        use CoreType::{Prop, Set};
        let s2s = CoreType::arrow(Set, Set);
        let s2p = CoreType::arrow(Set, Prop);
        let s2s2s = CoreType::arrow(Set, s2s.clone());
        let (s2s_c, s2p_c, s2s2s_c) = (s2s.clone(), s2p.clone(), s2s2s.clone());
        let ctx = ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(move |id: &u32| match id {
                0 => Some(Set),             // O
                1 => Some(s2s_c.clone()),   // S
                2 => Some(s2p_c.clone()),   // nat
                3 => Some(s2s2s_c.clone()), // add
                _ => None,
            }),
        );
        let zero = CanonicalTerm::Global(0u32);
        let succ = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(1), x);
        let nat = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(3), x), y)
        };

        // Premise 0: Peano induction `∀P:Set→Prop. P O ⇒ (∀x. nat x ⇒ P x ⇒ P (S x)) ⇒ ∀n. nat n ⇒ P n`.
        let ind_schema = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::imp(
                                CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                CanonicalTerm::app(
                                    CanonicalTerm::Bound(1),
                                    succ(CanonicalTerm::Bound(0)),
                                ),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        // Premise 1: `∀y. add O y = y`.
        let add_zero = CanonicalTerm::forall(
            Set,
            CanonicalTerm::eq_term(Set, add(zero.clone(), CanonicalTerm::Bound(0)), CanonicalTerm::Bound(0)),
        );
        // Premise 2: `∀x y. add (S x) y = S (add x y)`.
        let add_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::eq_term(
                    Set,
                    add(succ(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                    succ(add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        );

        let f0 = felix_core::check_canonical_core(ctx.global_typing(), &ind_schema).unwrap();
        let f1 = felix_core::check_canonical_core(ctx.global_typing(), &add_zero).unwrap();
        let f2 = felix_core::check_canonical_core(ctx.global_typing(), &add_succ).unwrap();
        let premises = [
            SolverPremise {
                name: "nat_ind",
                fact: &f0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "add_zero",
                fact: &f1,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "add_succ",
                fact: &f2,
                source: PremiseSource::Imported,
            },
        ];

        // Goal has an outer higher-order binder `∀f : Set → Set` AND `∀n : Set`!
        // `∀f : Set → Set. (∀y. f (S y) = S (f y)) ⇒ ∀n : Set. nat n ⇒ f (add n O) = f n`
        let f_comm_s = CanonicalTerm::forall(
            Set,
            CanonicalTerm::eq_term(
                Set,
                CanonicalTerm::app(CanonicalTerm::Bound(1), succ(CanonicalTerm::Bound(0))),
                succ(CanonicalTerm::app(
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                )),
            ),
        );
        let goal_term = CanonicalTerm::forall(
            s2s.clone(),
            CanonicalTerm::imp(
                f_comm_s,
                CanonicalTerm::forall(
                    Set,
                    CanonicalTerm::imp(
                        nat(CanonicalTerm::Bound(0)),
                        CanonicalTerm::eq_term(
                            Set,
                            CanonicalTerm::app(
                                CanonicalTerm::Bound(1),
                                add(CanonicalTerm::Bound(0), zero.clone()),
                            ),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let goal = ctx.scoped_term(&goal_term).unwrap();

        let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).unwrap();
        assert!(
            ref_ctx.types().iter().any(|t| *t == s2s),
            "ref_ctx must contain the outer HO binder Set→Set"
        );
        let mut b_probe = BudgetTracker::new_tier3(SolverBudget {
            max_work: 32_768,
            max_clauses: 4_096,
            ..SolverBudget::default()
        });
        let mut progress = Progress::new();
        assert!(
            has_induction_schema(&ref_ctx, &premises, &mut b_probe, &mut progress),
            "has_induction_schema must recognize Set target n despite outer HO binder f"
        );

        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new_tier3(SolverBudget {
            max_work: 65_536,
            max_clauses: 4_096,
            max_proof_nodes: 32_768,
        });
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 32_768);
        let EngineResult::Proved { proof, .. } =
            super::super::run(&problem, &mut b, &mut rec)
        else {
            panic!("post-demodulation induction failed with outer HO binder");
        };
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| premises[ix].fact.clone())
            .collect();
        let stmt = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(stmt.term(), &goal_term);
    }

    #[test]
    fn quantified_goal_and_class_typed_induction_solve_and_replay() {
        use CoreType::{Prop, Set};
        let s2s = CoreType::arrow(Set, Set);
        let s2p = CoreType::arrow(Set, Prop);
        let s2s2s = CoreType::arrow(Set, s2s.clone());
        let class_pred = CoreType::arrow(s2p.clone(), Prop);
        let ins_ty = CoreType::arrow(Set, CoreType::arrow(s2p.clone(), s2p.clone()));
        let (s2s_c, s2p_c, s2s2s_c, cp_c, ins_c) = (
            s2s.clone(),
            s2p.clone(),
            s2s2s.clone(),
            class_pred.clone(),
            ins_ty.clone(),
        );
        let ctx = ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(move |id: &u32| match id {
                0 => Some(Set),               // O
                1 => Some(s2s_c.clone()),     // S
                2 => Some(s2p_c.clone()),     // nat
                3 => Some(s2s2s_c.clone()),   // add
                4 => Some(s2s2s_c.clone()),   // half_rel / double
                10 => Some(s2p_c.clone()),    // empty_c : Set -> Prop
                11 => Some(ins_c.clone()),    // ins_c : Set -> (Set -> Prop) -> (Set -> Prop)
                12 => Some(cp_c.clone()),     // fin_c : (Set -> Prop) -> Prop
                13 => Some(cp_c.clone()),     // good_c : (Set -> Prop) -> Prop
                _ => None,
            }),
        );
        let zero = CanonicalTerm::Global(0u32);
        let succ = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(1), x);
        let nat = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(3), x), y)
        };

        // --- Part A: Quantified negated goal `∀n. nat n ⇒ ∃y. add n O = y ∧ y = n` ---
        // After outer stripping, `ref_ctx` contains `Not(Exists(Set, add(n, O) = y ∧ y = n))`!
        let ind_schema = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::imp(
                                CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                CanonicalTerm::app(
                                    CanonicalTerm::Bound(1),
                                    succ(CanonicalTerm::Bound(0)),
                                ),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let add_zero = CanonicalTerm::forall(
            Set,
            CanonicalTerm::eq_term(
                Set,
                add(zero.clone(), CanonicalTerm::Bound(0)),
                CanonicalTerm::Bound(0),
            ),
        );
        let add_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::eq_term(
                    Set,
                    add(succ(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                    succ(add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        );
        let f0 = felix_core::check_canonical_core(ctx.global_typing(), &ind_schema).unwrap();
        let f1 = felix_core::check_canonical_core(ctx.global_typing(), &add_zero).unwrap();
        let f2 = felix_core::check_canonical_core(ctx.global_typing(), &add_succ).unwrap();
        let prems_a = [
            SolverPremise { name: "nat_ind", fact: &f0, source: PremiseSource::Imported },
            SolverPremise { name: "add_zero", fact: &f1, source: PremiseSource::Imported },
            SolverPremise { name: "add_succ", fact: &f2, source: PremiseSource::Imported },
        ];
        // Quantified goal `∀n. nat n ⇒ ∃y. add n O = y ∧ y = n`
        let goal_a_term = CanonicalTerm::forall(
            Set,
            CanonicalTerm::imp(
                nat(CanonicalTerm::Bound(0)),
                CanonicalTerm::Exists(
                    Set,
                    Arc::new(CanonicalTerm::And(
                        Arc::new(CanonicalTerm::eq_term(
                            Set,
                            add(CanonicalTerm::Bound(1), zero.clone()),
                            CanonicalTerm::Bound(0),
                        )),
                        Arc::new(CanonicalTerm::eq_term(
                            Set,
                            CanonicalTerm::Bound(0),
                            CanonicalTerm::Bound(1),
                        )),
                    )),
                ),
            ),
        );
        let goal_a = ctx.scoped_term(&goal_a_term).unwrap();
        let (ref_a, _) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut bp = BudgetTracker::new_tier3(SolverBudget::default());
        let mut pr = Progress::new();
        assert!(
            has_induction_schema(&ref_a, &prems_a, &mut bp, &mut pr),
            "has_induction_schema must accept quantified negated goal Not(Exists(...))"
        );
        let prob_a = SolverProblem {
            ctx: &ctx,
            goal: &goal_a,
            premises: &prems_a,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut ba = BudgetTracker::new_tier3(SolverBudget {
            max_work: 65_536,
            max_clauses: 4_096,
            max_proof_nodes: 32_768,
        });
        let mut rec_a = ProofReconstructor::new(&ctx, &prems_a, 0, 32_768);
        let EngineResult::Proved { proof: pf_a, .. } =
            super::super::run(&prob_a, &mut ba, &mut rec_a)
        else {
            panic!("quantified goal Not(Exists(...)) induction must prove");
        };
        let imp_a: Vec<_> = rec_a
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a[ix].fact.clone())
            .collect();
        let stmt_a = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a,
            ctx.types(),
            ctx.hypotheses(),
            pf_a.derivation(),
        )
        .unwrap();
        assert_eq!(stmt_a.term(), &goal_a_term);

        // --- Part B: Class-typed (`Set → Prop`) structural induction `(Set → Prop) → Prop` ---
        let empty_c = CanonicalTerm::Global(10u32);
        let ins_c_fn = |x: CanonicalTerm<u32>, c: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(11), x), c)
        };
        let fin_c = |c: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(12), c);
        let good_c = |c: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(13), c);

        // ∀P:(Set→Prop)→Prop. P empty_c ⇒ (∀C:Set→Prop. ∀x:Set. fin_c C ⇒ P C ⇒ P (ins_c x C)) ⇒ ∀C:Set→Prop. fin_c C ⇒ P C
        let class_ind = CanonicalTerm::forall(
            class_pred.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Bound(0), empty_c.clone()),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        s2p.clone(),
                        CanonicalTerm::forall(
                            Set,
                            CanonicalTerm::imp(
                                fin_c(CanonicalTerm::Bound(1)),
                                CanonicalTerm::imp(
                                    CanonicalTerm::app(
                                        CanonicalTerm::Bound(2),
                                        CanonicalTerm::Bound(1),
                                    ),
                                    CanonicalTerm::app(
                                        CanonicalTerm::Bound(2),
                                        ins_c_fn(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        s2p.clone(),
                        CanonicalTerm::imp(
                            fin_c(CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let good_empty = good_c(empty_c);
        let good_step = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(
                    good_c(CanonicalTerm::Bound(1)),
                    good_c(ins_c_fn(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                ),
            ),
        );
        let fc0 = felix_core::check_canonical_core(ctx.global_typing(), &class_ind).unwrap();
        let fc1 = felix_core::check_canonical_core(ctx.global_typing(), &good_empty).unwrap();
        let fc2 = felix_core::check_canonical_core(ctx.global_typing(), &good_step).unwrap();
        let prems_b = [
            SolverPremise { name: "class_ind", fact: &fc0, source: PremiseSource::Imported },
            SolverPremise { name: "good_empty", fact: &fc1, source: PremiseSource::Imported },
            SolverPremise { name: "good_step", fact: &fc2, source: PremiseSource::Imported },
        ];
        // Goal: `∀C:Set→Prop. fin_c C ⇒ good_c C`
        let goal_b_term = CanonicalTerm::forall(
            s2p,
            CanonicalTerm::imp(
                fin_c(CanonicalTerm::Bound(0)),
                good_c(CanonicalTerm::Bound(0)),
            ),
        );
        let goal_b = ctx.scoped_term(&goal_b_term).unwrap();
        let (ref_b, _) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut bp2 = BudgetTracker::new_tier3(SolverBudget::default());
        let mut pr2 = Progress::new();
        assert!(
            has_induction_schema(&ref_b, &prems_b, &mut bp2, &mut pr2),
            "has_induction_schema must recognize (Set→Prop)→Prop class induction schema"
        );
        let prob_b = SolverProblem {
            ctx: &ctx,
            goal: &goal_b,
            premises: &prems_b,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut bb = BudgetTracker::new_tier3(SolverBudget {
            max_work: 65_536,
            max_clauses: 4_096,
            max_proof_nodes: 32_768,
        });
        let mut rec_b = ProofReconstructor::new(&ctx, &prems_b, 0, 32_768);
        let EngineResult::Proved { proof: pf_b, .. } =
            super::super::run(&prob_b, &mut bb, &mut rec_b)
        else {
            panic!("class-typed (Set→Prop)→Prop induction must prove");
        };
        let imp_b: Vec<_> = rec_b
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_b[ix].fact.clone())
            .collect();
        let stmt_b = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_b,
            ctx.types(),
            ctx.hypotheses(),
            pf_b.derivation(),
        )
        .unwrap();
        assert_eq!(stmt_b.term(), &goal_b_term);
    }

    #[test]
    fn r42b_derived_ground_neg_unit_skolem_abstracted_induction_solves_and_replays() {
        // Mini `hol4_th0__005306` (`SUBSEQ_SUC`): top-level negated goal has ZERO free `Set`
        // targets (`∀f. (∀m n. lt(m, n) ⇒ lt(f(m), f(n))) ⇔ (∀n. lt(f(n), f(suc(n))))`),
        // so induction MUST harvest derived ground negative unit `¬lt(f(sk_m), f(add(sk_m, suc(sk_p))))`
        // and abstract Skolems into `λx. ∀m. lt(f(m), f(add(m, suc(x))))` (0-TCB kernel-replayed!).
        use super::super::cnf::enter_refutation_context;
        use crate::engines::EngineResult;
        use crate::{PremiseSource, SolverBudget, SolverProblem, SolverTaskMode};
        use felix_core::{checked_foundation, CoreType, GlobalTyping};

        let set = CoreType::Set;
        let s2s = CoreType::arrow(set.clone(), set.clone());
        let s2s2s = CoreType::arrow(set.clone(), s2s.clone());
        let s2p = CoreType::arrow(set.clone(), CoreType::Prop);
        let s2s2p = CoreType::arrow(set.clone(), s2p.clone());

        let gt = GlobalTyping::from_lookup({
            let (s2s, s2s2s, s2s2p) = (s2s.clone(), s2s2s.clone(), s2s2p.clone());
            move |id: &u32| match *id {
                1 => Some(CoreType::Set),   // zero
                2 => Some(s2s.clone()),     // suc
                3 => Some(s2s2s.clone()),   // add
                4 => Some(s2s2p.clone()),   // lt
                _ => None,
            }
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);

        let zero = CanonicalTerm::Global(1u32);
        let suc = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(3), x), y)
        };
        let lt = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(4), x), y)
        };
        let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
        };

        // num_ind: ∀P:(Set→Prop). P(0) ⇒ (∀n. P(n) ⇒ P(suc(n))) ⇒ ∀n. P(n)
        let num_ind = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        set.clone(),
                        CanonicalTerm::imp(
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(
                                CanonicalTerm::Bound(1),
                                suc(CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        set.clone(),
                        CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        );
        // add_zero: ∀m. add(m, 0) = m
        let add_zero = CanonicalTerm::forall(
            set.clone(),
            eq_s(add(CanonicalTerm::Bound(0), zero.clone()), CanonicalTerm::Bound(0)),
        );
        // add_suc: ∀m n. add(m, suc(n)) = suc(add(m, n))
        let add_suc = CanonicalTerm::forall(
            set.clone(),
            CanonicalTerm::forall(
                set.clone(),
                eq_s(
                    add(CanonicalTerm::Bound(1), suc(CanonicalTerm::Bound(0))),
                    suc(add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        );
        // lt_suc: ∀n. lt(n, suc(n))
        let lt_suc = CanonicalTerm::forall(
            set.clone(),
            lt(CanonicalTerm::Bound(0), suc(CanonicalTerm::Bound(0))),
        );
        // lt_trans: ∀x y z. lt(x, y) ⇒ lt(y, z) ⇒ lt(x, z)
        let lt_trans = CanonicalTerm::forall(
            set.clone(),
            CanonicalTerm::forall(
                set.clone(),
                CanonicalTerm::forall(
                    set.clone(),
                    CanonicalTerm::imp(
                        lt(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::imp(
                            lt(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            lt(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        // lt_exists_add: ∀m n. lt(m, n) ⇒ ∃p. n = add(m, suc(p))
        let lt_exists_add = CanonicalTerm::forall(
            set.clone(),
            CanonicalTerm::forall(
                set.clone(),
                CanonicalTerm::imp(
                    lt(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    CanonicalTerm::Exists(
                        set.clone(),
                        Arc::new(eq_s(
                            CanonicalTerm::Bound(1),
                            add(CanonicalTerm::Bound(2), suc(CanonicalTerm::Bound(0))),
                        )),
                    ),
                ),
            ),
        );

        let f0 = felix_core::check_canonical_core(ctx.global_typing(), &num_ind).unwrap();
        let f1 = felix_core::check_canonical_core(ctx.global_typing(), &add_zero).unwrap();
        let f2 = felix_core::check_canonical_core(ctx.global_typing(), &add_suc).unwrap();
        let f3 = felix_core::check_canonical_core(ctx.global_typing(), &lt_suc).unwrap();
        let f4 = felix_core::check_canonical_core(ctx.global_typing(), &lt_trans).unwrap();
        let f5 = felix_core::check_canonical_core(ctx.global_typing(), &lt_exists_add).unwrap();
        let prems = [
            SolverPremise { name: "num_ind", fact: &f0, source: PremiseSource::Imported },
            SolverPremise { name: "add_zero", fact: &f1, source: PremiseSource::Imported },
            SolverPremise { name: "add_suc", fact: &f2, source: PremiseSource::Imported },
            SolverPremise { name: "lt_suc", fact: &f3, source: PremiseSource::Imported },
            SolverPremise { name: "lt_trans", fact: &f4, source: PremiseSource::Imported },
            SolverPremise { name: "lt_exists_add", fact: &f5, source: PremiseSource::Imported },
        ];

        // Goal: ∀f:(Set→Set). (∀m n. lt(m, n) ⇒ lt(f(m), f(n))) ⇔ (∀n. lt(f(n), f(suc(n))))
        let lhs_prop = CanonicalTerm::forall(
            set.clone(),
            CanonicalTerm::forall(
                set.clone(),
                CanonicalTerm::imp(
                    lt(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    lt(
                        CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        );
        let rhs_prop = CanonicalTerm::forall(
            set.clone(),
            lt(
                CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Bound(1), suc(CanonicalTerm::Bound(0))),
            ),
        );
        let goal_term = CanonicalTerm::forall(
            s2s,
            CanonicalTerm::Eq(CoreType::Prop, Arc::new(lhs_prop), Arc::new(rhs_prop)),
        );
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut bp = BudgetTracker::new_tier3(SolverBudget::default());
        let mut pr = Progress::new();
        assert!(
            has_induction_schema(&ref_ctx, &prems, &mut bp, &mut pr),
            "has_induction_schema must recognize ForallP-only num_ind even with zero free Set targets"
        );

        let prob = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut budget = BudgetTracker::new_tier3(SolverBudget {
            max_work: 131_072,
            max_clauses: 8_192,
            max_proof_nodes: 32_768,
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
        let EngineResult::Proved { proof, .. } =
            super::super::run(&prob, &mut budget, &mut rec)
        else {
            panic!("Skolem-abstracted derived ground negative unit induction must prove mini SUBSEQ_SUC");
        };
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must accept Skolem-abstracted induction proof");
        assert_eq!(stmt.term(), &goal_term);
    }

    #[test]
    fn collect_rec_positions_flat_and_extracts_conjunction_packed_add_equations() {
        let foundation = checked_foundation().expect("foundation");
        let set = CoreType::Set;
        let s2s = CoreType::arrow(set.clone(), set.clone());
        let s2s2s = CoreType::arrow(set.clone(), s2s.clone());
        let s2p = CoreType::arrow(set.clone(), CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |g| match g {
            1 => Some(set.clone()),   // zero
            2 => Some(s2s.clone()),   // suc
            3 => Some(s2s2s.clone()), // add
            _ => None,
        });
        let ctx = ProofContext::root(foundation, gt);
        let zero = CanonicalTerm::Global(1u32);
        let suc = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2u32), x);
        let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(3u32), x), y)
        };
        let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
        };
        let num_ind = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::and(
                    CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::imp(
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(
                                CanonicalTerm::Bound(1),
                                suc(CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        // HOL4-style conjunction-packed addition axiom:
        // `∀n m. (0+m=m) & ((m+0=m) & ((SUC(m)+n=SUC(m+n)) & (m+SUC(n)=SUC(m+n))))`
        let add_packed = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::and(
                    eq_s(add(zero.clone(), CanonicalTerm::Bound(0)), CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(
                        eq_s(add(CanonicalTerm::Bound(0), zero), CanonicalTerm::Bound(0)),
                        CanonicalTerm::and(
                            eq_s(
                                add(suc(CanonicalTerm::Bound(0)), CanonicalTerm::Bound(1)),
                                suc(add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                            ),
                            eq_s(
                                add(CanonicalTerm::Bound(0), suc(CanonicalTerm::Bound(1))),
                                suc(add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let f0 = felix_core::check_canonical_core(ctx.global_typing(), &num_ind).unwrap();
        let f1 = felix_core::check_canonical_core(ctx.global_typing(), &add_packed).unwrap();
        let prems = [
            SolverPremise {
                name: "num_ind",
                fact: &f0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "add_packed",
                fact: &f1,
                source: PremiseSource::Imported,
            },
        ];
        let schema = parse_induction_schema(
            crate::engines::ho_reduce::FactRef::Premise(0),
            &num_ind,
            &s2p,
        )
        .expect("num_ind parses");
        let mut budget = BudgetTracker::new_tier3(SolverBudget::default());
        let pos = collect_rec_positions_flat_and(&ctx, &prems, &schema, &mut budget);
        assert!(pos.contains(&(3u32, 0)), "must find (add, 0) inside packed And axiom");
        assert!(pos.contains(&(3u32, 1)), "must find (add, 1) inside packed And axiom");
    }

    #[test]
    fn indgen_active_passive_and_nested_induction_replay_cleanly() {
        use CoreType::{Prop, Set};
        let foundation = checked_foundation().expect("foundation");
        let s2s = CoreType::arrow(Set, Set);
        let s2p = CoreType::arrow(Set, Prop);
        let s2s2s = CoreType::arrow(Set, s2s.clone());
        let s2s2p = CoreType::arrow(Set, s2p.clone());
        let (s2s_c, s2p_c, s2s2s_c, s2s2p_c) =
            (s2s.clone(), s2p.clone(), s2s2s.clone(), s2s2p.clone());
        let gt = GlobalTyping::from_lookup(move |id: &u32| match id {
            0 => Some(Set),               // O
            1 => Some(s2s_c.clone()),     // S
            2 => Some(s2p_c.clone()),     // nat
            3 => Some(s2s2s_c.clone()),   // add
            4 => Some(s2s2s_c.clone()),   // add_acc (tail-recursive)
            5 => Some(s2s2p_c.clone()),   // R (step relation)
            6 => Some(s2s2p_c.clone()),   // TC (transitive closure)
            7 => Some(s2s2p_c.clone()),   // Q (target binary relation)
            _ => None,
        });
        let ctx = ProofContext::root(foundation, gt);
        let zero = CanonicalTerm::Global(0u32);
        let succ = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(1), x);
        let nat = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(3), x), y)
        };
        let add_acc = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(4), x), y)
        };
        let rel_r = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(5), x), y)
        };
        let rel_tc = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(6), x), y)
        };
        let rel_q = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(7), x), y)
        };
        let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::eq_term(Set, a, b)
        };

        let nat_ind = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::imp(
                                CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                CanonicalTerm::app(
                                    CanonicalTerm::Bound(1),
                                    succ(CanonicalTerm::Bound(0)),
                                ),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            nat(CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        // Proper-guarded induction schema (`has_pred_guard == true`).
        let proper_guard = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(
                    eq_s(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    CanonicalTerm::imp(
                        CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        );
        let nat_ind_proper = CanonicalTerm::forall(
            s2p.clone(),
            CanonicalTerm::imp(
                proper_guard,
                CanonicalTerm::imp(
                    CanonicalTerm::app(CanonicalTerm::Bound(0), zero.clone()),
                    CanonicalTerm::imp(
                        CanonicalTerm::forall(
                            Set,
                            CanonicalTerm::imp(
                                nat(CanonicalTerm::Bound(0)),
                                CanonicalTerm::imp(
                                    CanonicalTerm::app(
                                        CanonicalTerm::Bound(1),
                                        CanonicalTerm::Bound(0),
                                    ),
                                    CanonicalTerm::app(
                                        CanonicalTerm::Bound(1),
                                        succ(CanonicalTerm::Bound(0)),
                                    ),
                                ),
                            ),
                        ),
                        CanonicalTerm::forall(
                            Set,
                            CanonicalTerm::imp(
                                nat(CanonicalTerm::Bound(0)),
                                CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let nat_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::imp(
                nat(CanonicalTerm::Bound(0)),
                nat(succ(CanonicalTerm::Bound(0))),
            ),
        );
        let add_zero = CanonicalTerm::forall(
            Set,
            eq_s(add(zero.clone(), CanonicalTerm::Bound(0)), CanonicalTerm::Bound(0)),
        );
        let add_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                eq_s(
                    add(succ(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                    succ(add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        );
        let add_r_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                eq_s(
                    add(CanonicalTerm::Bound(1), succ(CanonicalTerm::Bound(0))),
                    succ(add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        );
        let acc_zero = CanonicalTerm::forall(
            Set,
            eq_s(
                add_acc(zero.clone(), CanonicalTerm::Bound(0)),
                CanonicalTerm::Bound(0),
            ),
        );
        let acc_succ = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                eq_s(
                    add_acc(succ(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                    add_acc(CanonicalTerm::Bound(1), succ(CanonicalTerm::Bound(0))),
                ),
            ),
        );
        let tc_ind = CanonicalTerm::forall(
            s2s2p.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::forall(
                    Set,
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::imp(
                            rel_r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(
                                CanonicalTerm::app(
                                    CanonicalTerm::Bound(2),
                                    CanonicalTerm::Bound(1),
                                ),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                    ),
                ),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::forall(
                            Set,
                            CanonicalTerm::forall(
                                Set,
                                CanonicalTerm::imp(
                                    rel_tc(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                                    CanonicalTerm::imp(
                                        CanonicalTerm::app(
                                            CanonicalTerm::app(
                                                CanonicalTerm::Bound(3),
                                                CanonicalTerm::Bound(2),
                                            ),
                                            CanonicalTerm::Bound(1),
                                        ),
                                        CanonicalTerm::imp(
                                            rel_r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                            CanonicalTerm::app(
                                                CanonicalTerm::app(
                                                    CanonicalTerm::Bound(3),
                                                    CanonicalTerm::Bound(2),
                                                ),
                                                CanonicalTerm::Bound(0),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    CanonicalTerm::forall(
                        Set,
                        CanonicalTerm::forall(
                            Set,
                            CanonicalTerm::imp(
                                rel_tc(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                CanonicalTerm::app(
                                    CanonicalTerm::app(
                                        CanonicalTerm::Bound(2),
                                        CanonicalTerm::Bound(1),
                                    ),
                                    CanonicalTerm::Bound(0),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let r_imp_q = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(
                    rel_r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    rel_q(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        let q_step = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::forall(
                    Set,
                    CanonicalTerm::imp(
                        rel_q(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::imp(
                            rel_r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            rel_q(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );

        let chk = |t: &CanonicalTerm<u32>| {
            felix_core::check_canonical_core(ctx.global_typing(), t).unwrap()
        };
        let f_ind = chk(&nat_ind);
        let f_ind_proper = chk(&nat_ind_proper);
        let f_nat_s = chk(&nat_succ);
        let f_add_z = chk(&add_zero);
        let f_add_s = chk(&add_succ);
        let f_add_rs = chk(&add_r_succ);
        let f_acc_z = chk(&acc_zero);
        let f_acc_s = chk(&acc_succ);
        let f_tc_ind = chk(&tc_ind);
        let f_r_q = chk(&r_imp_q);
        let f_q_step = chk(&q_step);

        let solve_and_replay = |prems: &[SolverPremise<'_, u32>], goal_t: &CanonicalTerm<u32>, label: &str| {
            let goal_sc = ctx.scoped_term(goal_t).unwrap();
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal_sc,
                premises: prems,
                import_base: 0,
                task_mode: SolverTaskMode::Theorem,
            };
            let mut bud = BudgetTracker::new_tier3(SolverBudget {
                max_work: 131_072,
                ..Default::default()
            });
            let mut rec = ProofReconstructor::new(&ctx, prems, 0, 32_768);
            let res = crate::engines::superposition::run(&problem, &mut bud, &mut rec);
            let proof = match res {
                EngineResult::Proved { proof, .. } => proof,
                other => panic!("{label}: expected Proved, got {other:?}"),
            };
            let prem_facts: Vec<_> = rec
                .used_premises_slice()
                .iter()
                .map(|&ix| prems[ix].fact.clone())
                .collect();
            let stmt = felix_kernel::replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &prem_facts,
                ctx.types(),
                ctx.hypotheses(),
                proof.derivation(),
            )
            .unwrap_or_else(|e| panic!("{label}: kernel replay failed: {e:?}"));
            assert_eq!(stmt.term(), goal_t, "{label}: replayed goal mismatch");
        };

        // 1. Pillar D1 (`indgen` active/passive subterm generalization):
        //    `∀n. nat n ⇒ add_acc n n = add n n` (single variable `n` in BOTH active & passive
        //    slots; requires generalizing active `n` -> `z` and passive `n` -> `∀y. nat y ⇒`).
        let goal_indgen = CanonicalTerm::forall(
            Set,
            CanonicalTerm::imp(
                nat(CanonicalTerm::Bound(0)),
                eq_s(
                    add_acc(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                    add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        solve_and_replay(
            &[
                SolverPremise { name: "nat_ind", fact: &f_ind, source: PremiseSource::Imported },
                SolverPremise { name: "nat_s", fact: &f_nat_s, source: PremiseSource::Imported },
                SolverPremise { name: "add_z", fact: &f_add_z, source: PremiseSource::Imported },
                SolverPremise { name: "add_s", fact: &f_add_s, source: PremiseSource::Imported },
                SolverPremise { name: "add_rs", fact: &f_add_rs, source: PremiseSource::Imported },
                SolverPremise { name: "acc_z", fact: &f_acc_z, source: PremiseSource::Imported },
                SolverPremise { name: "acc_s", fact: &f_acc_s, source: PremiseSource::Imported },
            ],
            &goal_indgen,
            "D1 indgen active/passive",
        );

        // 2. Pillar D3a (`Proper`-guarded induction schema):
        //    `∀n. nat n ⇒ add n O = n` using ONLY `nat_ind_proper` (`has_pred_guard == true`).
        let goal_proper = CanonicalTerm::forall(
            Set,
            CanonicalTerm::imp(
                nat(CanonicalTerm::Bound(0)),
                eq_s(add(CanonicalTerm::Bound(0), zero.clone()), CanonicalTerm::Bound(0)),
            ),
        );
        solve_and_replay(
            &[
                SolverPremise { name: "nat_ind_proper", fact: &f_ind_proper, source: PremiseSource::Imported },
                SolverPremise { name: "add_z", fact: &f_add_z, source: PremiseSource::Imported },
                SolverPremise { name: "add_s", fact: &f_add_s, source: PremiseSource::Imported },
            ],
            &goal_proper,
            "D3a Proper-guarded induction",
        );

        // 3. Pillar D3b (Local `BinaryRelIndSchema`):
        //    `∀a b. TC a b ⇒ Q a b` using `tc_ind` (`P : Set → Set → Prop`).
        let goal_bin = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(
                    rel_tc(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    rel_q(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        solve_and_replay(
            &[
                SolverPremise { name: "tc_ind", fact: &f_tc_ind, source: PremiseSource::Imported },
                SolverPremise { name: "r_q", fact: &f_r_q, source: PremiseSource::Imported },
                SolverPremise { name: "q_step", fact: &f_q_step, source: PremiseSource::Imported },
            ],
            &goal_bin,
            "D3b BinaryRelIndSchema",
        );

        // 4. Pillar D4 (Depth-2 Nested Induction):
        //    `∀x y. nat x ⇒ nat y ⇒ add x y = add y x` with ONLY `add_r_succ` (NO `add_r_zero`!).
        //    Outer induction on `x` closes the step case and leaves base obligation `y = add y O`,
        //    harvested as `inner_demod_goals` and solved by depth-2 inner induction on `y`.
        let goal_nested = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(
                    nat(CanonicalTerm::Bound(1)),
                    CanonicalTerm::imp(
                        nat(CanonicalTerm::Bound(0)),
                        eq_s(
                            add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                        ),
                    ),
                ),
            ),
        );
        solve_and_replay(
            &[
                SolverPremise { name: "nat_ind", fact: &f_ind, source: PremiseSource::Imported },
                SolverPremise { name: "nat_s", fact: &f_nat_s, source: PremiseSource::Imported },
                SolverPremise { name: "add_z", fact: &f_add_z, source: PremiseSource::Imported },
                SolverPremise { name: "add_s", fact: &f_add_s, source: PremiseSource::Imported },
                SolverPremise { name: "add_rs", fact: &f_add_rs, source: PremiseSource::Imported },
            ],
            &goal_nested,
            "D4 depth-2 nested induction",
        );
    }
}
