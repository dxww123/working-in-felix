//! Zero-TCB kernel proof reconstruction for native in-loop higher-order & Boolean
//! superposition steps (`BoolEqSimp`, `BoolEqExpand`, `HoBetaSubst`, `LeibnizElim`,
//! `PosExt`, `PosPredExt`, `NegExt`).

use std::collections::BTreeMap;
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::{BuiltProof, ProofContext};

use super::super::dag::lookup_lemma_pf;
use super::super::ground::{atom_arg, ground_lit, ground_term, lift_ground_subst};
use super::super::rewrite::prove_bar_from_rewritten;
use super::super::sequent::{apply_clause_to_falsum, prove_clause_curried};
use super::super::skolem::SkolemState;
use super::{Step, StepProof};
use crate::engines::superposition::calculus::{
    BoolHoistKind, HoLitAction, LeibnizKind, StepOrigin,
};
use crate::engines::superposition::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};

/// Prove `g_f =_{arrow_ty} g_g` in `ext_e` where hypothesis `0` in `ext_e` is
/// `(g_f @ d =_{cod_ty} g_g @ d)` and `drinker_lvl` holds the Drinker implication
/// `(g_f @ d =_{cod_ty} g_g @ d) → (∀x:dom_ty. g_f @ x =_{cod_ty} g_g @ x)` at
/// extra-hypothesis depth `sh_in_ext_e`.
#[allow(clippy::too_many_arguments)]
fn prove_fun_eq_from_diff_hyp<G: Clone + Ord>(
    ext_e: &ProofContext<G>,
    state: &SkolemState<G>,
    drinker_lvl: usize,
    sh_in_ext_e: usize,
    arrow_ty: &CoreType,
    g_f_can: &CanonicalTerm<G>,
    g_g_can: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let CoreType::Arrow(dom_ty, _) = arrow_ty else {
        return Err(ReconstructError::CoreCheck);
    };
    let ext_b = ext_e.extend_binder(dom_ty.as_ref().clone());
    let h_drinker_b =
        rec.use_hypothesis_in(&ext_b, state.hyp_ix_from_level(drinker_lvl, sh_in_ext_e))?;
    let h_eq_d_b = rec.use_hypothesis_in(&ext_b, 0)?;
    let pw_all_b = rec.prove_imp_elim(h_drinker_b, h_eq_d_b)?;
    let x_sc = ext_b
        .scoped_term(&CanonicalTerm::Bound(0))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let pw_x = rec.prove_forall_elim(pw_all_b, x_sc)?;
    rec.prove_fun_ext_in(
        ext_e,
        dom_ty.as_ref().clone(),
        arrow_ty.clone(),
        g_f_can,
        g_g_can,
        pw_x,
    )
}

/// Extract subterm at `path` inside `term`.
fn subterm_at_path<'a>(mut term: &'a FoTerm, path: &[usize]) -> Option<&'a FoTerm> {
    for &idx in path {
        match term {
            FoTerm::App(_, args) => term = args.get(idx)?,
            FoTerm::Var(_) => return None,
        }
    }
    Some(term)
}

/// Prove `before_c =_{Prop} after_c` in `ext` for every Boolean narrowing rule emitted by
/// `bool_narrow_simplify` and `nested_eq_rw_inferences` (0-TCB via `prove_prop_eq_from_iff_in`).
fn prove_bool_narrow_eq_in<G: Clone + Ord>(
    ext: &ProofContext<G>,
    before_c: &CanonicalTerm<G>,
    after_c: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let before_sc = ext
        .scoped_term(before_c)
        .map_err(|_| ReconstructError::CoreCheck)?;
    if before_c == after_c {
        return rec.prove_refl(&before_sc);
    }
    let after_sc = ext
        .scoped_term(after_c)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ext_b = ext.extend_hypothesis(before_sc.clone());
    let ext_a = ext.extend_hypothesis(after_sc.clone());
    let h_b = rec.use_hypothesis_in(&ext_b, 0)?;
    let h_a = rec.use_hypothesis_in(&ext_a, 0)?;

    let (fwd_body, bwd_body): (BuiltProof<G>, BuiltProof<G>) = match (before_c, after_c) {
        // `Not(⊤) = ⊥`
        (CanonicalTerm::Not(inner), CanonicalTerm::Falsum)
            if matches!(inner.as_ref(), CanonicalTerm::Truth) =>
        {
            let top = rec.prove_truth_in(&ext_b)?;
            let fwd = rec.prove_not_elim_in(&ext_b, top, h_b)?;
            let bwd = rec.prove_ex_falso(h_a, &before_sc)?;
            (fwd, bwd)
        }
        // `Not(⊥) = ⊤`
        (CanonicalTerm::Not(inner), CanonicalTerm::Truth)
            if matches!(inner.as_ref(), CanonicalTerm::Falsum) =>
        {
            let fwd = rec.prove_truth_in(&ext_b)?;
            let fal_sc = ext_a
                .scoped_term(&CanonicalTerm::Falsum)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_af = ext_a.extend_hypothesis(fal_sc.clone());
            let h_f = rec.use_hypothesis_in(&ext_af, 0)?;
            let bwd = rec.prove_not_intro_in(&ext_a, fal_sc, h_f)?;
            (fwd, bwd)
        }
        // `Not(Not(x)) = x`
        (CanonicalTerm::Not(inner), x)
            if matches!(inner.as_ref(), CanonicalTerm::Not(x2) if x2.as_ref() == x) =>
        {
            let x_sc_b = ext_b
                .scoped_term(x)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let fwd = rec.prove_dne_in(&ext_b, x_sc_b, h_b)?;
            let not_x_sc = ext_a
                .scoped_term(&CanonicalTerm::Not(Arc::new(x.clone())))
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_anx = ext_a.extend_hypothesis(not_x_sc.clone());
            let h_nx = rec.use_hypothesis_in(&ext_anx, 0)?;
            let fal = rec.prove_not_elim_in(&ext_anx, h_a.weaken_hypotheses(1), h_nx)?;
            let bwd = rec.prove_not_intro_in(&ext_a, not_x_sc, fal)?;
            (fwd, bwd)
        }
        // `And(⊥, _) = ⊥` or `And(_, ⊥) = ⊥`
        (CanonicalTerm::And(l, r), CanonicalTerm::Falsum)
            if matches!(l.as_ref(), CanonicalTerm::Falsum)
                || matches!(r.as_ref(), CanonicalTerm::Falsum) =>
        {
            let fwd = if matches!(l.as_ref(), CanonicalTerm::Falsum) {
                rec.prove_and_left(h_b)?
            } else {
                rec.prove_and_right(h_b)?
            };
            let bwd = rec.prove_ex_falso(h_a, &before_sc)?;
            (fwd, bwd)
        }
        // `And(x, ¬x) = ⊥` or `And(¬x, x) = ⊥`
        (CanonicalTerm::And(l, r), CanonicalTerm::Falsum)
            if matches!(r.as_ref(), CanonicalTerm::Not(x) if x == l)
                || matches!(l.as_ref(), CanonicalTerm::Not(x) if x == r) =>
        {
            let pl = rec.prove_and_left(h_b.clone())?;
            let pr = rec.prove_and_right(h_b)?;
            let fwd = if matches!(r.as_ref(), CanonicalTerm::Not(x) if x == l) {
                rec.prove_not_elim_in(&ext_b, pl, pr)?
            } else {
                rec.prove_not_elim_in(&ext_b, pr, pl)?
            };
            let bwd = rec.prove_ex_falso(h_a, &before_sc)?;
            (fwd, bwd)
        }
        // `And(⊤, x) = x`, `And(x, ⊤) = x`, `And(x, x) = x`
        (CanonicalTerm::And(l, r), x) => {
            if l.as_ref() == x && r.as_ref() == x {
                let fwd = rec.prove_and_left(h_b)?;
                let bwd = rec.prove_and_intro(h_a.clone(), h_a)?;
                (fwd, bwd)
            } else if matches!(l.as_ref(), CanonicalTerm::Truth) && r.as_ref() == x {
                let fwd = rec.prove_and_right(h_b)?;
                let top = rec.prove_truth_in(&ext_a)?;
                let bwd = rec.prove_and_intro(top, h_a)?;
                (fwd, bwd)
            } else if matches!(r.as_ref(), CanonicalTerm::Truth) && l.as_ref() == x {
                let fwd = rec.prove_and_left(h_b)?;
                let top = rec.prove_truth_in(&ext_a)?;
                let bwd = rec.prove_and_intro(h_a, top)?;
                (fwd, bwd)
            } else {
                return Err(ReconstructError::CoreCheck);
            }
        }
        // `Or(⊤, _) = ⊤` or `Or(_, ⊤) = ⊤`
        (CanonicalTerm::Or(l, r), CanonicalTerm::Truth)
            if matches!(l.as_ref(), CanonicalTerm::Truth)
                || matches!(r.as_ref(), CanonicalTerm::Truth) =>
        {
            let fwd = rec.prove_truth_in(&ext_b)?;
            let bwd = if matches!(l.as_ref(), CanonicalTerm::Truth) {
                let r_sc = ext_a
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_left_in(&ext_a, h_a, r_sc)?
            } else {
                let l_sc = ext_a
                    .scoped_term(l)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_right_in(&ext_a, l_sc, h_a)?
            };
            (fwd, bwd)
        }
        // `Or(x, ¬x) = ⊤` or `Or(¬x, x) = ⊤`
        (CanonicalTerm::Or(l, r), CanonicalTerm::Truth)
            if matches!(r.as_ref(), CanonicalTerm::Not(x) if x == l)
                || matches!(l.as_ref(), CanonicalTerm::Not(x) if x == r) =>
        {
            let fwd = rec.prove_truth_in(&ext_b)?;
            let not_or_sc = ext_a
                .scoped_term(&CanonicalTerm::Not(Arc::new(before_c.clone())))
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_c = ext_a.extend_hypothesis(not_or_sc);
            let h_no = rec.use_hypothesis_in(&ext_c, 0)?;
            let (x_term, x_on_left) = if matches!(r.as_ref(), CanonicalTerm::Not(x) if x == l) {
                (l.as_ref(), true)
            } else {
                (r.as_ref(), false)
            };
            let x_sc = ext_c
                .scoped_term(x_term)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_cx = ext_c.extend_hypothesis(x_sc.clone());
            let h_x = rec.use_hypothesis_in(&ext_cx, 0)?;
            let or_from_x = if x_on_left {
                let r_sc = ext_cx
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_left_in(&ext_cx, h_x, r_sc)?
            } else {
                let l_sc = ext_cx
                    .scoped_term(l)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_right_in(&ext_cx, l_sc, h_x)?
            };
            let fal_x = rec.prove_not_elim_in(&ext_cx, or_from_x, h_no.weaken_hypotheses(1))?;
            let not_x_pf = rec.prove_not_intro_in(&ext_c, x_sc, fal_x)?;
            let or_from_nx = if x_on_left {
                let l_sc = ext_c
                    .scoped_term(l)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_right_in(&ext_c, l_sc, not_x_pf)?
            } else {
                let r_sc = ext_c
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_left_in(&ext_c, not_x_pf, r_sc)?
            };
            let fal_c = rec.prove_not_elim_in(&ext_c, or_from_nx, h_no)?;
            let bef_a = ext_a
                .scoped_term(before_c)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let bwd = rec.prove_by_contradiction_in(&ext_a, &bef_a, fal_c)?;
            (fwd, bwd)
        }
        // `Or(⊥, x) = x`, `Or(x, ⊥) = x`, `Or(x, x) = x`
        (CanonicalTerm::Or(l, r), x) => {
            let x_sc_b = ext_b
                .scoped_term(x)
                .map_err(|_| ReconstructError::CoreCheck)?;
            if l.as_ref() == x && r.as_ref() == x {
                let ext_bl = ext_b.extend_hypothesis(x_sc_b.clone());
                let hl = rec.use_hypothesis_in(&ext_bl, 0)?;
                let imp_id = rec.prove_imp_intro(x_sc_b, hl)?;
                let fwd = rec.prove_or_elim_in(&ext_b, h_b, imp_id.clone(), imp_id)?;
                let r_sc = ext_a
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let bwd = rec.prove_or_left_in(&ext_a, h_a, r_sc)?;
                (fwd, bwd)
            } else if matches!(l.as_ref(), CanonicalTerm::Falsum) && r.as_ref() == x {
                let fal_sc = ext_b
                    .scoped_term(&CanonicalTerm::Falsum)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_bf = ext_b.extend_hypothesis(fal_sc.clone());
                let hf = rec.use_hypothesis_in(&ext_bf, 0)?;
                let x_in_bf = ext_bf
                    .scoped_term(x)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let exf = rec.prove_ex_falso(hf, &x_in_bf)?;
                let left_br = rec.prove_imp_intro(fal_sc, exf)?;
                let ext_br = ext_b.extend_hypothesis(x_sc_b.clone());
                let hr = rec.use_hypothesis_in(&ext_br, 0)?;
                let right_br = rec.prove_imp_intro(x_sc_b, hr)?;
                let fwd = rec.prove_or_elim_in(&ext_b, h_b, left_br, right_br)?;
                let l_sc = ext_a
                    .scoped_term(l)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let bwd = rec.prove_or_right_in(&ext_a, l_sc, h_a)?;
                (fwd, bwd)
            } else if matches!(r.as_ref(), CanonicalTerm::Falsum) && l.as_ref() == x {
                let ext_bl = ext_b.extend_hypothesis(x_sc_b.clone());
                let hl = rec.use_hypothesis_in(&ext_bl, 0)?;
                let left_br = rec.prove_imp_intro(x_sc_b, hl)?;
                let fal_sc = ext_b
                    .scoped_term(&CanonicalTerm::Falsum)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_bf = ext_b.extend_hypothesis(fal_sc.clone());
                let hf = rec.use_hypothesis_in(&ext_bf, 0)?;
                let x_in_bf = ext_bf
                    .scoped_term(x)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let exf = rec.prove_ex_falso(hf, &x_in_bf)?;
                let right_br = rec.prove_imp_intro(fal_sc, exf)?;
                let fwd = rec.prove_or_elim_in(&ext_b, h_b, left_br, right_br)?;
                let r_sc = ext_a
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let bwd = rec.prove_or_left_in(&ext_a, h_a, r_sc)?;
                (fwd, bwd)
            } else {
                return Err(ReconstructError::CoreCheck);
            }
        }
        // `Imp(⊥, y) = ⊤`, `Imp(x, ⊤) = ⊤`, `Imp(x, x) = ⊤`
        (CanonicalTerm::Imp(l, r), CanonicalTerm::Truth)
            if matches!(l.as_ref(), CanonicalTerm::Falsum)
                || matches!(r.as_ref(), CanonicalTerm::Truth)
                || l == r =>
        {
            let fwd = rec.prove_truth_in(&ext_b)?;
            let l_sc = ext_a
                .scoped_term(l)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_al = ext_a.extend_hypothesis(l_sc.clone());
            let body_pf = if matches!(r.as_ref(), CanonicalTerm::Truth) {
                rec.prove_truth_in(&ext_al)?
            } else if l == r {
                rec.use_hypothesis_in(&ext_al, 0)?
            } else {
                let h_bot = rec.use_hypothesis_in(&ext_al, 0)?;
                let r_sc = ext_al
                    .scoped_term(r)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_ex_falso(h_bot, &r_sc)?
            };
            let bwd = rec.prove_imp_intro(l_sc, body_pf)?;
            (fwd, bwd)
        }
        // `Imp(⊤, x) = x`
        (CanonicalTerm::Imp(l, r), x)
            if matches!(l.as_ref(), CanonicalTerm::Truth) && r.as_ref() == x =>
        {
            let top = rec.prove_truth_in(&ext_b)?;
            let fwd = rec.prove_imp_elim(h_b, top)?;
            let l_sc = ext_a
                .scoped_term(l)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let bwd = rec.prove_imp_intro(l_sc, h_a.weaken_hypotheses(1))?;
            (fwd, bwd)
        }
        // `Eq(ty, x, x) = ⊤`
        (CanonicalTerm::Eq(_, l, r), CanonicalTerm::Truth) if l == r => {
            let fwd = rec.prove_truth_in(&ext_b)?;
            let l_sc = ext_a
                .scoped_term(l)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let bwd = rec.prove_refl(&l_sc)?;
            (fwd, bwd)
        }
        // `Not(Eq(ty, x, x)) = ⊥`
        (CanonicalTerm::Not(inner), CanonicalTerm::Falsum)
            if matches!(inner.as_ref(), CanonicalTerm::Eq(_, l, r) if l == r) =>
        {
            let CanonicalTerm::Eq(_, l, _) = inner.as_ref() else {
                unreachable!()
            };
            let l_sc = ext_b
                .scoped_term(l)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let refl = rec.prove_refl(&l_sc)?;
            let fwd = rec.prove_not_elim_in(&ext_b, refl, h_b)?;
            let bwd = rec.prove_ex_falso(h_a, &before_sc)?;
            (fwd, bwd)
        }
        // `Eq(Prop, ⊤, ⊥) = ⊥` or `Eq(Prop, ⊥, ⊤) = ⊥`
        (CanonicalTerm::Eq(CoreType::Prop, l, r), CanonicalTerm::Falsum)
            if (matches!(l.as_ref(), CanonicalTerm::Truth)
                && matches!(r.as_ref(), CanonicalTerm::Falsum))
                || (matches!(l.as_ref(), CanonicalTerm::Falsum)
                    && matches!(r.as_ref(), CanonicalTerm::Truth)) =>
        {
            let eq_tb = if matches!(l.as_ref(), CanonicalTerm::Falsum) {
                rec.prove_symm_in(&ext_b, h_b)?
            } else {
                h_b
            };
            let top = rec.prove_truth_in(&ext_b)?;
            let fwd = rec.prove_eq_mp(eq_tb, top)?;
            let bwd = rec.prove_ex_falso(h_a, &before_sc)?;
            (fwd, bwd)
        }
        // `Not(Eq(Prop, ⊤, ⊥)) = ⊤` or `Not(Eq(Prop, ⊥, ⊤)) = ⊤`
        (CanonicalTerm::Not(inner), CanonicalTerm::Truth)
            if matches!(
                inner.as_ref(),
                CanonicalTerm::Eq(CoreType::Prop, l, r)
                    if (matches!(l.as_ref(), CanonicalTerm::Truth)
                        && matches!(r.as_ref(), CanonicalTerm::Falsum))
                        || (matches!(l.as_ref(), CanonicalTerm::Falsum)
                            && matches!(r.as_ref(), CanonicalTerm::Truth))
            ) =>
        {
            let CanonicalTerm::Eq(_, l, _) = inner.as_ref() else {
                unreachable!()
            };
            let fwd = rec.prove_truth_in(&ext_b)?;
            let eq_sc = ext_a
                .scoped_term(inner)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_ae = ext_a.extend_hypothesis(eq_sc.clone());
            let mut h_e = rec.use_hypothesis_in(&ext_ae, 0)?;
            if matches!(l.as_ref(), CanonicalTerm::Falsum) {
                h_e = rec.prove_symm_in(&ext_ae, h_e)?;
            }
            let top = rec.prove_truth_in(&ext_ae)?;
            let fal = rec.prove_eq_mp(h_e, top)?;
            let bwd = rec.prove_not_intro_in(&ext_a, eq_sc, fal)?;
            (fwd, bwd)
        }
        // `Eq(Prop, ⊤, x) = x` or `Eq(Prop, x, ⊤) = x`
        (CanonicalTerm::Eq(CoreType::Prop, l, r), x)
            if (matches!(l.as_ref(), CanonicalTerm::Truth) && r.as_ref() == x)
                || (matches!(r.as_ref(), CanonicalTerm::Truth) && l.as_ref() == x) =>
        {
            let top_on_left = matches!(l.as_ref(), CanonicalTerm::Truth);
            let top_eq_x = if top_on_left {
                h_b
            } else {
                rec.prove_symm_in(&ext_b, h_b)?
            };
            let top = rec.prove_truth_in(&ext_b)?;
            let fwd = rec.prove_eq_mp(top_eq_x, top)?;
            let x_sc = ext_a
                .scoped_term(x)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let x_eq_top = rec.prove_eq_truth_from_pos_in(&ext_a, x_sc, h_a)?;
            let bwd = if top_on_left {
                rec.prove_symm_in(&ext_a, x_eq_top)?
            } else {
                x_eq_top
            };
            (fwd, bwd)
        }
        _ => return Err(ReconstructError::CoreCheck),
    };

    let fwd = rec.prove_imp_intro(before_sc.clone(), fwd_body)?;
    let bwd = rec.prove_imp_intro(after_sc.clone(), bwd_body)?;
    rec.prove_prop_eq_from_iff_in(ext, before_sc, after_sc, fwd, bwd)
}

/// Prove `lhs =_{ty} rhs` in `ext` by peeling `arity` arrow domains via `prove_fun_ext_in`
/// and closing the base pointwise equality by `prove_refl` + `prove_convert_in`.
fn prove_eta_eq_in<G: Clone + Ord>(
    ext: &ProofContext<G>,
    arity: usize,
    lhs: &CanonicalTerm<G>,
    rhs: &CanonicalTerm<G>,
    ty: &CoreType,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if arity == 0 {
        let rhs_sc = ext
            .scoped_term(rhs)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let refl = rec.prove_refl(&rhs_sc)?;
        let target_eq = CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(lhs.clone()),
            Arc::new(rhs.clone()),
        );
        let target_sc = ext
            .scoped_term(&target_eq)
            .map_err(|_| ReconstructError::CoreCheck)?;
        return rec.prove_convert_in(ext, refl, &target_sc);
    }
    let CoreType::Arrow(dom_ty, cod_ty) = ty else {
        return Err(ReconstructError::CoreCheck);
    };
    let ext_b = ext.extend_binder(dom_ty.as_ref().clone());
    let lhs_b = CanonicalTerm::App(
        Arc::new(felix_core::shift_canonical(1, 0, lhs)),
        Arc::new(CanonicalTerm::Bound(0)),
    );
    let rhs_b = CanonicalTerm::App(
        Arc::new(felix_core::shift_canonical(1, 0, rhs)),
        Arc::new(CanonicalTerm::Bound(0)),
    );
    let pw_eq = prove_eta_eq_in(&ext_b, arity - 1, &lhs_b, &rhs_b, cod_ty.as_ref(), rec)?;
    rec.prove_fun_ext_in(
        ext,
        dom_ty.as_ref().clone(),
        ty.clone(),
        lhs,
        rhs,
        pw_eq,
    )
}

/// Build a Leibniz context `C[Bound(depth)]` (shifting ambient indices `>= depth` by `+1`)
/// matching `before` at `from_k` and `after` at `to_k` by lockstep structural recursion.
fn canonical_diff_hole<G: Clone + Ord>(
    before: &CanonicalTerm<G>,
    after: &CanonicalTerm<G>,
    from_k: &CanonicalTerm<G>,
    to_k: &CanonicalTerm<G>,
    depth: usize,
) -> Option<CanonicalTerm<G>> {
    if before == after {
        return Some(felix_core::shift_canonical(1, depth, before));
    }
    let match_from = if depth == 0 {
        before == from_k && after == to_k
    } else {
        *before == felix_core::shift_canonical(depth, 0, from_k)
            && *after == felix_core::shift_canonical(depth, 0, to_k)
    };
    if match_from {
        return Some(CanonicalTerm::Bound(depth));
    }
    match (before, after) {
        (CanonicalTerm::App(f1, a1), CanonicalTerm::App(f2, a2)) => Some(CanonicalTerm::App(
            Arc::new(canonical_diff_hole(f1, f2, from_k, to_k, depth)?),
            Arc::new(canonical_diff_hole(a1, a2, from_k, to_k, depth)?),
        )),
        (CanonicalTerm::Not(a1), CanonicalTerm::Not(a2)) => Some(CanonicalTerm::Not(Arc::new(
            canonical_diff_hole(a1, a2, from_k, to_k, depth)?,
        ))),
        (CanonicalTerm::And(l1, r1), CanonicalTerm::And(l2, r2)) => Some(CanonicalTerm::And(
            Arc::new(canonical_diff_hole(l1, l2, from_k, to_k, depth)?),
            Arc::new(canonical_diff_hole(r1, r2, from_k, to_k, depth)?),
        )),
        (CanonicalTerm::Or(l1, r1), CanonicalTerm::Or(l2, r2)) => Some(CanonicalTerm::Or(
            Arc::new(canonical_diff_hole(l1, l2, from_k, to_k, depth)?),
            Arc::new(canonical_diff_hole(r1, r2, from_k, to_k, depth)?),
        )),
        (CanonicalTerm::Imp(l1, r1), CanonicalTerm::Imp(l2, r2)) => Some(CanonicalTerm::Imp(
            Arc::new(canonical_diff_hole(l1, l2, from_k, to_k, depth)?),
            Arc::new(canonical_diff_hole(r1, r2, from_k, to_k, depth)?),
        )),
        (CanonicalTerm::Eq(ty1, l1, r1), CanonicalTerm::Eq(ty2, l2, r2)) if ty1 == ty2 => {
            Some(CanonicalTerm::Eq(
                ty1.clone(),
                Arc::new(canonical_diff_hole(l1, l2, from_k, to_k, depth)?),
                Arc::new(canonical_diff_hole(r1, r2, from_k, to_k, depth)?),
            ))
        }
        (CanonicalTerm::Lam(ty1, b1), CanonicalTerm::Lam(ty2, b2)) if ty1 == ty2 => {
            Some(CanonicalTerm::Lam(
                ty1.clone(),
                Arc::new(canonical_diff_hole(b1, b2, from_k, to_k, depth + 1)?),
            ))
        }
        (CanonicalTerm::Forall(ty1, b1), CanonicalTerm::Forall(ty2, b2)) if ty1 == ty2 => {
            Some(CanonicalTerm::Forall(
                ty1.clone(),
                Arc::new(canonical_diff_hole(b1, b2, from_k, to_k, depth + 1)?),
            ))
        }
        (CanonicalTerm::Exists(ty1, b1), CanonicalTerm::Exists(ty2, b2)) if ty1 == ty2 => {
            Some(CanonicalTerm::Exists(
                ty1.clone(),
                Arc::new(canonical_diff_hole(b1, b2, from_k, to_k, depth + 1)?),
            ))
        }
        _ => None,
    }
}

impl<G: Clone + Ord> Step<'_, '_, G> {
    pub(super) fn eta_reduce(
        self,
        parent: &ClauseId,
        lit_idx: usize,
        arg_index: usize,
        path: &[usize],
        arity: usize,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if lit_idx >= p_lits.len() || g_lits.len() != p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let before_root =
            atom_arg(&p_lits[lit_idx].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let after_root =
            atom_arg(&g_lits[lit_idx].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let before_sub = subterm_at_path(before_root, path).ok_or(ReconstructError::CoreCheck)?;
        let after_sub = subterm_at_path(after_root, path).ok_or(ReconstructError::CoreCheck)?;
        let before_c = env.to_canonical_term(before_sub);
        let after_c = env.to_canonical_term(after_sub);
        let before_ty = env.term_core_type(before_sub);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let eq_pf = prove_eta_eq_in(ext, arity, &before_c, &after_c, &before_ty, rec)?;
            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == lit_idx {
                    p_args.push(prove_bar_from_rewritten(
                        ext,
                        &p_lits[lit_idx],
                        &g_lits[lit_idx],
                        bar_child[lit_idx].clone(),
                        eq_pf.clone(),
                        arg_index,
                        path,
                        &env,
                        state,
                        sh,
                        rec,
                    )?);
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((
            pf,
            d_p + 14 + 4 * arity + 6 * path.len() + p_lits.len() + g_lits.len(),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lambda_sup(
        self,
        eq_c: &ClauseId,
        lhs_to_rhs: bool,
        target_c: &ClauseId,
        target_lit: usize,
        arg_index: usize,
        path: &[usize],
        dom_arity: usize,
        matcher: &FoSubst,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_eq = arena.get(*eq_c);
        let cl_tgt = arena.get(*target_c);
        let s_eq = match &cl_eq.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let s_tgt = match &cl_tgt.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_tgt = lift_ground_subst(&cl_tgt.lits, s_tgt, 0, &FoSubst::new(), ground_subst, table);
        let g_eq = lift_ground_subst(&cl_eq.lits, s_eq, 0, matcher, &g_tgt, table);
        let eq_lits: Vec<FoLit> = cl_eq
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_eq, table))
            .collect();
        let tgt_lits: Vec<FoLit> = cl_tgt
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_tgt, table))
            .collect();
        if target_lit >= tgt_lits.len() || g_lits.len() != tgt_lits.len() || dom_arity == 0 {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_eq_raw, d_eq) =
            lookup_lemma_pf(*eq_c, &eq_lits, state, lemma_level, inlined, rec)?;
        let (pf_tgt, d_tgt) =
            lookup_lemma_pf(*target_c, &tgt_lits, state, lemma_level, inlined, rec)?;
        let oriented_eq = if lhs_to_rhs {
            pf_eq_raw
        } else {
            rec.prove_symm_in(sk_ctx, pf_eq_raw)?
        };
        let before_root =
            atom_arg(&tgt_lits[target_lit].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let after_root =
            atom_arg(&g_lits[target_lit].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let before_sub = subterm_at_path(before_root, path).ok_or(ReconstructError::CoreCheck)?;
        let after_sub = subterm_at_path(after_root, path).ok_or(ReconstructError::CoreCheck)?;
        let before_c = env.to_canonical_term(before_sub);
        let after_c = env.to_canonical_term(after_sub);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let eq_sh = oriented_eq.weaken_hypotheses(sh);
            let eq_sc = eq_sh.statement().clone();
            let ext_eq = ext.extend_hypothesis(eq_sc.clone());

            // Peel `dom_arity` lambda layers from `before_c` and `after_c`.
            let mut cur_ctx = ext_eq.clone();
            let mut cur_b = &before_c;
            let mut cur_a = &after_c;
            let mut dom_tys = Vec::with_capacity(dom_arity);
            for _ in 0..dom_arity {
                let (CanonicalTerm::Lam(ty_b, body_b), CanonicalTerm::Lam(ty_a, body_a)) =
                    (cur_b, cur_a)
                else {
                    return Err(ReconstructError::CoreCheck);
                };
                if ty_b != ty_a {
                    return Err(ReconstructError::CoreCheck);
                }
                dom_tys.push(ty_b.clone());
                cur_ctx = cur_ctx.extend_binder(ty_b.clone());
                cur_b = body_b.as_ref();
                cur_a = body_a.as_ref();
            }

            let body_eq = if cur_b == cur_a {
                let b_sc = cur_ctx
                    .scoped_term(cur_b)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_refl(&b_sc)?
            } else {
                let h_eq_k = rec.use_hypothesis_in(&cur_ctx, 0)?;
                let CanonicalTerm::Eq(_, from_k, to_k) = h_eq_k.statement().term() else {
                    return Err(ReconstructError::CoreCheck);
                };
                let from_k = from_k.as_ref().clone();
                let to_k = to_k.as_ref().clone();
                let body_hole = canonical_diff_hole(cur_b, cur_a, &from_k, &to_k, 0)
                    .ok_or(ReconstructError::CoreCheck)?;
                let b_sc = cur_ctx
                    .scoped_term(cur_b)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let cod_ty = b_sc.core_type().clone();
                let refl_b = rec.prove_refl(&b_sc)?;
                let shifted_b = felix_core::shift_canonical(1, 0, cur_b);
                let pred_eq = CanonicalTerm::Eq(
                    cod_ty.clone(),
                    Arc::new(shifted_b),
                    Arc::new(body_hole),
                );
                let target_eq = CanonicalTerm::Eq(
                    cod_ty,
                    Arc::new(cur_b.clone()),
                    Arc::new(cur_a.clone()),
                );
                rec.prove_subst_eq_in(&cur_ctx, refl_b, h_eq_k, &pred_eq, &target_eq)?
            };

            let mut lam_eq = body_eq;
            for dom_ty in dom_tys.into_iter().rev() {
                lam_eq = rec.prove_cong_lam(dom_ty, lam_eq)?;
            }

            let mut tgt_args = Vec::with_capacity(tgt_lits.len());
            for j in 0..tgt_lits.len() {
                if j == target_lit {
                    tgt_args.push(prove_bar_from_rewritten(
                        &ext_eq,
                        &tgt_lits[target_lit],
                        &g_lits[target_lit],
                        bar_child[target_lit].weaken_hypotheses(1),
                        lam_eq.clone(),
                        arg_index,
                        path,
                        &env,
                        state,
                        sh + 1,
                        rec,
                    )?);
                } else {
                    tgt_args.push(bar_child[j].weaken_hypotheses(1));
                }
            }
            let fal_eq = apply_clause_to_falsum(
                &ext_eq,
                pf_tgt.weaken_hypotheses(sh + 1),
                &tgt_lits,
                tgt_args,
                rec,
            )?;
            let imp = rec.prove_imp_intro(eq_sc, fal_eq)?;
            rec.prove_imp_elim(imp, eq_sh)
        })?;
        Ok((
            pf,
            d_eq.max(d_tgt) + 20 + 2 * dom_arity + 6 * path.len() + tgt_lits.len() + g_lits.len(),
        ))
    }
    pub(super) fn bool_eq_simp(
        self,
        parent: &ClauseId,
        lit_idx: &usize,
        deleted: &bool,
        const_is_top: &bool,
        const_on_left: &bool,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if *lit_idx >= p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let expected_len = if *deleted {
            p_lits.len().saturating_sub(1)
        } else {
            p_lits.len()
        };
        if g_lits.len() != expected_len {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let p_lit_atom = env.to_canonical_atom(&p_lits[*lit_idx].atom);
        let p_lit_pos = p_lits[*lit_idx].positive;

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let bar_target: BuiltProof<G> = if *deleted {
                if p_lit_pos {
                    match &p_lit_atom {
                        CanonicalTerm::Falsum => {
                            let fal_sc = ext
                                .scoped_term(&CanonicalTerm::Falsum)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let ext_f = ext.extend_hypothesis(fal_sc.clone());
                            let h_f = rec.use_hypothesis_in(&ext_f, 0)?;
                            rec.prove_not_intro_in(ext, fal_sc, h_f)?
                        }
                        CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                            let eq_sc = ext
                                .scoped_term(&p_lit_atom)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let ext_e = ext.extend_hypothesis(eq_sc.clone());
                            let mut h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
                            if matches!(r.as_ref(), CanonicalTerm::Truth)
                                && matches!(l.as_ref(), CanonicalTerm::Falsum)
                            {
                                h_eq = rec.prove_symm_in(&ext_e, h_eq)?;
                            }
                            let top_pf = rec.prove_truth_in(&ext_e)?;
                            let fal_pf = rec.prove_eq_mp(h_eq, top_pf)?;
                            rec.prove_not_intro_in(ext, eq_sc, fal_pf)?
                        }
                        _ => return Err(ReconstructError::CoreCheck),
                    }
                } else {
                    match &p_lit_atom {
                        CanonicalTerm::Truth => rec.prove_truth_in(ext)?,
                        CanonicalTerm::Eq(_, l, r) if l == r => {
                            let l_sc = ext
                                .scoped_term(l)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            rec.prove_refl(&l_sc)?
                        }
                        _ => return Err(ReconstructError::CoreCheck),
                    }
                }
            } else {
                let CanonicalTerm::Eq(CoreType::Prop, l_t, r_t) = &p_lit_atom else {
                    return Err(ReconstructError::CoreCheck);
                };
                let (other_t, swapped) = if *const_on_left {
                    (r_t.as_ref(), true)
                } else {
                    (l_t.as_ref(), false)
                };
                let bar_c = bar_child[*lit_idx].clone();
                if p_lit_pos {
                    let eq_sc = ext
                        .scoped_term(&p_lit_atom)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_e = ext.extend_hypothesis(eq_sc.clone());
                    let h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
                    let oriented = if swapped {
                        rec.prove_symm_in(&ext_e, h_eq)?
                    } else {
                        h_eq
                    };
                    let fal_e = if *const_is_top {
                        let top_eq_p = rec.prove_symm_in(&ext_e, oriented)?;
                        let top_pf = rec.prove_truth_in(&ext_e)?;
                        let p_pf = rec.prove_eq_mp(top_eq_p, top_pf)?;
                        rec.prove_not_elim_in(&ext_e, p_pf, bar_c.weaken_hypotheses(1))?
                    } else {
                        rec.prove_eq_mp(oriented, bar_c.weaken_hypotheses(1))?
                    };
                    rec.prove_not_intro_in(ext, eq_sc, fal_e)?
                } else {
                    let other_sc = ext
                        .scoped_term(other_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let eq_pf = if *const_is_top {
                        rec.prove_eq_truth_from_pos_in(ext, other_sc, bar_c)?
                    } else {
                        rec.prove_eq_falsum_from_neg_in(ext, other_sc, bar_c)?
                    };
                    if swapped {
                        rec.prove_symm_in(ext, eq_pf)?
                    } else {
                        eq_pf
                    }
                }
            };

            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == *lit_idx {
                    p_args.push(bar_target.clone());
                } else {
                    let cj = if *deleted && j > *lit_idx { j - 1 } else { j };
                    p_args.push(bar_child[cj].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 14 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn bool_unit_to_eq(
        self,
        parent: &ClauseId,
        lit_idx: usize,
        positive: bool,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if lit_idx >= p_lits.len()
            || g_lits.len() != p_lits.len()
            || p_lits[lit_idx].positive != positive
        {
            return Err(ReconstructError::CoreCheck);
        }
        let FoLit {
            positive: true,
            atom: FoAtom::Eq(ref s_fo, _),
        } = g_lits[lit_idx]
        else {
            return Err(ReconstructError::CoreCheck);
        };
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let s_t = env.to_canonical_term(s_fo);
        if p_lits.len() == 1 {
            let s_sc = sk_ctx
                .scoped_term(&s_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let pf = if positive {
                rec.prove_eq_truth_from_pos_in(sk_ctx, s_sc, pf_p)?
            } else {
                rec.prove_eq_falsum_from_neg_in(sk_ctx, s_sc, pf_p)?
            };
            return Ok((pf, d_p + 6));
        }

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let bar_eq = bar_child[lit_idx].clone();
            let s_sc = ext
                .scoped_term(&s_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let bar_p = if positive {
                let ext_s = ext.extend_hypothesis(s_sc.clone());
                let h_s = rec.use_hypothesis_in(&ext_s, 0)?;
                let eq_pf = rec.prove_eq_truth_from_pos_in(&ext_s, s_sc.clone(), h_s)?;
                let fal = rec.prove_not_elim_in(&ext_s, eq_pf, bar_eq.weaken_hypotheses(1))?;
                rec.prove_not_intro_in(ext, s_sc, fal)?
            } else {
                let not_s_sc = ext
                    .scoped_term(&CanonicalTerm::Not(Arc::new(s_t.clone())))
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_ns = ext.extend_hypothesis(not_s_sc);
                let h_ns = rec.use_hypothesis_in(&ext_ns, 0)?;
                let eq_pf = rec.prove_eq_falsum_from_neg_in(&ext_ns, s_sc.clone(), h_ns)?;
                let fal = rec.prove_not_elim_in(&ext_ns, eq_pf, bar_eq.weaken_hypotheses(1))?;
                rec.prove_by_contradiction_in(ext, &s_sc, fal)?
            };
            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == lit_idx {
                    p_args.push(bar_p.clone());
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 12 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn bool_narrow(
        self,
        parent: &ClauseId,
        lit_idx: usize,
        arg_index: usize,
        path: &[usize],
        subst: &FoSubst,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, subst, ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if lit_idx >= p_lits.len() || g_lits.len() != p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let before_root =
            atom_arg(&p_lits[lit_idx].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let after_root =
            atom_arg(&g_lits[lit_idx].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let before_sub = subterm_at_path(before_root, path).ok_or(ReconstructError::CoreCheck)?;
        let after_sub = subterm_at_path(after_root, path).ok_or(ReconstructError::CoreCheck)?;
        let before_c = env.to_canonical_term(before_sub);
        let after_c = env.to_canonical_term(after_sub);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let eq_pf = prove_bool_narrow_eq_in(ext, &before_c, &after_c, rec)?;
            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == lit_idx {
                    p_args.push(prove_bar_from_rewritten(
                        ext,
                        &p_lits[lit_idx],
                        &g_lits[lit_idx],
                        bar_child[lit_idx].clone(),
                        eq_pf.clone(),
                        arg_index,
                        path,
                        &env,
                        state,
                        sh,
                        rec,
                    )?);
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 20 + 6 * path.len() + p_lits.len() + g_lits.len()))
    }

    pub(super) fn bool_hoist(
        self,
        parent: &ClauseId,
        lit_idx: usize,
        arg_index: usize,
        path: &[usize],
        kind: BoolHoistKind,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if lit_idx >= p_lits.len() || g_lits.len() != p_lits.len() + 1 {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let before_root =
            atom_arg(&p_lits[lit_idx].atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
        let sub_s = subterm_at_path(before_root, path).ok_or(ReconstructError::CoreCheck)?;
        let s_c = env.to_canonical_term(sub_s);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let s_sc = ext
                .scoped_term(&s_c)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let bar_guard = bar_child[p_lits.len()].clone();
            let eq_pf = match kind {
                BoolHoistKind::EqHoist | BoolHoistKind::BoolToBot => {
                    rec.prove_eq_falsum_from_neg_in(ext, s_sc, bar_guard)?
                }
                BoolHoistKind::NeqHoist
                | BoolHoistKind::NotEqToTop
                | BoolHoistKind::BoolToTop => {
                    rec.prove_eq_truth_from_pos_in(ext, s_sc, bar_guard)?
                }
                BoolHoistKind::NotEqToBot => {
                    // `s_c` is `¬(a = b)`, `bar_guard` is `a = b`; derive `¬s_c = ¬¬(a = b)`.
                    let ext_s = ext.extend_hypothesis(s_sc.clone());
                    let h_s = rec.use_hypothesis_in(&ext_s, 0)?;
                    let fal =
                        rec.prove_not_elim_in(&ext_s, bar_guard.weaken_hypotheses(1), h_s)?;
                    let not_s = rec.prove_not_intro_in(ext, s_sc.clone(), fal)?;
                    rec.prove_eq_falsum_from_neg_in(ext, s_sc, not_s)?
                }
            };
            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == lit_idx {
                    p_args.push(prove_bar_from_rewritten(
                        ext,
                        &p_lits[lit_idx],
                        &g_lits[lit_idx],
                        bar_child[lit_idx].clone(),
                        eq_pf.clone(),
                        arg_index,
                        path,
                        &env,
                        state,
                        sh,
                        rec,
                    )?);
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 18 + 6 * path.len() + p_lits.len() + g_lits.len()))
    }

    pub(super) fn bool_prop_expand(
        self,
        parent: &ClauseId,
        lit_idx: usize,
        branch: u8,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if lit_idx >= p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let p_lit_pos = p_lits[lit_idx].positive;
        let p_lit_atom = env.to_canonical_atom(&p_lits[lit_idx].atom);
        let extra_lits = g_lits
            .len()
            .checked_sub(p_lits.len())
            .ok_or(ReconstructError::CoreCheck)?;
        if extra_lits > 1 {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let bar_p: BuiltProof<G> = match (p_lit_pos, &p_lit_atom, extra_lits) {
                // `±PropTrue(Eq(a, b))` -> `±(a = b)`: identical canonical atom!
                (_, CanonicalTerm::Eq(..), 0) => bar_child[lit_idx].clone(),
                // `¬PropTrue(Not(q))` -> `+PropTrue(q)` (or `¬PropTrue(Not(Eq))` -> `+(a = b)`):
                // `bar(¬Not(q)) = Not(q) = bar(+q)`!
                (false, CanonicalTerm::Not(_), 0) => bar_child[lit_idx].clone(),
                // `+PropTrue(Not(q))` -> `¬PropTrue(q)` (or `+PropTrue(Not(Eq))` -> `¬(a = b)`):
                // have `bar_c : q`, need `¬¬q`.
                (true, CanonicalTerm::Not(_), 0) => {
                    let atom_sc = ext
                        .scoped_term(&p_lit_atom)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_a = ext.extend_hypothesis(atom_sc.clone());
                    let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                    let fal = rec.prove_not_elim_in(
                        &ext_a,
                        bar_child[lit_idx].weaken_hypotheses(1),
                        h_a,
                    )?;
                    rec.prove_not_intro_in(ext, atom_sc, fal)?
                }
                // `+PropTrue(Or(p, q))` -> `+p ∨ +q` (`extra_lits == 1`)
                (true, CanonicalTerm::Or(l, r), 1) => {
                    let or_sc = ext
                        .scoped_term(&p_lit_atom)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_o = ext.extend_hypothesis(or_sc.clone());
                    let h_o = rec.use_hypothesis_in(&ext_o, 0)?;
                    let l_sc = ext_o
                        .scoped_term(l)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_ol = ext_o.extend_hypothesis(l_sc.clone());
                    let hl = rec.use_hypothesis_in(&ext_ol, 0)?;
                    let fal_l = rec.prove_not_elim_in(
                        &ext_ol,
                        hl,
                        bar_child[lit_idx].weaken_hypotheses(2),
                    )?;
                    let br_l = rec.prove_imp_intro(l_sc, fal_l)?;

                    let r_sc = ext_o
                        .scoped_term(r)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_or = ext_o.extend_hypothesis(r_sc.clone());
                    let hr = rec.use_hypothesis_in(&ext_or, 0)?;
                    let fal_r = rec.prove_not_elim_in(
                        &ext_or,
                        hr,
                        bar_child[lit_idx + 1].weaken_hypotheses(2),
                    )?;
                    let br_r = rec.prove_imp_intro(r_sc, fal_r)?;

                    let fal = rec.prove_or_elim_in(&ext_o, h_o, br_l, br_r)?;
                    rec.prove_not_intro_in(ext, or_sc, fal)?
                }
                // `+PropTrue(Imp(p, q))` -> `¬p ∨ +q` (`extra_lits == 1`)
                (true, CanonicalTerm::Imp(_, _), 1) => {
                    let imp_sc = ext
                        .scoped_term(&p_lit_atom)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_i = ext.extend_hypothesis(imp_sc.clone());
                    let h_i = rec.use_hypothesis_in(&ext_i, 0)?;
                    let q_pf =
                        rec.prove_imp_elim(h_i, bar_child[lit_idx].weaken_hypotheses(1))?;
                    let fal = rec.prove_not_elim_in(
                        &ext_i,
                        q_pf,
                        bar_child[lit_idx + 1].weaken_hypotheses(1),
                    )?;
                    rec.prove_not_intro_in(ext, imp_sc, fal)?
                }
                // `¬PropTrue(And(p, q))` -> `¬p ∨ ¬q` (`extra_lits == 1`)
                (false, CanonicalTerm::And(_, _), 1) => {
                    rec.prove_and_intro(bar_child[lit_idx].clone(), bar_child[lit_idx + 1].clone())?
                }
                // `+PropTrue(And(p, q))` -> `+p` (`branch == 0`) or `+q` (`branch == 1`)
                (true, CanonicalTerm::And(_, _), 0) => {
                    let and_sc = ext
                        .scoped_term(&p_lit_atom)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_a = ext.extend_hypothesis(and_sc.clone());
                    let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                    let proj = if branch == 0 {
                        rec.prove_and_left(h_a)?
                    } else {
                        rec.prove_and_right(h_a)?
                    };
                    let fal = rec.prove_not_elim_in(
                        &ext_a,
                        proj,
                        bar_child[lit_idx].weaken_hypotheses(1),
                    )?;
                    rec.prove_not_intro_in(ext, and_sc, fal)?
                }
                // `¬PropTrue(Or(p, q))` -> `¬p` (`branch == 0`) or `¬q` (`branch == 1`)
                (false, CanonicalTerm::Or(l, r), 0) => {
                    if branch == 0 {
                        let r_sc = ext
                            .scoped_term(r)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        rec.prove_or_left_in(ext, bar_child[lit_idx].clone(), r_sc)?
                    } else {
                        let l_sc = ext
                            .scoped_term(l)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        rec.prove_or_right_in(ext, l_sc, bar_child[lit_idx].clone())?
                    }
                }
                // `¬PropTrue(Imp(p, q))` -> `+p` (`branch == 0`) or `¬q` (`branch == 1`)
                (false, CanonicalTerm::Imp(l, r), 0) => {
                    let l_sc = ext
                        .scoped_term(l)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    if branch == 0 {
                        let ext_l = ext.extend_hypothesis(l_sc.clone());
                        let hl = rec.use_hypothesis_in(&ext_l, 0)?;
                        let fal = rec.prove_not_elim_in(
                            &ext_l,
                            hl,
                            bar_child[lit_idx].weaken_hypotheses(1),
                        )?;
                        let r_sc = ext_l
                            .scoped_term(r)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let q_pf = rec.prove_ex_falso(fal, &r_sc)?;
                        rec.prove_imp_intro(l_sc, q_pf)?
                    } else {
                        rec.prove_imp_intro(l_sc, bar_child[lit_idx].weaken_hypotheses(1))?
                    }
                }
                _ => return Err(ReconstructError::CoreCheck),
            };

            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == lit_idx {
                    p_args.push(bar_p.clone());
                } else if j < lit_idx {
                    p_args.push(bar_child[j].clone());
                } else {
                    p_args.push(bar_child[j + extra_lits].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 14 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn bool_eq_expand(
        self,
        parent: &ClauseId,
        lit_idx: &usize,
        branch: &u8,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if *lit_idx >= p_lits.len() || g_lits.len() != p_lits.len() + 1 {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let p_lit_atom = env.to_canonical_atom(&p_lits[*lit_idx].atom);
        let p_lit_pos = p_lits[*lit_idx].positive;
        let CanonicalTerm::Eq(CoreType::Prop, p_t, q_t) = &p_lit_atom else {
            return Err(ReconstructError::CoreCheck);
        };

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let bar_0 = bar_child[*lit_idx].clone();
            let bar_1 = bar_child[*lit_idx + 1].clone();
            let bar_eq: BuiltProof<G> = if p_lit_pos {
                let eq_sc = ext
                    .scoped_term(&p_lit_atom)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_e = ext.extend_hypothesis(eq_sc.clone());
                let h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
                let fal_e = if *branch == 0 {
                    let q_pf = rec.prove_eq_mp(h_eq, bar_0.weaken_hypotheses(1))?;
                    rec.prove_not_elim_in(&ext_e, q_pf, bar_1.weaken_hypotheses(1))?
                } else {
                    let q_eq_p = rec.prove_symm_in(&ext_e, h_eq)?;
                    let p_pf = rec.prove_eq_mp(q_eq_p, bar_1.weaken_hypotheses(1))?;
                    rec.prove_not_elim_in(&ext_e, p_pf, bar_0.weaken_hypotheses(1))?
                };
                rec.prove_not_intro_in(ext, eq_sc, fal_e)?
            } else {
                let p_sc = ext
                    .scoped_term(p_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let q_sc = ext
                    .scoped_term(q_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                if *branch == 0 {
                    let ctx_p = ext.extend_hypothesis(p_sc.clone());
                    let h_p = rec.use_hypothesis_in(&ctx_p, 0)?;
                    let fal_p = rec.prove_not_elim_in(&ctx_p, h_p, bar_0.weaken_hypotheses(1))?;
                    let q_in_p = ctx_p
                        .scoped_term(q_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let q_pf = rec.prove_ex_falso(fal_p, &q_in_p)?;
                    let p_to_q = rec.prove_imp_intro(p_sc.clone(), q_pf)?;

                    let ctx_q = ext.extend_hypothesis(q_sc.clone());
                    let h_q = rec.use_hypothesis_in(&ctx_q, 0)?;
                    let fal_q = rec.prove_not_elim_in(&ctx_q, h_q, bar_1.weaken_hypotheses(1))?;
                    let p_in_q = ctx_q
                        .scoped_term(p_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let p_pf = rec.prove_ex_falso(fal_q, &p_in_q)?;
                    let q_to_p = rec.prove_imp_intro(q_sc.clone(), p_pf)?;

                    rec.prove_prop_eq_from_iff_in(ext, p_sc, q_sc, p_to_q, q_to_p)?
                } else {
                    let p_to_q = rec.prove_imp_intro(p_sc.clone(), bar_1.weaken_hypotheses(1))?;
                    let q_to_p = rec.prove_imp_intro(q_sc.clone(), bar_0.weaken_hypotheses(1))?;
                    rec.prove_prop_eq_from_iff_in(ext, p_sc, q_sc, p_to_q, q_to_p)?
                }
            };

            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == *lit_idx {
                    p_args.push(bar_eq.clone());
                } else if j < *lit_idx {
                    p_args.push(bar_child[j].clone());
                } else {
                    p_args.push(bar_child[j + 1].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 14 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn ho_beta_subst(
        self,
        parent: &ClauseId,
        subst: &FoSubst,
        actions: &[HoLitAction],
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, subst, ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if actions.len() != p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (pl, act) in p_lits.iter().zip(actions.iter()) {
                let arg_pf = match act {
                    HoLitAction::Keep(c_idx) => bar_child
                        .get(*c_idx)
                        .cloned()
                        .ok_or(ReconstructError::CoreCheck)?,
                    HoLitAction::DeleteTrue => {
                        let atom_t = env.to_canonical_atom(&pl.atom);
                        let atom_sc = ext
                            .scoped_term(&atom_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let top_pf = rec.prove_truth_in(ext)?;
                        rec.prove_convert_in(ext, top_pf, &atom_sc)?
                    }
                    HoLitAction::DeleteFalse => {
                        let atom_t = env.to_canonical_atom(&pl.atom);
                        let atom_sc = ext
                            .scoped_term(&atom_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let ext_a = ext.extend_hypothesis(atom_sc.clone());
                        let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                        let fal_sc = ext_a
                            .scoped_term(&CanonicalTerm::Falsum)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let fal_pf = rec.prove_convert_in(&ext_a, h_a, &fal_sc)?;
                        rec.prove_not_intro_in(ext, atom_sc, fal_pf)?
                    }
                    HoLitAction::DeleteEqRefl => {
                        let FoAtom::Eq(l, _) = &pl.atom else {
                            return Err(ReconstructError::CoreCheck);
                        };
                        let l_can = env.to_canonical_term(l);
                        let l_sc = ext
                            .scoped_term(&l_can)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let refl = rec.prove_refl(&l_sc)?;
                        let target_t = env.to_canonical_atom(&pl.atom);
                        let target_sc = ext
                            .scoped_term(&target_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        rec.prove_convert_in(ext, refl, &target_sc)?
                    }
                    HoLitAction::DeletePredRefl(t) => {
                        let gt = ground_term(t, ground_subst, table);
                        let t_can = env.to_canonical_term(&gt);
                        let t_sc = ext
                            .scoped_term(&t_can)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let refl = rec.prove_refl(&t_sc)?;
                        let target_t = env.to_canonical_atom(&pl.atom);
                        let target_sc = ext
                            .scoped_term(&target_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        rec.prove_convert_in(ext, refl, &target_sc)?
                    }
                    HoLitAction::DeletePredNotRefl(t) => {
                        let gt = ground_term(t, ground_subst, table);
                        let t_can = env.to_canonical_term(&gt);
                        let atom_t = env.to_canonical_atom(&pl.atom);
                        let atom_sc = ext
                            .scoped_term(&atom_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let ext_a = ext.extend_hypothesis(atom_sc.clone());
                        let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                        let t_sc = ext_a
                            .scoped_term(&t_can)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let refl = rec.prove_refl(&t_sc)?;
                        let not_eq_t =
                            CanonicalTerm::Not(Arc::new(refl.statement().term().clone()));
                        let not_eq_sc = ext_a
                            .scoped_term(&not_eq_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let not_eq_pf = rec.prove_convert_in(&ext_a, h_a, &not_eq_sc)?;
                        let fal_pf = rec.prove_not_elim_in(&ext_a, refl, not_eq_pf)?;
                        rec.prove_not_intro_in(ext, atom_sc, fal_pf)?
                    }
                    HoLitAction::BetaSame(c_idx) => {
                        let bc = bar_child
                            .get(*c_idx)
                            .cloned()
                            .ok_or(ReconstructError::CoreCheck)?;
                        let target_atom = env.to_canonical_atom(&pl.atom);
                        let target_bar = if pl.positive {
                            CanonicalTerm::Not(Arc::new(target_atom))
                        } else {
                            target_atom
                        };
                        let target_sc = ext
                            .scoped_term(&target_bar)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        rec.prove_convert_in(ext, bc, &target_sc)?
                    }
                    HoLitAction::BetaFlip(c_idx) => {
                        let bc = bar_child
                            .get(*c_idx)
                            .cloned()
                            .ok_or(ReconstructError::CoreCheck)?;
                        let target_atom = env.to_canonical_atom(&pl.atom);
                        if pl.positive {
                            // `bc : C_atom`, `target_atom ≡_β ¬C_atom`; need `¬target_atom`.
                            let atom_sc = ext
                                .scoped_term(&target_atom)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let ext_a = ext.extend_hypothesis(atom_sc.clone());
                            let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                            let not_c_t =
                                CanonicalTerm::Not(Arc::new(bc.statement().term().clone()));
                            let not_c_sc = ext_a
                                .scoped_term(&not_c_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let not_c_pf = rec.prove_convert_in(&ext_a, h_a, &not_c_sc)?;
                            let fal_pf =
                                rec.prove_not_elim_in(&ext_a, bc.weaken_hypotheses(1), not_c_pf)?;
                            rec.prove_not_intro_in(ext, atom_sc, fal_pf)?
                        } else {
                            // `bc : ¬C_atom`, `target_atom ≡_β ¬C_atom`; need `target_atom`.
                            let atom_sc = ext
                                .scoped_term(&target_atom)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            rec.prove_convert_in(ext, bc, &atom_sc)?
                        }
                    }
                };
                p_args.push(arg_pf);
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 12 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn leibniz_elim(
        self,
        parent: &ClauseId,
        kind: LeibnizKind,
        subst: &FoSubst,
        converted: &[(usize, usize)],
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, subst, ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();

        if let LeibnizKind::PropEq { lit_idx } = kind {
            if lit_idx >= p_lits.len() || g_lits.len() != p_lits.len() {
                return Err(ReconstructError::CoreCheck);
            }
            let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
            let FoAtom::Eq(ref s_fo, _) = g_lits[lit_idx].atom else {
                return Err(ReconstructError::CoreCheck);
            };
            let s_can = env.to_canonical_term(s_fo);
            let eq_st_can = env.to_canonical_atom(&g_lits[lit_idx].atom);
            let p_eq_can = env.to_canonical_atom(&p_lits[lit_idx].atom);
            let CanonicalTerm::Eq(CoreType::Prop, ref p_lhs_can, _) = p_eq_can else {
                return Err(ReconstructError::CoreCheck);
            };

            let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
                // `bar_child[lit_idx] : ¬(s = t)`. Prove `¬(P_sub@s̄ =_Prop P_sub@t̄)` via
                // `Refl(s) ≡_β P_sub@s̄`, `EqMp`, `P_sub@t̄ ≡_β (s = t)`!
                let p_eq_sc = ext
                    .scoped_term(&p_eq_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_e = ext.extend_hypothesis(p_eq_sc.clone());
                let h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
                let s_sc = ext_e
                    .scoped_term(&s_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let refl = rec.prove_refl(&s_sc)?;
                let p_lhs_sc = ext_e
                    .scoped_term(p_lhs_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let lhs_pf = rec.prove_convert_in(&ext_e, refl, &p_lhs_sc)?;
                let rhs_pf = rec.prove_eq_mp(h_eq, lhs_pf)?;
                let eq_st_sc = ext_e
                    .scoped_term(&eq_st_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let st_pf = rec.prove_convert_in(&ext_e, rhs_pf, &eq_st_sc)?;
                let fal_e = rec.prove_not_elim_in(
                    &ext_e,
                    st_pf,
                    bar_child[lit_idx].weaken_hypotheses(1),
                )?;
                let bar_p = rec.prove_not_intro_in(ext, p_eq_sc, fal_e)?;
                let mut p_args = bar_child.to_vec();
                p_args[lit_idx] = bar_p;
                apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
            })?;
            return Ok((pf, d_p + 14 + g_lits.len()));
        }

        let (pivot_lit, dual) = match kind {
            LeibnizKind::Standard { pivot_lit } => (pivot_lit, false),
            LeibnizKind::Dual { pivot_lit } => (pivot_lit, true),
            LeibnizKind::PropEq { .. } => unreachable!(),
        };
        if pivot_lit >= p_lits.len() || g_lits.len() + 1 != p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let conv_map: BTreeMap<usize, usize> = converted.iter().copied().collect();

        let s_k_term = converted
            .first()
            .and_then(|&(_, c_idx)| g_lits.get(c_idx))
            .and_then(|gl| match &gl.atom {
                FoAtom::Eq(l, _) => Some(env.to_canonical_term(l)),
                _ => None,
            })
            .ok_or(ReconstructError::CoreCheck)?;

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (j, pl) in p_lits.iter().enumerate() {
                if j == pivot_lit {
                    let target_t = env.to_canonical_atom(&pl.atom);
                    let target_sc = ext
                        .scoped_term(&target_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    if !dual {
                        let s_sc = ext
                            .scoped_term(&s_k_term)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let refl = rec.prove_refl(&s_sc)?;
                        p_args.push(rec.prove_convert_in(ext, refl, &target_sc)?);
                    } else {
                        // Dual pivot is `+((λz̄. s ≠ z) @ s̄)`; need `¬target_t`.
                        let ext_a = ext.extend_hypothesis(target_sc.clone());
                        let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                        let s_sc = ext_a
                            .scoped_term(&s_k_term)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let refl = rec.prove_refl(&s_sc)?;
                        let not_eq_t =
                            CanonicalTerm::Not(Arc::new(refl.statement().term().clone()));
                        let not_eq_sc = ext_a
                            .scoped_term(&not_eq_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let not_eq_pf = rec.prove_convert_in(&ext_a, h_a, &not_eq_sc)?;
                        let fal_pf = rec.prove_not_elim_in(&ext_a, refl, not_eq_pf)?;
                        p_args.push(rec.prove_not_intro_in(ext, target_sc, fal_pf)?);
                    }
                } else if let Some(&c_idx) = conv_map.get(&j) {
                    let bc = bar_child[c_idx].clone();
                    let target_atom = env.to_canonical_atom(&pl.atom);
                    if !dual {
                        let target_bar = if pl.positive {
                            CanonicalTerm::Not(Arc::new(target_atom))
                        } else {
                            target_atom
                        };
                        let target_sc = ext
                            .scoped_term(&target_bar)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        p_args.push(rec.prove_convert_in(ext, bc, &target_sc)?);
                    } else if pl.positive {
                        // `pl` is `+((λz̄. s ≠ z) @ ū)`, `bc : (s = u)`; need `¬target_atom`.
                        let atom_sc = ext
                            .scoped_term(&target_atom)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let ext_a = ext.extend_hypothesis(atom_sc.clone());
                        let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
                        let not_eq_t =
                            CanonicalTerm::Not(Arc::new(bc.statement().term().clone()));
                        let not_eq_sc = ext_a
                            .scoped_term(&not_eq_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let not_eq_pf = rec.prove_convert_in(&ext_a, h_a, &not_eq_sc)?;
                        let fal_pf =
                            rec.prove_not_elim_in(&ext_a, bc.weaken_hypotheses(1), not_eq_pf)?;
                        p_args.push(rec.prove_not_intro_in(ext, atom_sc, fal_pf)?);
                    } else {
                        // `pl` is `¬((λz̄. s ≠ z) @ ū)`, `bc : ¬(s = u)`; need `target_atom`.
                        let atom_sc = ext
                            .scoped_term(&target_atom)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        p_args.push(rec.prove_convert_in(ext, bc, &atom_sc)?);
                    }
                } else {
                    let cj = if j > pivot_lit { j - 1 } else { j };
                    p_args.push(bar_child[cj].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 12 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn pos_ext(
        self,
        parent: &ClauseId,
        lit_idx: &usize,
        ext_var: &VarId,
        diff_sym: &SymId,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let Some(FoLit {
            positive: true,
            atom: FoAtom::Eq(g_f, g_g),
        }) = g_lits.get(*lit_idx)
        else {
            return Err(ReconstructError::CoreCheck);
        };
        let g_f_can = env.to_canonical_term(g_f);
        if g_f == g_g {
            let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, _sh, rec| {
                let f_sc = ext
                    .scoped_term(&g_f_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let refl = rec.prove_refl(&f_sc)?;
                rec.prove_not_elim_in(ext, refl, bar_child[*lit_idx].clone())
            })?;
            return Ok((pf, 4 + g_lits.len()));
        }
        let g_g_can = env.to_canonical_term(g_g);
        let diff_term = FoTerm::app(*diff_sym, vec![g_f.clone(), g_g.clone()]);
        let drinker_lvl = *state
            .sk_drinker_hyp
            .get(&diff_term)
            .ok_or(ReconstructError::CoreCheck)?;
        let arrow_ty = table.term_type(g_f).clone();

        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let mut ext_subst = FoSubst::new();
        ext_subst.bind(*ext_var, diff_term);
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &ext_subst, ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if *lit_idx >= p_lits.len() || p_lits.len() != g_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let eq_d_atom = env.to_canonical_atom(&p_lits[*lit_idx].atom);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            // Need `¬(g_f @ d = g_g @ d)` from `bar_child[*lit_idx] : ¬(g_f = g_g)` + Drinker.
            let eq_d_sc = ext
                .scoped_term(&eq_d_atom)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_e = ext.extend_hypothesis(eq_d_sc.clone());
            let fg_eq = prove_fun_eq_from_diff_hyp(
                &ext_e,
                state,
                drinker_lvl,
                sh + 1,
                &arrow_ty,
                &g_f_can,
                &g_g_can,
                rec,
            )?;
            let fal_e =
                rec.prove_not_elim_in(&ext_e, fg_eq, bar_child[*lit_idx].weaken_hypotheses(1))?;
            let bar_p_lit = rec.prove_not_intro_in(ext, eq_d_sc, fal_e)?;

            let mut p_args = bar_child.to_vec();
            p_args[*lit_idx] = bar_p_lit;
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 14 + g_lits.len()))
    }

    pub(super) fn pos_pred_ext(
        self,
        fwd: &ClauseId,
        bwd: &ClauseId,
        fwd_var: &VarId,
        bwd_var: &VarId,
        diff_sym: &SymId,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let [FoLit {
            positive: true,
            atom: FoAtom::Eq(g_f, g_g),
        }] = g_lits
        else {
            return Err(ReconstructError::CoreCheck);
        };
        let g_f_can = env.to_canonical_term(g_f);
        if g_f == g_g {
            let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, _sh, rec| {
                let f_sc = ext
                    .scoped_term(&g_f_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let refl = rec.prove_refl(&f_sc)?;
                rec.prove_not_elim_in(ext, refl, bar_child[0].clone())
            })?;
            return Ok((pf, 5));
        }
        let g_g_can = env.to_canonical_term(g_g);
        let diff_term = FoTerm::app(*diff_sym, vec![g_f.clone(), g_g.clone()]);
        let drinker_lvl = *state
            .sk_drinker_hyp
            .get(&diff_term)
            .ok_or(ReconstructError::CoreCheck)?;
        let arrow_ty = table.term_type(g_f).clone();

        let mut fwd_ext_subst = FoSubst::new();
        fwd_ext_subst.bind(*fwd_var, diff_term.clone());
        let cl_f = arena.get(*fwd);
        let sf = match &cl_f.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let gf_sub = lift_ground_subst(&cl_f.lits, sf, 0, &fwd_ext_subst, ground_subst, table);
        let f_lits: Vec<FoLit> = cl_f.lits.iter().map(|l| ground_lit(l, &gf_sub, table)).collect();
        let mut bwd_ext_subst = FoSubst::new();
        bwd_ext_subst.bind(*bwd_var, diff_term.clone());
        let cl_b = arena.get(*bwd);
        let sb = match &cl_b.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let gb_sub = lift_ground_subst(&cl_b.lits, sb, 0, &bwd_ext_subst, ground_subst, table);
        let b_lits: Vec<FoLit> = cl_b.lits.iter().map(|l| ground_lit(l, &gb_sub, table)).collect();
        if f_lits.len() != 2 || b_lits.len() != 2 {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_fwd, d_f) = lookup_lemma_pf(*fwd, &f_lits, state, lemma_level, inlined, rec)?;
        let (pf_bwd, d_b) = lookup_lemma_pf(*bwd, &b_lits, state, lemma_level, inlined, rec)?;

        let d_can = env.to_canonical_term(&diff_term);
        let fd_t = CanonicalTerm::App(Arc::new(g_f_can.clone()), Arc::new(d_can.clone()));
        let gd_t = CanonicalTerm::App(Arc::new(g_g_can.clone()), Arc::new(d_can));
        let eq_d_t = CanonicalTerm::Eq(CoreType::Prop, Arc::new(fd_t.clone()), Arc::new(gd_t.clone()));

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let fd_sc = ext
                .scoped_term(&fd_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let gd_sc = ext
                .scoped_term(&gd_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            // 1. Prove `f@d → g@d` from `pf_fwd` (`[¬f@d, +g@d]` or `[+g@d, ¬f@d]`).
            let ctx_fd = ext.extend_hypothesis(fd_sc.clone());
            let h_fd = rec.use_hypothesis_in(&ctx_fd, 0)?;
            let not_gd_sc = ctx_fd
                .scoped_term(&CanonicalTerm::Not(Arc::new(gd_t.clone())))
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ctx_fd_ngd = ctx_fd.extend_hypothesis(not_gd_sc);
            let h_ngd = rec.use_hypothesis_in(&ctx_fd_ngd, 0)?;
            let fwd_args = if !f_lits[0].positive {
                vec![h_fd.weaken_hypotheses(1), h_ngd]
            } else {
                vec![h_ngd, h_fd.weaken_hypotheses(1)]
            };
            let fal_1 = apply_clause_to_falsum(
                &ctx_fd_ngd,
                pf_fwd.weaken_hypotheses(sh + 2),
                &f_lits,
                fwd_args,
                rec,
            )?;
            let gd_pf = rec.prove_by_contradiction_in(&ctx_fd, &gd_sc, fal_1)?;
            let fd_to_gd = rec.prove_imp_intro(fd_sc.clone(), gd_pf)?;

            // 2. Prove `g@d → f@d` from `pf_bwd` (`[¬g@d, +f@d]` or `[+f@d, ¬g@d]`).
            let ctx_gd = ext.extend_hypothesis(gd_sc.clone());
            let h_gd = rec.use_hypothesis_in(&ctx_gd, 0)?;
            let not_fd_sc = ctx_gd
                .scoped_term(&CanonicalTerm::Not(Arc::new(fd_t.clone())))
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ctx_gd_nfd = ctx_gd.extend_hypothesis(not_fd_sc);
            let h_nfd = rec.use_hypothesis_in(&ctx_gd_nfd, 0)?;
            let bwd_args = if !b_lits[0].positive {
                vec![h_gd.weaken_hypotheses(1), h_nfd]
            } else {
                vec![h_nfd, h_gd.weaken_hypotheses(1)]
            };
            let fal_2 = apply_clause_to_falsum(
                &ctx_gd_nfd,
                pf_bwd.weaken_hypotheses(sh + 2),
                &b_lits,
                bwd_args,
                rec,
            )?;
            let fd_pf = rec.prove_by_contradiction_in(&ctx_gd, &fd_sc, fal_2)?;
            let gd_to_fd = rec.prove_imp_intro(gd_sc.clone(), fd_pf)?;

            // 3. `f@d =_Prop g@d` -> cut into `ext_e` -> Drinker -> `prove_fun_ext_in` -> `f = g`!
            let eq_d_pf = rec.prove_prop_eq_from_iff_in(ext, fd_sc, gd_sc, fd_to_gd, gd_to_fd)?;
            let eq_d_sc = ext
                .scoped_term(&eq_d_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_e = ext.extend_hypothesis(eq_d_sc.clone());
            let fg_eq = prove_fun_eq_from_diff_hyp(
                &ext_e,
                state,
                drinker_lvl,
                sh + 1,
                &arrow_ty,
                &g_f_can,
                &g_g_can,
                rec,
            )?;
            let fal_e =
                rec.prove_not_elim_in(&ext_e, fg_eq, bar_child[0].weaken_hypotheses(1))?;
            let imp = rec.prove_imp_intro(eq_d_sc, fal_e)?;
            rec.prove_imp_elim(imp, eq_d_pf)
        })?;
        Ok((pf, d_f.max(d_b) + 18))
    }

    pub(super) fn neg_ext(
        self,
        parent: &ClauseId,
        lit_idx: &usize,
        diff_sym: &SymId,
        prop_branch: &Option<u8>,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        let expected_len = if prop_branch.is_some() {
            p_lits.len() + 1
        } else {
            p_lits.len()
        };
        if *lit_idx >= p_lits.len() || g_lits.len() != expected_len {
            return Err(ReconstructError::CoreCheck);
        }
        let FoLit {
            positive: false,
            atom: FoAtom::Eq(g_f, g_g),
        } = &p_lits[*lit_idx]
        else {
            return Err(ReconstructError::CoreCheck);
        };
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let g_f_can = env.to_canonical_term(g_f);
        let g_g_can = env.to_canonical_term(g_g);
        let arrow_ty = table.term_type(g_f).clone();
        let diff_term = FoTerm::app(*diff_sym, vec![g_f.clone(), g_g.clone()]);

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let fg_eq: BuiltProof<G> = if g_f == g_g {
                let f_sc = ext
                    .scoped_term(&g_f_can)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_refl(&f_sc)?
            } else {
                let drinker_lvl = *state
                    .sk_drinker_hyp
                    .get(&diff_term)
                    .ok_or(ReconstructError::CoreCheck)?;
                let eq_d_pf: BuiltProof<G> = match prop_branch {
                    None => bar_child[*lit_idx].clone(),
                    Some(branch) => {
                        let d_can = env.to_canonical_term(&diff_term);
                        let fd_t =
                            CanonicalTerm::App(Arc::new(g_f_can.clone()), Arc::new(d_can.clone()));
                        let gd_t = CanonicalTerm::App(Arc::new(g_g_can.clone()), Arc::new(d_can));
                        let fd_sc = ext
                            .scoped_term(&fd_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let gd_sc = ext
                            .scoped_term(&gd_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let bar_0 = bar_child[*lit_idx].clone();
                        let bar_1 = bar_child[*lit_idx + 1].clone();
                        if *branch == 0 {
                            // child has `+f@d ∨ +g@d`: `bar_0 : ¬f@d`, `bar_1 : ¬g@d`
                            let ctx_f = ext.extend_hypothesis(fd_sc.clone());
                            let h_f = rec.use_hypothesis_in(&ctx_f, 0)?;
                            let fal_f =
                                rec.prove_not_elim_in(&ctx_f, h_f, bar_0.weaken_hypotheses(1))?;
                            let gd_in_f = ctx_f
                                .scoped_term(&gd_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let gd_pf = rec.prove_ex_falso(fal_f, &gd_in_f)?;
                            let f_to_g = rec.prove_imp_intro(fd_sc.clone(), gd_pf)?;

                            let ctx_g = ext.extend_hypothesis(gd_sc.clone());
                            let h_g = rec.use_hypothesis_in(&ctx_g, 0)?;
                            let fal_g =
                                rec.prove_not_elim_in(&ctx_g, h_g, bar_1.weaken_hypotheses(1))?;
                            let fd_in_g = ctx_g
                                .scoped_term(&fd_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let fd_pf = rec.prove_ex_falso(fal_g, &fd_in_g)?;
                            let g_to_f = rec.prove_imp_intro(gd_sc.clone(), fd_pf)?;

                            rec.prove_prop_eq_from_iff_in(ext, fd_sc, gd_sc, f_to_g, g_to_f)?
                        } else {
                            // child has `¬f@d ∨ ¬g@d`: `bar_0 : f@d`, `bar_1 : g@d`
                            let f_to_g =
                                rec.prove_imp_intro(fd_sc.clone(), bar_1.weaken_hypotheses(1))?;
                            let g_to_f =
                                rec.prove_imp_intro(gd_sc.clone(), bar_0.weaken_hypotheses(1))?;
                            rec.prove_prop_eq_from_iff_in(ext, fd_sc, gd_sc, f_to_g, g_to_f)?
                        }
                    }
                };
                let eq_d_sc = eq_d_pf.statement().clone();
                let ext_e = ext.extend_hypothesis(eq_d_sc.clone());
                let fg_in_e = prove_fun_eq_from_diff_hyp(
                    &ext_e,
                    state,
                    drinker_lvl,
                    sh + 1,
                    &arrow_ty,
                    &g_f_can,
                    &g_g_can,
                    rec,
                )?;
                let imp = rec.prove_imp_intro(eq_d_sc, fg_in_e)?;
                rec.prove_imp_elim(imp, eq_d_pf)?
            };

            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == *lit_idx {
                    p_args.push(fg_eq.clone());
                } else if prop_branch.is_some() && j > *lit_idx {
                    p_args.push(bar_child[j + 1].clone());
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 16 + p_lits.len() + g_lits.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::reconstruct_refutation_in_ctx;
    use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
    use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource};
    use crate::engines::superposition::term::{
        FoAtom, FoLit, FoSubst, FoTerm, SymTable, VarId, SORT_PROP,
    };
    use crate::engines::BudgetTracker;
    use crate::reconstruct::ProofReconstructor;
    use crate::SolverBudget;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::{replay_derivation, ProofContext};
    use std::sync::Arc;

    #[test]
    fn bool_eq_simp_p0_grounded_truth_eq_falsum_replays_cleanly() {
        // Direct unit lock on parent `+(X = ⊥) ∨ c` simplified via `BoolEqSimp`
        // (`const_is_top = false, const_on_left = false`) to `-PropTrue(X) ∨ c`, then
        // resolved against `+PropTrue(⊤)` (grounding `X := ⊤`!) and `¬c`.
        let foundation = checked_foundation().expect("foundation");
        let gt = GlobalTyping::from_lookup(|id| match *id {
            1 => Some(CoreType::Prop), // c : Prop
            _ => None,
        });
        let c = CanonicalTerm::Global(1);
        let root = ProofContext::root(foundation, gt);
        let h_not_c = root
            .scoped_term(&CanonicalTerm::Not(Arc::new(c.clone())))
            .expect("not c");
        let h_ax = root
            .scoped_term(&CanonicalTerm::Forall(
                CoreType::Prop,
                Arc::new(CanonicalTerm::Or(
                    Arc::new(CanonicalTerm::Eq(
                        CoreType::Prop,
                        Arc::new(CanonicalTerm::Bound(0)),
                        Arc::new(CanonicalTerm::Falsum),
                    )),
                    Arc::new(c.clone()),
                )),
            ))
            .expect("ax");
        let ctx = root.extend_hypothesis(h_not_c).extend_hypothesis(h_ax);

        let mut table: SymTable<u32> = SymTable::new();
        let prop_sort = table.intern_sort(&CoreType::Prop).expect("prop sort");
        assert_eq!(prop_sort, SORT_PROP);
        let prop_true = table.intern_prop_true_pred();
        let top_sym = table.intern_sorted(CanonicalTerm::Truth, 0, prop_sort);
        let bot_sym = table.intern_sorted(CanonicalTerm::Falsum, 0, prop_sort);
        let c_sym = table.intern_sorted(c, 0, prop_sort);
        table.enable_fool(prop_sort, top_sym, bot_sym, prop_true);

        let x = VarId::new(0, prop_sort);
        let mut arena = ClauseArena::new();
        // Hyp(0) is the most recently extended hypothesis: `∀X:Prop. (X = ⊥) ∨ c`
        let parent_cid = arena.alloc(
            vec![
                FoLit {
                    positive: true,
                    atom: FoAtom::Eq(FoTerm::Var(x), FoTerm::constant(bot_sym)),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(prop_true, [FoTerm::constant(c_sym)]),
                },
            ],
            StepOrigin::Input(InputClauseMeta {
                source: InputSource::Hyp(0),
                root_source: InputSource::Hyp(0),
                step: Arc::new(CnfStep::ForallRefute {
                    var: x,
                    inner: Arc::new(CnfStep::OrRefute(
                        Arc::new(CnfStep::Leaf),
                        Arc::new(CnfStep::Leaf),
                    )),
                }),
                is_conjecture: false,
            }),
            0,
            0,
        );
        // Hyp(1) is `¬c`
        let neg_c_cid = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(prop_true, [FoTerm::constant(c_sym)]),
            }],
            StepOrigin::Input(InputClauseMeta {
                source: InputSource::Hyp(1),
                root_source: InputSource::Hyp(1),
                step: Arc::new(CnfStep::Not(Arc::new(CnfStep::Leaf))),
                is_conjecture: true,
            }),
            0,
            0,
        );
        // BoolEqSimp: `+(X = ⊥) ∨ c` -> `-PropTrue(X) ∨ c`
        let simp_cid = arena.alloc(
            vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(prop_true, [FoTerm::Var(x)]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(prop_true, [FoTerm::constant(c_sym)]),
                },
            ],
            StepOrigin::BoolEqSimp {
                parent: parent_cid,
                lit_idx: 0,
                deleted: false,
                const_is_top: false,
                const_on_left: false,
            },
            0,
            0,
        );
        // Ground `X := ⊤`: `PropTrue(⊤)` resolves `-PropTrue(X)` leaving `[+c]`, then `¬c` -> `⊥`!
        let top_cid = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(prop_true, [FoTerm::constant(top_sym)]),
            }],
            StepOrigin::Input(InputClauseMeta {
                source: InputSource::FoolAxiom(
                    crate::engines::superposition::cnf::FoolAxiomKind::TruthIsTrue,
                ),
                root_source: InputSource::FoolAxiom(
                    crate::engines::superposition::cnf::FoolAxiomKind::TruthIsTrue,
                ),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            }),
            0,
            0,
        );
        let mut mgu_top = FoSubst::new();
        mgu_top.bind(x, FoTerm::constant(top_sym));
        let unit_c_cid = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(prop_true, [FoTerm::constant(c_sym)]),
            }],
            StepOrigin::Resolution {
                c1: simp_cid,
                lit1: 0,
                c2: top_cid,
                lit2: 0,
                c2_offset: 1,
                eq_flipped: false,
                mgu: mgu_top,
            },
            1,
            0,
        );
        let empty_cid = arena.alloc(
            Vec::new(),
            StepOrigin::Resolution {
                c1: unit_c_cid,
                lit1: 0,
                c2: neg_c_cid,
                lit2: 0,
                c2_offset: 1,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            2,
            0,
        );

        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 10_000);
        let mut budget = BudgetTracker::new(SolverBudget::default());
        let pf = reconstruct_refutation_in_ctx(empty_cid, &arena, &ctx, &table, &mut rec, &mut budget)
            .expect("grounded +(⊤ = ⊥) BoolEqSimp must reconstruct without Kernel rejection");
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept reconstructed proof");
        assert_eq!(*replayed.term(), CanonicalTerm::Falsum);
    }
}
