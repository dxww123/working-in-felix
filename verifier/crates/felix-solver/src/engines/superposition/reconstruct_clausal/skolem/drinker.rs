//! Construct classical witnesses for existential and universal Skolem steps.

use crate::engines::superposition::term::default_inhabitant;
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Prove `∃x:ty. ((∃y:ty. body[y]) → body[x])` in `ctx`, where `body` lives in
/// `ctx.extend_binder(ty)` (pure classical HOL + constructive `default_inhabitant(ty)`, zero choice!).
pub(super) fn prove_drinker_exists<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ty: &CoreType,
    body: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let ex_y = CanonicalTerm::Exists(ty.clone(), Arc::new(body.clone()));
    let ex_y_s1 = felix_core::shift_canonical(1, 0, &ex_y);
    let g_body = CanonicalTerm::Imp(Arc::new(ex_y_s1.clone()), Arc::new(body.clone()));
    let g_term = CanonicalTerm::Exists(ty.clone(), Arc::new(g_body.clone()));

    let g_sc = ctx
        .scoped_term(&g_term)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let not_g_sc = ctx
        .scoped_term(&CanonicalTerm::Not(Arc::new(g_term.clone())))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx1 = ctx.extend_hypothesis(not_g_sc);

    // 1. Prove `¬(∃y:ty. body[y])` in `ctx1`.
    let ex_y_sc1 = ctx1
        .scoped_term(&ex_y)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx2 = ctx1.extend_hypothesis(ex_y_sc1.clone());
    let ctx2_b = ctx2.extend_binder(ty.clone());
    let body_sc2b = ctx2_b
        .scoped_term(body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx2_bh = ctx2_b.extend_hypothesis(body_sc2b.clone());

    let ex_y_s1_sc = ctx2_bh
        .scoped_term(&ex_y_s1)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx2_bh2 = ctx2_bh.extend_hypothesis(ex_y_s1_sc.clone());
    let body_pf_2 = rec.use_hypothesis_in(&ctx2_bh2, 1)?;
    let imp_w = rec.prove_imp_intro(ex_y_s1_sc, body_pf_2)?;

    let w_sc = ctx2_bh
        .scoped_term(&CanonicalTerm::Bound(0))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_body_in_ctx2bh = felix_core::shift_canonical(1, 1, &g_body);
    let ctx2_bh_b = ctx2_bh.extend_binder(ty.clone());
    let g_body_sc2bhb = ctx2_bh_b
        .scoped_term(&g_body_in_ctx2bh)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_pf_w = rec.prove_exists_intro_in(&ctx2_bh, w_sc, g_body_sc2bhb, imp_w)?;
    // Hyp stack in `ctx2_bh`: [0: body[w], 1: ∃y. body, 2: ¬G]
    let not_g_pf_2 = rec.use_hypothesis_in(&ctx2_bh, 2)?;
    let fal_w = rec.prove_not_elim_in(&ctx2_bh, g_pf_w, not_g_pf_2)?;
    let body_imp_fal = rec.prove_imp_intro(body_sc2b, fal_w)?;

    let ex_h1 = rec.use_hypothesis_in(&ctx2, 0)?;
    let fal_sc2 = ctx2
        .scoped_term(&CanonicalTerm::Falsum)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let fal_2 = rec.prove_exists_elim_in(&ctx2, ex_h1, fal_sc2, body_imp_fal)?;
    let not_ex_pf = rec.prove_not_intro_in(&ctx1, ex_y_sc1.clone(), fal_2)?;

    // 2. Witness `G` with `default_inhabitant(ty)` in `ctx1`.
    let ctx1_h = ctx1.extend_hypothesis(ex_y_sc1.clone());
    let ex_h_in = rec.use_hypothesis_in(&ctx1_h, 0)?;
    let fal_in = rec.prove_not_elim_in(&ctx1_h, ex_h_in, not_ex_pf.weaken_hypotheses(1))?;
    let def_t = default_inhabitant(ty);
    let body_def = felix_core::instantiate_canonical(&def_t, body);
    let body_def_sc = ctx1_h
        .scoped_term(&body_def)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let body_def_pf = rec.prove_ex_falso(fal_in, &body_def_sc)?;
    let imp_def = rec.prove_imp_intro(ex_y_sc1, body_def_pf)?;

    let def_sc1 = ctx1
        .scoped_term(&def_t)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx1_b = ctx1.extend_binder(ty.clone());
    let g_body_sc1b = ctx1_b
        .scoped_term(&g_body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_pf_def = rec.prove_exists_intro_in(&ctx1, def_sc1, g_body_sc1b, imp_def)?;
    let not_g_pf_1 = rec.use_hypothesis_in(&ctx1, 0)?;
    let fal_1 = rec.prove_not_elim_in(&ctx1, g_pf_def, not_g_pf_1)?;
    rec.prove_by_contradiction_in(ctx, &g_sc, fal_1)
}

/// Prove `∃x:ty. (body[x] → ∀y:ty. body[y])` in `ctx`, where `body` lives in
/// `ctx.extend_binder(ty)` (classic Drinker's Paradox, polymorphic & zero choice!).
pub(super) fn prove_drinker_forall<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ty: &CoreType,
    body: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let all_y = CanonicalTerm::Forall(ty.clone(), Arc::new(body.clone()));
    let all_y_s1 = felix_core::shift_canonical(1, 0, &all_y);
    let g_body = CanonicalTerm::Imp(Arc::new(body.clone()), Arc::new(all_y_s1.clone()));
    let g_term = CanonicalTerm::Exists(ty.clone(), Arc::new(g_body.clone()));

    let g_sc = ctx
        .scoped_term(&g_term)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let not_g_sc = ctx
        .scoped_term(&CanonicalTerm::Not(Arc::new(g_term.clone())))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx1 = ctx.extend_hypothesis(not_g_sc);

    // 1. Prove `∀y:ty. body[y]` in `ctx1`.
    let ctx1_b = ctx1.extend_binder(ty.clone());
    let body_sc1b = ctx1_b
        .scoped_term(body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let not_body_sc1b = ctx1_b
        .scoped_term(&CanonicalTerm::Not(Arc::new(body.clone())))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx1_bh = ctx1_b.extend_hypothesis(not_body_sc1b);

    // Build `body[y] → ∀z. body[z]` under `¬body[y]` in `ctx1_bh`.
    let ctx1_bh2 = ctx1_bh.extend_hypothesis(body_sc1b.clone());
    let body_pf_2 = rec.use_hypothesis_in(&ctx1_bh2, 0)?;
    let not_body_pf_2 = rec.use_hypothesis_in(&ctx1_bh2, 1)?;
    let all_y_s1_sc = ctx1_bh2
        .scoped_term(&all_y_s1)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let all_pf_2 =
        rec.prove_from_contradiction_in(&ctx1_bh2, body_pf_2, not_body_pf_2, &all_y_s1_sc)?;
    let imp_y = rec.prove_imp_intro(body_sc1b.clone(), all_pf_2)?;

    let y_sc = ctx1_bh
        .scoped_term(&CanonicalTerm::Bound(0))
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_body_in_ctx1bh = felix_core::shift_canonical(1, 1, &g_body);
    let ctx1_bh_b = ctx1_bh.extend_binder(ty.clone());
    let g_body_sc1bhb = ctx1_bh_b
        .scoped_term(&g_body_in_ctx1bh)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_pf_y = rec.prove_exists_intro_in(&ctx1_bh, y_sc, g_body_sc1bhb, imp_y)?;
    // Hyp stack in `ctx1_bh`: [0: ¬body[y], 1: ¬G]
    let not_g_pf_1bh = rec.use_hypothesis_in(&ctx1_bh, 1)?;
    let fal_y = rec.prove_not_elim_in(&ctx1_bh, g_pf_y, not_g_pf_1bh)?;
    let body_pf_1b = rec.prove_by_contradiction_in(&ctx1_b, &body_sc1b, fal_y)?;
    let all_pf_1 = rec.prove_forall_intro_in(&ctx1, ty.clone(), body_pf_1b)?;

    // 2. Witness `G` with `default_inhabitant(ty)` in `ctx1`.
    let def_t = default_inhabitant(ty);
    let body_def = felix_core::instantiate_canonical(&def_t, body);
    let body_def_sc = ctx1
        .scoped_term(&body_def)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let imp_def = rec.prove_imp_intro(body_def_sc, all_pf_1.weaken_hypotheses(1))?;

    let def_sc1 = ctx1
        .scoped_term(&def_t)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_body_sc1b = ctx1_b
        .scoped_term(&g_body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let g_pf_def = rec.prove_exists_intro_in(&ctx1, def_sc1, g_body_sc1b, imp_def)?;
    let not_g_pf_1 = rec.use_hypothesis_in(&ctx1, 0)?;
    let fal_1 = rec.prove_not_elim_in(&ctx1, g_pf_def, not_g_pf_1)?;
    rec.prove_by_contradiction_in(ctx, &g_sc, fal_1)
}
