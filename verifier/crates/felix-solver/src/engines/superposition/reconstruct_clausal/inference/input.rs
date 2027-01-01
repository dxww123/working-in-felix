//! Recover source and definitional clauses using the recorded CNF steps.

mod binary_union;
mod evaluator;
mod singleton;

use super::super::ground::{ground_lit, ground_term};
use super::super::sequent::{apply_clause_to_falsum, prove_clause_curried};
use super::super::skolem::SkolemState;
use super::super::spines::{
    extract_and_spine, resolve_input_spine_start, spine_source_of, SpineSource,
};
use super::{Step, StepProof};
use crate::engines::superposition::cnf::{CnfStep, FoolAxiomKind, InputClauseMeta, InputSource};
use crate::engines::superposition::term::{CanonEnv, FoAtom, FoLit, FoSubst, FoTerm, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use binary_union::reconstruct_derived_binary_union;
use evaluator::StepEvaluator;
use felix_core::CanonicalTerm;
use felix_kernel::{BuiltProof, ProofContext};
use singleton::reconstruct_derived_singleton;

impl<G: Clone + Ord> Step<'_, '_, G> {
    pub(super) fn dynamic_alias(self) -> StepProof<G> {
        let Self {
            rec,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        if let [lit] = g_lits {
            if lit.positive {
                if let FoAtom::Eq(l, r) = &lit.atom {
                    let u_t = env.to_canonical_term(l);
                    let v_t = env.to_canonical_term(r);
                    if u_t == v_t {
                        let u_sc = sk_ctx
                            .scoped_term(&u_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        return Ok((rec.prove_refl(&u_sc)?, 1));
                    }
                }
            }
        }
        Err(ReconstructError::CoreCheck)
    }

    pub(super) fn input(self, meta: &InputClauseMeta) -> StepProof<G> {
        let Self {
            state,
            outer_depth,
            hoisted_spines,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        // Zero-overhead alias / HoApp / βη-bridge equalities (`u = d` -> `prove_refl(u)` in 1 node,
        // or βη-convertible `u = v` -> `prove_refl(u)` + `prove_convert_in` in 2 nodes!)
        // and predicate bridges (`¬P ∨ P` where both literals expand identically -> `prove_mp`, 1 node!).
        if matches!(meta.source, InputSource::AliasDef) {
            if g_lits.len() == 1 && g_lits[0].positive {
                if let FoAtom::Eq(l, r) = &g_lits[0].atom {
                    let u_t = env.to_canonical_term(l);
                    let v_t = env.to_canonical_term(r);
                    let u_sc = sk_ctx
                        .scoped_term(&u_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let refl = rec.prove_refl(&u_sc)?;
                    if u_t == v_t {
                        return Ok((refl, 1));
                    }
                    let eq_t = env.to_canonical_atom(&g_lits[0].atom);
                    let eq_sc = sk_ctx
                        .scoped_term(&eq_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    return Ok((rec.prove_convert_in(sk_ctx, refl, &eq_sc)?, 2));
                }
            } else if g_lits.len() == 2 && g_lits[0].positive != g_lits[1].positive {
                let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_lits, _sh, rec| {
                    if g_lits[0].positive {
                        rec.prove_not_elim_in(ext, bar_lits[1].clone(), bar_lits[0].clone())
                    } else {
                        rec.prove_not_elim_in(ext, bar_lits[0].clone(), bar_lits[1].clone())
                    }
                })?;
                return Ok((pf, 4));
            }
        }
        if let InputSource::FoolAxiom(kind) = meta.source {
            match kind {
                FoolAxiomKind::TruthIsTrue => {
                    return Ok((rec.prove_truth_in(sk_ctx)?, 1));
                }
                FoolAxiomKind::FalsumIsFalse => {
                    let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |_ext, bar_lits, _sh, _rec| {
                        bar_lits.first().cloned().ok_or(ReconstructError::CoreCheck)
                    })?;
                    return Ok((pf, 2));
                }
                FoolAxiomKind::TruthNeqFalsum => {
                    let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_lits, _sh, rec| {
                        let eq_pf = bar_lits.first().cloned().ok_or(ReconstructError::CoreCheck)?;
                        let top_pf = rec.prove_truth_in(ext)?;
                        rec.prove_eq_mp(eq_pf, top_pf)
                    })?;
                    return Ok((pf, 3));
                }
            }
        }
        // Fast direct path for 1-literal forward-elimination inputs (saves 4-6 nodes/step!).
        if g_lits.len() == 1 && is_direct_input_unit_step(&meta.step, g_lits[0].positive) {
            if let Some(src) = spine_source_of(meta.source) {
                let mut trial_rec = rec.clone();
                if let Ok((src_pf, rem_step, base_d)) = resolve_input_spine_start(
                    sk_ctx,
                    src,
                    &meta.step,
                    state,
                    0,
                    hoisted_spines,
                    &mut trial_rec,
                ) {
                    if let Ok((direct_pf, d)) = reconstruct_direct_input_unit(
                        sk_ctx,
                        src_pf,
                        rem_step,
                        &g_lits[0],
                        ground_subst,
                        env,
                        state,
                        &mut trial_rec,
                    ) {
                        *rec = trial_rec;
                        return Ok((direct_pf, base_d + d));
                    }
                }
            }
        }
        let extra_d = match meta.source {
            InputSource::DerivedBinaryUnion(_) | InputSource::DerivedSingleton(_) => 24,
            src => {
                if let Some(spine_src) = spine_source_of(src) {
                    if let Some(src_map) = hoisted_spines.get(&spine_src) {
                        let (norm_tid, path, rest) = extract_and_spine(&meta.step);
                        if let Some(k) = (1..=path.len())
                            .rev()
                            .find(|&k| src_map.contains_key(&path[..k]))
                        {
                            1 + usize::from(norm_tid.is_some()) + (path.len() - k) + cnf_step_depth(rest)
                        } else {
                            cnf_step_depth(&meta.step)
                        }
                    } else {
                        cnf_step_depth(&meta.step)
                    }
                } else {
                    cnf_step_depth(&meta.step)
                }
            }
        };
        let est_d = 4 + g_lits.len() + extra_d;
        if outer_depth.saturating_add(est_d) > 1980 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        let pf = prove_clause_curried(sk_ctx, g_lits, env, rec, |ext, bar_lits, sh, rec| {
            let ext_len = ext.hypotheses().len();
            let bar_bottom_ixs: Vec<usize> = (0..g_lits.len()).map(|i| ext_len - sh + i).collect();
            reconstruct_input_refute(
                ext,
                meta.source,
                &meta.step,
                g_lits,
                bar_lits,
                &bar_bottom_ixs,
                ground_subst,
                state,
                sh,
                hoisted_spines,
                env,
                rec,
            )
        })?;
        Ok((pf, est_d))
    }
}

#[allow(clippy::too_many_arguments)]
fn reconstruct_input_refute<G: Clone + Ord>(
    ext: &ProofContext<G>,
    source: InputSource,
    step: &CnfStep,
    g_lits: &[FoLit],
    bar_lits: &[BuiltProof<G>],
    bar_bottom_ixs: &[usize],
    ground_subst: &FoSubst,
    state: &SkolemState<G>,
    sh: usize,
    hoisted_spines: &super::super::spines::HoistedSpines,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let table = env.table;
    if let CnfStep::GeneralSplitRem {
        mdv_vars,
        mdv_lits,
        parent_step,
    } = step
    {
        if g_lits.is_empty() || bar_lits.is_empty() || bar_bottom_ixs.len() != g_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let mut inner_state = state.clone();
        inner_state.ctx = ext.clone();
        inner_state.added_hyps = state.added_hyps + sh;
        let mut inner_subst = ground_subst.clone();
        let mut binder_ctxs = Vec::with_capacity(mdv_vars.len());
        for &v in mdv_vars {
            let ty = table.sort_type(v.sort()).clone();
            let lvl = inner_state.opened_binders;
            let rigid = VarId::rigid_binder(lvl as u32, v.sort());
            binder_ctxs.push((inner_state.ctx.clone(), ty.clone()));
            inner_state.ctx = inner_state.ctx.extend_binder(ty);
            inner_state.opened_binders += 1;
            inner_state.sk_level.insert(FoTerm::Var(rigid), lvl);
            inner_subst.bind(v, FoTerm::Var(rigid));
        }
        let inner_mdv_g_lits: Vec<FoLit> = mdv_lits
            .iter()
            .map(|l| ground_lit(l, &inner_subst, table))
            .collect();
        let inner_env = inner_state.canon_env(table);
        let inner_pf = prove_clause_curried(
            &inner_state.ctx,
            &inner_mdv_g_lits,
            &inner_env,
            rec,
            |leaf_ctx, mdv_bar_lits, sh_inner, rec| {
                let leaf_len = leaf_ctx.hypotheses().len();
                let mut combined_g_lits = Vec::with_capacity(g_lits.len() - 1 + inner_mdv_g_lits.len());
                let mut combined_bar_lits = Vec::with_capacity(g_lits.len() - 1 + inner_mdv_g_lits.len());
                let mut combined_bottom_ixs = Vec::with_capacity(g_lits.len() - 1 + inner_mdv_g_lits.len());
                for (gl, &bix) in g_lits[1..].iter().zip(&bar_bottom_ixs[1..]) {
                    let hyp_ix = leaf_len
                        .checked_sub(1 + bix)
                        .ok_or(ReconstructError::CoreCheck)?;
                    combined_g_lits.push(gl.clone());
                    combined_bar_lits.push(rec.use_hypothesis_in(leaf_ctx, hyp_ix)?);
                    combined_bottom_ixs.push(bix);
                }
                for (j, (gl, bp)) in inner_mdv_g_lits
                    .iter()
                    .zip(mdv_bar_lits.iter())
                    .enumerate()
                {
                    combined_g_lits.push(gl.clone());
                    combined_bar_lits.push(bp.clone());
                    combined_bottom_ixs.push(leaf_len - sh_inner + j);
                }
                reconstruct_input_refute(
                    leaf_ctx,
                    source,
                    parent_step,
                    &combined_g_lits,
                    &combined_bar_lits,
                    &combined_bottom_ixs,
                    &inner_subst,
                    &inner_state,
                    sh_inner,
                    hoisted_spines,
                    &inner_env,
                    rec,
                )
            },
        )?;
        let mut p_pf = inner_pf;
        for (outer_c, ty) in binder_ctxs.into_iter().rev() {
            p_pf = rec.prove_forall_intro_in(&outer_c, ty, p_pf)?;
        }
        return rec.prove_not_elim_in(ext, p_pf, bar_lits[0].clone());
    }

    match source {
        InputSource::Hyp(ix) | InputSource::HypConj(ix, _) => {
            let (src_pf, rem_step, _) = resolve_input_spine_start(
                ext,
                SpineSource::Hyp(ix),
                step,
                state,
                sh,
                hoisted_spines,
                rec,
            )?;
            let mut eval = StepEvaluator::new(g_lits, bar_lits, ground_subst, env, state, sh);
            eval.refute(ext, src_pf, rem_step, 0, rec)
        }
        InputSource::Premise(ix) | InputSource::PremiseConj(ix, _) => {
            let (src_pf, rem_step, _) = resolve_input_spine_start(
                ext,
                SpineSource::Premise(ix),
                step,
                state,
                sh,
                hoisted_spines,
                rec,
            )?;
            let mut eval = StepEvaluator::new(g_lits, bar_lits, ground_subst, env, state, sh);
            eval.refute(ext, src_pf, rem_step, 0, rec)
        }
        InputSource::TseitinPos(_) => {
            // `g_lits[0]` is `¬def(t̄)`, so `bar_lits[0]` IS DIRECTLY `rhs(t̄)` (ZERO DNE!).
            if g_lits.is_empty() || bar_lits.is_empty() {
                return Err(ReconstructError::CoreCheck);
            }
            let mut eval = StepEvaluator::new(
                &g_lits[1..],
                &bar_lits[1..],
                ground_subst,
                env,
                state,
                sh,
            );
            eval.refute(ext, bar_lits[0].clone(), step, 0, rec)
        }
        InputSource::TseitinNeg(_) => {
            // `g_lits[0]` is `+def(t̄)`, so `bar_lits[0]` is `¬rhs(t̄)`.
            if g_lits.is_empty() || bar_lits.is_empty() {
                return Err(ReconstructError::CoreCheck);
            }
            let rhs_t = env.to_canonical_atom(&g_lits[0].atom);
            let mut eval = StepEvaluator::new(
                &g_lits[1..],
                &bar_lits[1..],
                ground_subst,
                env,
                state,
                sh,
            );
            let rhs_pf = eval.prove(ext, &rhs_t, step, 0, rec)?;
            rec.prove_not_elim_in(ext, rhs_pf, bar_lits[0].clone())
        }
        InputSource::BetaBridgePos(_) => {
            // `g_lits[0]` is `¬((λx. Φ) @ a)`, so `bar_lits[0]` is `(λx. Φ) @ a`.
            // One native kernel β-conversion turns it into `Φ[x := a]`!
            if g_lits.is_empty() || bar_lits.is_empty() {
                return Err(ReconstructError::CoreCheck);
            }
            let app_t = env.to_canonical_atom(&g_lits[0].atom);
            let CanonicalTerm::App(fun_t, arg_t) = &app_t else {
                return Err(ReconstructError::CoreCheck);
            };
            let CanonicalTerm::Lam(_, lam_body) = fun_t.as_ref() else {
                return Err(ReconstructError::CoreCheck);
            };
            let beta_t = felix_core::instantiate_canonical(arg_t, lam_body);
            let beta_sc = ext
                .scoped_term(&beta_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let reduced_pf = rec.prove_convert_in(ext, bar_lits[0].clone(), &beta_sc)?;
            let mut eval = StepEvaluator::new(
                &g_lits[1..],
                &bar_lits[1..],
                ground_subst,
                env,
                state,
                sh,
            );
            eval.refute(ext, reduced_pf, step, 0, rec)
        }
        InputSource::BetaBridgeNeg(_) => {
            // `g_lits[0]` is `+((λx. Φ) @ a)`, so `bar_lits[0]` is `¬((λx. Φ) @ a)`.
            if g_lits.is_empty() || bar_lits.is_empty() {
                return Err(ReconstructError::CoreCheck);
            }
            let app_t = env.to_canonical_atom(&g_lits[0].atom);
            let CanonicalTerm::App(fun_t, arg_t) = &app_t else {
                return Err(ReconstructError::CoreCheck);
            };
            let CanonicalTerm::Lam(_, lam_body) = fun_t.as_ref() else {
                return Err(ReconstructError::CoreCheck);
            };
            let beta_t = felix_core::instantiate_canonical(arg_t, lam_body);
            let mut eval = StepEvaluator::new(
                &g_lits[1..],
                &bar_lits[1..],
                ground_subst,
                env,
                state,
                sh,
            );
            let reduced_pf = eval.prove(ext, &beta_t, step, 0, rec)?;
            let app_sc = ext
                .scoped_term(&app_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let app_pf = rec.prove_convert_in(ext, reduced_pf, &app_sc)?;
            rec.prove_not_elim_in(ext, app_pf, bar_lits[0].clone())
        }
        InputSource::GeneralSplitComp => {
            let CnfStep::GeneralSplitComp { mdv_vars } = step else {
                return Err(ReconstructError::CoreCheck);
            };
            if g_lits.len() < 2 || bar_lits.len() != g_lits.len() {
                return Err(ReconstructError::CoreCheck);
            }
            let mut pf = if g_lits[0].positive {
                // Horn-preserving negated split (`+Q_split ∨ mdv_lits`, `Q_split := ¬Φ`):
                // `bar_lits[0]` proves `¬¬Φ`, so one DNE recovers `Φ = ∀V_mdv. enc(mdv_lits)`.
                let CanonicalTerm::Not(inner_not) = bar_lits[0].statement().term() else {
                    return Err(ReconstructError::CoreCheck);
                };
                let CanonicalTerm::Not(phi) = inner_not.as_ref() else {
                    return Err(ReconstructError::CoreCheck);
                };
                let phi_sc = ext
                    .scoped_term(phi)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_dne_in(ext, phi_sc, bar_lits[0].clone())?
            } else {
                bar_lits[0].clone()
            };
            for &v in mdv_vars {
                let g = ground_term(&FoTerm::Var(v), ground_subst, table);
                let w = env.to_canonical_term(&g);
                let w_sc = ext
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                pf = rec.prove_forall_elim(pf, w_sc)?;
            }
            apply_clause_to_falsum(ext, pf, &g_lits[1..], bar_lits[1..].to_vec(), rec)
        }
        InputSource::AliasDef | InputSource::FoolAxiom(_) => Err(ReconstructError::CoreCheck),
        InputSource::DerivedBinaryUnion(spec) => {
            reconstruct_derived_binary_union(ext, bar_lits, spec, ground_subst, env, rec)
        }
        InputSource::DerivedSingleton(spec) => {
            reconstruct_derived_singleton(ext, bar_lits, spec, ground_subst, env, rec)
        }
    }
}

/// Conservative upper bound on the proof depth produced by `StepEvaluator` for `step`.
fn cnf_step_depth(step: &CnfStep) -> usize {
    match step {
        CnfStep::Leaf => 5,
        CnfStep::Not(s)
        | CnfStep::AndRefuteLeft(s)
        | CnfStep::AndRefuteRight(s)
        | CnfStep::OrProveLeft(s)
        | CnfStep::OrProveRight(s)
        | CnfStep::ImpProveByProveConcl(s)
        | CnfStep::ForallRefute { inner: s, .. }
        | CnfStep::ForallRefuteTerm { inner: s, .. }
        | CnfStep::ExistsProve { inner: s, .. } => 2 + cnf_step_depth(s),
        CnfStep::ImpProveByRefuteAnt(s)
        | CnfStep::ExistsRefuteSkolem { inner: s, .. }
        | CnfStep::ForallProveSkolem { inner: s, .. } => 3 + cnf_step_depth(s),
        CnfStep::AndProve(a, b) => 3 + cnf_step_depth(a).max(cnf_step_depth(b)),
        // `ImpRefute` / `IffRefute*` feed the proof of `a` into `refute(b)` sequentially.
        CnfStep::ImpRefute(a, b) | CnfStep::IffRefuteFwd(a, b) => {
            3 + cnf_step_depth(a) + cnf_step_depth(b)
        }
        CnfStep::IffRefuteBwd(a, b) => 4 + cnf_step_depth(a) + cnf_step_depth(b),
        CnfStep::OrRefute(a, b) => 4 + cnf_step_depth(a).max(cnf_step_depth(b)),
        CnfStep::IffProve { fwd, bwd } => 6 + cnf_step_depth(fwd).max(cnf_step_depth(bwd)),
        CnfStep::BetaEtaConvert { inner, .. } => 1 + cnf_step_depth(inner),
        CnfStep::LambdaDefUnpack { vars, inner, .. } => {
            3 * vars.len() + 4 + cnf_step_depth(inner)
        }
        CnfStep::GeneralSplitComp { mdv_vars } => mdv_vars.len() + 6,
        CnfStep::GeneralSplitRem {
            mdv_vars,
            mdv_lits,
            parent_step,
        } => mdv_vars.len() + mdv_lits.len() + 5 + cnf_step_depth(parent_step),
    }
}

/// Fast pure check whether a 1-literal `Input` `CnfStep` is a direct forward elimination chain
/// (`ForallRefute` / `AndRefuteLeft` / `AndRefuteRight` / `ExistsRefuteSkolem` -> `Leaf` or `Not(Leaf)`).
fn is_direct_input_unit_step(step: &CnfStep, positive: bool) -> bool {
    match step {
        CnfStep::BetaEtaConvert { inner, .. }
        | CnfStep::ForallRefute { inner, .. }
        | CnfStep::ForallRefuteTerm { inner, .. }
        | CnfStep::AndRefuteLeft(inner)
        | CnfStep::AndRefuteRight(inner)
        | CnfStep::ExistsRefuteSkolem { inner, .. } => is_direct_input_unit_step(inner, positive),
        CnfStep::Leaf => positive,
        CnfStep::Not(inner) => !positive && matches!(inner.as_ref(), CnfStep::Leaf),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn reconstruct_direct_input_unit<G: Clone + Ord>(
    sk_ctx: &ProofContext<G>,
    mut cur_pf: BuiltProof<G>,
    mut step: &CnfStep,
    expected_lit: &FoLit,
    ground_subst: &FoSubst,
    env: &CanonEnv<'_, G>,
    state: &SkolemState<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let mut depth = 1usize;
    loop {
        match step {
            CnfStep::BetaEtaConvert { target_id, inner } => {
                let target = env.table.norm_target(*target_id);
                let shifted = if env.opened_binders == 0 {
                    target.clone()
                } else {
                    felix_core::shift_canonical(env.opened_binders, 0, target)
                };
                let target_sc = sk_ctx
                    .scoped_term(&shifted)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                cur_pf = rec.prove_convert_in(sk_ctx, cur_pf, &target_sc)?;
                depth += 1;
                step = inner;
            }
            CnfStep::ForallRefute { var, inner } => {
                let g = ground_term(&FoTerm::Var(*var), ground_subst, env.table);
                let w = env.to_canonical_term(&g);
                let w_sc = sk_ctx
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                cur_pf = rec.prove_forall_elim(cur_pf, w_sc)?;
                depth += 1;
                step = inner;
            }
            CnfStep::ForallRefuteTerm { term, inner } => {
                let g = ground_term(term, ground_subst, env.table);
                let w = env.to_canonical_term(&g);
                let w_sc = sk_ctx
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                cur_pf = rec.prove_forall_elim(cur_pf, w_sc)?;
                depth += 1;
                step = inner;
            }
            CnfStep::AndRefuteLeft(inner) => {
                cur_pf = rec.prove_and_left(cur_pf)?;
                depth += 1;
                step = inner;
            }
            CnfStep::AndRefuteRight(inner) => {
                cur_pf = rec.prove_and_right(cur_pf)?;
                depth += 1;
                step = inner;
            }
            CnfStep::ExistsRefuteSkolem {
                sk_sym,
                args,
                inner,
            } => {
                let g_args: Vec<FoTerm> = args
                    .iter()
                    .map(|a| ground_term(a, ground_subst, env.table))
                    .collect();
                let sk_term = FoTerm::app(*sk_sym, g_args);
                let &hyp_level = state
                    .sk_drinker_hyp
                    .get(&sk_term)
                    .ok_or(ReconstructError::CoreCheck)?;
                let drinker_pf =
                    rec.use_hypothesis_in(sk_ctx, state.hyp_ix_from_level(hyp_level, 0))?;
                cur_pf = rec.prove_imp_elim(drinker_pf, cur_pf)?;
                depth += 1;
                step = inner;
            }
            CnfStep::Leaf | CnfStep::Not(_) => {
                let expected = env.to_canonical_lit(expected_lit);
                if *cur_pf.statement().term() == expected {
                    return Ok((cur_pf, depth));
                }
                if expected_lit.positive {
                    if let CanonicalTerm::Eq(ty, l, r) = cur_pf.statement().term() {
                        if CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone()) == expected {
                            let sym = rec.prove_symm_in(sk_ctx, cur_pf)?;
                            return Ok((sym, depth + 2));
                        }
                    }
                }
                return Err(ReconstructError::CoreCheck);
            }
            _ => return Err(ReconstructError::CoreCheck),
        }
    }
}
