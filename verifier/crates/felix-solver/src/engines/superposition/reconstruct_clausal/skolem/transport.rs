//! Move witness hypotheses and disequalities between equal argument tuples.

use crate::engines::superposition::term::ProtoTerm;
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Build the equality conjunction `a_0 = b_0 ∧ ... ∧ a_{r-1} = b_{r-1}` for two
/// equal-length argument lists of types `arg_tys` (for `r == 0`, returns `Truth`).
pub(super) fn args_eq_conj<G: Clone>(
    lhs: &[CanonicalTerm<G>],
    rhs: &[CanonicalTerm<G>],
    arg_tys: &[CoreType],
) -> CanonicalTerm<G> {
    if lhs.is_empty() {
        return CanonicalTerm::Truth;
    }
    let last = lhs.len() - 1;
    let mut acc = CanonicalTerm::Eq(
        arg_tys[last].clone(),
        Arc::new(lhs[last].clone()),
        Arc::new(rhs[last].clone()),
    );
    for i in (0..last).rev() {
        let eq = CanonicalTerm::Eq(
            arg_tys[i].clone(),
            Arc::new(lhs[i].clone()),
            Arc::new(rhs[i].clone()),
        );
        acc = CanonicalTerm::And(Arc::new(eq), Arc::new(acc));
    }
    acc
}

/// Extract individual equality proofs `[pf(a_0 = b_0), ..., pf(a_{r-1} = b_{r-1})]` from
/// `conj_pf : a_0 = b_0 ∧ ... ∧ a_{r-1} = b_{r-1}`.
pub(super) fn split_args_eq_conj<G: Clone + Ord>(
    mut conj_pf: BuiltProof<G>,
    count: usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<Vec<BuiltProof<G>>, ReconstructError> {
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..(count - 1) {
        let l = rec.prove_and_left(conj_pf.clone())?;
        conj_pf = rec.prove_and_right(conj_pf)?;
        out.push(l);
    }
    out.push(conj_pf);
    Ok(out)
}

/// Transport a Drinker hypothesis `D(peer_args, u)` into `D(cur_args, u)` using
/// pairwise equalities `peer_args[i] = cur_args[i]` (`args_eq_pfs`).
#[allow(clippy::too_many_arguments)]
pub(super) fn transport_drinker_hyp<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut hyp_pf: BuiltProof<G>,
    sk_ty: &CoreType,
    is_pos_exists: bool,
    body_template: &ProtoTerm<G>,
    peer_args: &[CanonicalTerm<G>],
    cur_args: &[CanonicalTerm<G>],
    u_term: &CanonicalTerm<G>,
    ambient_shift: usize,
    args_eq_pfs: &[BuiltProof<G>],
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let mut running_args = peer_args.to_vec();
    for (i, eq_pf) in args_eq_pfs.iter().enumerate() {
        if running_args[i] == cur_args[i] {
            continue;
        }
        let mut params_with_hole: Vec<CanonicalTerm<G>> = running_args
            .iter()
            .enumerate()
            .map(|(j, a)| {
                if j == i {
                    CanonicalTerm::Bound(0)
                } else {
                    felix_core::shift_canonical(1, 0, a)
                }
            })
            .collect();
        let body_under_y_z = body_template.instantiate(&params_with_hole, ambient_shift + 1, 1);
        let u_s1 = felix_core::shift_canonical(1, 0, u_term);
        let body_at_u_z = felix_core::instantiate_canonical(&u_s1, &body_under_y_z);
        let pred_body = if is_pos_exists {
            let ex_y = CanonicalTerm::Exists(sk_ty.clone(), Arc::new(body_under_y_z));
            CanonicalTerm::Imp(Arc::new(ex_y), Arc::new(body_at_u_z))
        } else {
            let all_y = CanonicalTerm::Forall(sk_ty.clone(), Arc::new(body_under_y_z));
            CanonicalTerm::Imp(Arc::new(body_at_u_z), Arc::new(all_y))
        };

        running_args[i] = cur_args[i].clone();
        let body_next_y = body_template.instantiate(&running_args, ambient_shift, 1);
        let body_next_u = felix_core::instantiate_canonical(u_term, &body_next_y);
        let target_prop = if is_pos_exists {
            let ex_y = CanonicalTerm::Exists(sk_ty.clone(), Arc::new(body_next_y));
            CanonicalTerm::Imp(Arc::new(ex_y), Arc::new(body_next_u))
        } else {
            let all_y = CanonicalTerm::Forall(sk_ty.clone(), Arc::new(body_next_y));
            CanonicalTerm::Imp(Arc::new(body_next_u), Arc::new(all_y))
        };
        let _ = &mut params_with_hole;
        hyp_pf = rec.prove_subst_eq_in(ctx, hyp_pf, eq_pf.clone(), &pred_body, &target_prop)?;
    }
    Ok(hyp_pf)
}

/// Try to prove `peer_args_c[i] == cur_args_c[i]` for every argument using reflexivity and
/// bounded congruence closure inside `ctx`.
pub(super) fn try_prove_args_eq_direct<G: Clone + Ord>(
    state: &super::SkolemState<G>,
    peer_args_c: &[CanonicalTerm<G>],
    cur_args_c: &[CanonicalTerm<G>],
    arg_tys: &[CoreType],
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<Vec<BuiltProof<G>>> {
    let ctx = &state.ctx;
    let mut trial_rec = rec.clone();
    let all_premises = trial_rec.premises();
    // When `state.ctx` alone already equates all argument pairs, skip scanning imported
    // premises so large premise sets never exhaust the CC work cap on deep Skolem terms.
    let ctx_only = peer_args_c != cur_args_c
        && super::congruence::pure_cc_equates_args(ctx, &[], peer_args_c, cur_args_c);
    let cc_premises = if ctx_only { &[][..] } else { all_premises };
    let cc_max_work = if ctx_only { 4096 } else { 2048 };
    let mut direct_eqs = Vec::with_capacity(cur_args_c.len());
    for ((pa, ca), ty) in peer_args_c.iter().zip(cur_args_c.iter()).zip(arg_tys.iter()) {
        if pa == ca {
            let sc = ctx.scoped_term(pa).ok()?;
            let pf = trial_rec.prove_refl(&sc).ok()?;
            direct_eqs.push(pf);
        } else {
            let eq_t = CanonicalTerm::Eq(ty.clone(), Arc::new(pa.clone()), Arc::new(ca.clone()));
            let eq_sc = ctx.scoped_term(&eq_t).ok()?;
            // Arguments may differ by definitional conversion after a higher-order
            // rewrite. Preflight the exact conversion before committing a proof node.
            let refl = CanonicalTerm::Eq(ty.clone(), Arc::new(pa.clone()), Arc::new(pa.clone()));
            let refl_sc = ctx.scoped_term(&refl).ok()?;
            if matches!(
                felix_kernel::convertible_checked(
                    ctx.global_typing(),
                    felix_kernel::PRODUCTION_CONVERSION_OPERATION_LIMIT,
                    &refl_sc,
                    &eq_sc,
                )
                .into_result(),
                Ok(felix_kernel::ConversionDecision::Convertible)
            ) {
                let pf = trial_rec.prove_refl(&ctx.scoped_term(pa).ok()?).ok()?;
                direct_eqs.push(trial_rec.prove_convert_in(ctx, pf, &eq_sc).ok()?);
                continue;
            }
            let bounds = crate::SolverBudget {
                max_work: cc_max_work,
                max_clauses: 256,
                max_proof_nodes: trial_rec.remaining_nodes(),
            };
            let mut no_extras =
                |_: usize, _: &ProofContext<G>, _: &mut ProofReconstructor<'_, G>| {
                    Err(ReconstructError::CoreCheck)
                };
            let proof = state
                .work
                .congruence(bounds, |budget| {
                    crate::engines::congruence::solve_with_lazy_extras(
                        ctx,
                        &eq_sc,
                        cc_premises,
                        &[],
                        &mut no_extras,
                        budget,
                        &mut trial_rec,
                    )
                })
                .ok()?;
            direct_eqs.push(proof);
        }
    }
    *rec = trial_rec;
    Some(direct_eqs)
}

/// Given `eq_pfs[i] : peer_args[i] = cur_args[i]` and `neq_pf : ¬(lhs == rhs)` where
/// `(lhs, rhs)` is either `(peer_args, other_args)` (`peer_is_lhs = true`) or
/// `(other_args, peer_args)` (`peer_is_lhs = false`), prove `¬(other_args == cur_args)` in `ctx`.
#[allow(clippy::too_many_arguments)]
pub(super) fn derive_neq_by_trans_in<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    other_args: &[CanonicalTerm<G>],
    cur_args: &[CanonicalTerm<G>],
    arg_tys: &[CoreType],
    eq_pfs: &[BuiltProof<G>],
    neq_pf: BuiltProof<G>,
    peer_is_lhs: bool,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let oc_t = args_eq_conj(other_args, cur_args, arg_tys);
    let oc_sc = ctx
        .scoped_term(&oc_t)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ext = ctx.extend_hypothesis(oc_sc.clone());
    let oc_hyp = rec.use_hypothesis_in(&ext, 0)?;
    let oc_pfs = split_args_eq_conj(oc_hyp, cur_args.len(), rec)?;
    let mut bridged = Vec::with_capacity(cur_args.len());
    for (oc_pf, eq_pf) in oc_pfs.into_iter().zip(eq_pfs.iter()) {
        let eq_sh = eq_pf.weaken_hypotheses(1);
        let pair_eq = if peer_is_lhs {
            // Want `peer = other` from `peer = cur` (`eq_sh`) and `other = cur` (`oc_pf`).
            let cur_eq_other = rec.prove_symm_in(&ext, oc_pf)?;
            rec.prove_trans_in(&ext, eq_sh, cur_eq_other)?
        } else {
            // Want `other = peer` from `other = cur` (`oc_pf`) and `peer = cur` (`eq_sh`).
            let cur_eq_peer = rec.prove_symm_in(&ext, eq_sh)?;
            rec.prove_trans_in(&ext, oc_pf, cur_eq_peer)?
        };
        bridged.push(pair_eq);
    }
    let mut conj_pf = bridged.pop().ok_or(ReconstructError::CoreCheck)?;
    while let Some(prev) = bridged.pop() {
        conj_pf = rec.prove_and_intro(prev, conj_pf)?;
    }
    let fal = rec.prove_not_elim_in(&ext, conj_pf, neq_pf.weaken_hypotheses(1))?;
    rec.prove_not_intro_in(ctx, oc_sc, fal)
}

#[cfg(test)]
mod tests;
