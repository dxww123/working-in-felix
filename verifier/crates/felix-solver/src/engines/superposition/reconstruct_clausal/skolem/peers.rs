//! Reuse witnesses or split on argument equality within a Skolem rewrite component.

use super::super::dag::GroundDagNode;
use super::drinker::{prove_drinker_exists, prove_drinker_forall};
use super::hoist::{HoistedPeer, ReadyEqualities};
use super::transport::{
    args_eq_conj, derive_neq_by_trans_in, split_args_eq_conj, transport_drinker_hyp,
    try_prove_args_eq_direct,
};
use super::{open_skolems_and_reconstruct, SkolemBranchCtx, SkolemState};
use crate::engines::superposition::calculus::ClauseArena;
use crate::engines::superposition::term::{FoTerm, ProtoTerm, SymTable};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::BuiltProof;
use std::collections::BTreeMap;

/// Reuse `peer`'s binder for `sk_term` inside `work_state` using `eq_pfs : peer_args == cur_args`,
/// transporting any `sk_neq_hyp` entries for remaining `peers[peer_pos + 1..]` with distinct
/// binders so every peer in the same rewrite component remains accounted for!
#[allow(clippy::too_many_arguments)]
fn reuse_peer_and_reconstruct<G: Clone + Ord>(
    idx: usize,
    sk_term: &FoTerm,
    sk_ty: &CoreType,
    param_tys: &[CoreType],
    is_pos_exists: bool,
    body_template: &ProtoTerm<G>,
    peer: &FoTerm,
    peer_args_c: &[CanonicalTerm<G>],
    cur_args_c: &[CanonicalTerm<G>],
    remaining_peers: &[FoTerm],
    eq_pfs: &[BuiltProof<G>],
    existing_eq_conj_lvl: Option<usize>,
    sorted_skolems: &[FoTerm],
    peers_by_skolem: &BTreeMap<FoTerm, Vec<FoTerm>>,
    splits_left: usize,
    work_state: &SkolemState<G>,
    topo: &[GroundDagNode],
    ready_at: &[usize],
    branch_ctx: &SkolemBranchCtx<'_>,
    arena: &ClauseArena,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let peer_drinker_level = work_state.sk_drinker_hyp[peer];
    let peer_drinker_pf = rec.use_hypothesis_in(
        &work_state.ctx,
        work_state.hyp_ix_from_level(peer_drinker_level, 0),
    )?;
    let peer_binder_level = work_state.sk_level[peer];
    let u_idx = work_state
        .opened_binders
        .checked_sub(1 + peer_binder_level)
        .ok_or(ReconstructError::CoreCheck)?;
    let u_term = CanonicalTerm::Bound(u_idx);
    let cur_drinker_pf = transport_drinker_hyp(
        &work_state.ctx,
        peer_drinker_pf,
        sk_ty,
        is_pos_exists,
        body_template,
        peer_args_c,
        cur_args_c,
        &u_term,
        work_state.opened_binders,
        eq_pfs,
        rec,
    )?;

    let mut st = work_state.clone();
    let mut local_cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> = Vec::new();
    let cur_drinker_sc = cur_drinker_pf.statement().clone();
    st.ctx = st.ctx.extend_hypothesis(cur_drinker_sc.clone());
    let drinker_lvl = st.added_hyps;
    st.added_hyps += 1;
    st.sk_level.insert(sk_term.clone(), peer_binder_level);
    st.sk_drinker_hyp.insert(sk_term.clone(), drinker_lvl);
    local_cuts.push((cur_drinker_sc, cur_drinker_pf));

    // Record `args(peer) == args(sk_term)` ONLY when some later Skolem has `>= 2` peers
    // including BOTH `peer` and `sk_term` (a peer triangle where distinct-binder dedup can
    // fire). Chains/trees emit ZERO `sk_eq_conj_hyp` cuts, keeping `state.ctx` lean for CC.
    let mut eq_shift = 1usize;
    let needed_as_later_peer = sorted_skolems[idx + 1..].iter().any(|later| {
        peers_by_skolem
            .get(later)
            .is_some_and(|ps| ps.len() >= 2 && ps.contains(sk_term) && ps.contains(peer))
    });
    if let Some(lvl) = existing_eq_conj_lvl {
        if needed_as_later_peer {
            st.sk_eq_conj_hyp.insert(sk_term.clone(), (peer.clone(), lvl));
        }
    } else if needed_as_later_peer && !eq_pfs.is_empty() {
        let mut shifted: Vec<BuiltProof<G>> = eq_pfs
            .iter()
            .map(|p| p.weaken_hypotheses(eq_shift))
            .collect();
        if let Some(mut conj_pf) = shifted.pop() {
            while let Some(prev) = shifted.pop() {
                conj_pf = rec.prove_and_intro(prev, conj_pf)?;
            }
            let conj_sc = conj_pf.statement().clone();
            st.ctx = st.ctx.extend_hypothesis(conj_sc.clone());
            let conj_lvl = st.added_hyps;
            st.added_hyps += 1;
            eq_shift += 1;
            st.sk_eq_conj_hyp
                .insert(sk_term.clone(), (peer.clone(), conj_lvl));
            local_cuts.push((conj_sc, conj_pf));
        }
    }

    // Propagate `¬(other_args == cur_args)` for any remaining peer with a different binder.
    let env = work_state.canon_env(table);
    for other in remaining_peers {
        let Some(&other_binder) = st.sk_level.get(other) else {
            continue;
        };
        if other_binder == peer_binder_level {
            continue;
        }
        let (neq_lvl, peer_is_lhs) =
            if let Some(&lvl) = st.sk_neq_hyp.get(&(peer.clone(), other.clone())) {
                (lvl, true)
            } else if let Some(&lvl) = st.sk_neq_hyp.get(&(other.clone(), peer.clone())) {
                (lvl, false)
            } else {
                continue;
            };
        let FoTerm::App(_, other_args_fo) = other else {
            continue;
        };
        let other_args_c: Vec<CanonicalTerm<G>> = other_args_fo
            .iter()
            .map(|a| env.to_canonical_term(a))
            .collect();
        let shifted_eqs: Vec<BuiltProof<G>> = eq_pfs
            .iter()
            .map(|p| p.weaken_hypotheses(eq_shift))
            .collect();
        let neq_pf = rec.use_hypothesis_in(&st.ctx, st.hyp_ix_from_level(neq_lvl, 0))?;
        let transported_neq = derive_neq_by_trans_in(
            &st.ctx,
            &other_args_c,
            cur_args_c,
            param_tys,
            &shifted_eqs,
            neq_pf,
            peer_is_lhs,
            rec,
        )?;
        let transported_sc = transported_neq.statement().clone();
        st.ctx = st.ctx.extend_hypothesis(transported_sc.clone());
        let new_lvl = st.added_hyps;
        st.added_hyps += 1;
        eq_shift += 1;
        st.sk_neq_hyp
            .insert((other.clone(), sk_term.clone()), new_lvl);
        local_cuts.push((transported_sc, transported_neq));
    }

    let (mut cur_pf, sub_depth) = open_skolems_and_reconstruct(
        idx + 1,
        sorted_skolems,
        peers_by_skolem,
        splits_left,
        &st,
        topo,
        ready_at,
        branch_ctx,
        arena,
        table,
        rec,
    )?;
    let cut_d = local_cuts.len() * 2;
    for (stmt, pf_k) in local_cuts.into_iter().rev() {
        let imp = rec.prove_imp_intro(stmt, cur_pf)?;
        cur_pf = rec.prove_imp_elim(imp, pf_k)?;
    }
    Ok((cur_pf, sub_depth + cut_d))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn open_one_skolem_with_peers<G: Clone + Ord>(
    idx: usize,
    sk_term: &FoTerm,
    sk_ty: &CoreType,
    param_tys: &[CoreType],
    is_pos_exists: bool,
    body_template: &ProtoTerm<G>,
    sk_args: &[FoTerm],
    peers: &[FoTerm],
    peer_pos: usize,
    sorted_skolems: &[FoTerm],
    peers_by_skolem: &BTreeMap<FoTerm, Vec<FoTerm>>,
    splits_left: usize,
    state: &SkolemState<G>,
    topo: &[GroundDagNode],
    ready_at: &[usize],
    branch_ctx: &SkolemBranchCtx<'_>,
    arena: &ClauseArena,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    if peer_pos < peers.len() {
        let peer = &peers[peer_pos];
        let FoTerm::App(_, peer_args_fo) = peer else {
            return Err(ReconstructError::CoreCheck);
        };
        let env = state.canon_env(table);
        let peer_args_c: Vec<CanonicalTerm<G>> = peer_args_fo
            .iter()
            .map(|a| env.to_canonical_term(a))
            .collect();
        let cur_args_c: Vec<CanonicalTerm<G>> =
            sk_args.iter().map(|a| env.to_canonical_term(a)).collect();

        // Distinct-binder deduplication: if `peer` reused an earlier canonical representative
        // `rep` (`args(rep) == args(peer)`) and `sk_term` ALREADY branched `≠` against `rep`
        // (in either orientation in `sk_neq_hyp`), derive `¬(args(sk_term) == args(peer))`
        // directly by transitivity with ZERO case split!
        if let Some((rep, rep_eq_lvl)) = state.sk_eq_conj_hyp.get(peer) {
            let rep_neq_info = if let Some(&lvl) =
                state.sk_neq_hyp.get(&(rep.clone(), sk_term.clone()))
            {
                Some((lvl, true))
            } else {
                state
                    .sk_neq_hyp
                    .get(&(sk_term.clone(), rep.clone()))
                    .map(|&lvl| (lvl, false))
            };
            if let Some((rep_neq_lvl, rep_is_lhs)) = rep_neq_info {
                let rep_eq_conj_pf = rec.use_hypothesis_in(
                    &state.ctx,
                    state.hyp_ix_from_level(*rep_eq_lvl, 0),
                )?;
                let rep_eq_pfs = split_args_eq_conj(rep_eq_conj_pf, cur_args_c.len(), rec)?;
                let rep_neq_pf = rec.use_hypothesis_in(
                    &state.ctx,
                    state.hyp_ix_from_level(rep_neq_lvl, 0),
                )?;
                let transported_neq = derive_neq_by_trans_in(
                    &state.ctx,
                    &cur_args_c,
                    &peer_args_c,
                    param_tys,
                    &rep_eq_pfs,
                    rep_neq_pf,
                    rep_is_lhs,
                    rec,
                )?;
                let transported_sc = transported_neq.statement().clone();
                let mut st_skip = state.clone();
                st_skip.ctx = state.ctx.extend_hypothesis(transported_sc.clone());
                let new_lvl = st_skip.added_hyps;
                st_skip.added_hyps += 1;
                st_skip
                    .sk_neq_hyp
                    .insert((sk_term.clone(), peer.clone()), new_lvl);
                let (fal, sub_depth) = open_one_skolem_with_peers(
                    idx,
                    sk_term,
                    sk_ty,
                    param_tys,
                    is_pos_exists,
                    body_template,
                    sk_args,
                    peers,
                    peer_pos + 1,
                    sorted_skolems,
                    peers_by_skolem,
                    splits_left,
                    &st_skip,
                    topo,
                    ready_at,
                    branch_ctx,
                    arena,
                    table,
                    rec,
                )?;
                let imp = rec.prove_imp_intro(transported_sc, fal)?;
                return Ok((rec.prove_imp_elim(imp, transported_neq)?, sub_depth + 2));
            }
        }

        // Zero-split shortcut #1: if `peer_args == cur_args` is directly provable in
        // `state.ctx` by reflexivity or congruence closure (the overwhelmingly common
        // case when unit equalities rewrote inside a Skolem term!), reuse `peer`'s
        // binder directly with ZERO case splitting (`1` branch instead of `2^k`!).
        if let Some(eq_pfs) =
            try_prove_args_eq_direct(state, &peer_args_c, &cur_args_c, param_tys, rec)
        {
            return reuse_peer_and_reconstruct(
                idx,
                sk_term,
                sk_ty,
                param_tys,
                is_pos_exists,
                body_template,
                peer,
                &peer_args_c,
                &cur_args_c,
                &peers[peer_pos + 1..],
                &eq_pfs,
                None,
                sorted_skolems,
                peers_by_skolem,
                splits_left,
                state,
                topo,
                ready_at,
                branch_ctx,
                arena,
                table,
                rec,
            );
        }

        // Before splitting again, try the equalities justified by the current witnesses.
        let ready = ReadyEqualities {
            idx,
            state,
            topo,
            ready_at,
            base_outer_depth: branch_ctx.base_outer_depth,
            avatar_assumes: branch_ctx.avatar_assumes,
            avatar_comp_assumes: branch_ctx.avatar_comp_assumes,
            arena,
            table,
        };
        if let Some(HoistedPeer {
            hoisted_state,
            hoisted_cuts,
            eq_pfs,
        }) = ready.match_peer(&env, &peer_args_c, &cur_args_c, param_tys, rec)
        {
            let (mut cur_pf, sub_depth) = reuse_peer_and_reconstruct(
                idx,
                sk_term,
                sk_ty,
                param_tys,
                is_pos_exists,
                body_template,
                peer,
                &peer_args_c,
                &cur_args_c,
                &peers[peer_pos + 1..],
                &eq_pfs,
                None,
                sorted_skolems,
                peers_by_skolem,
                splits_left,
                &hoisted_state,
                topo,
                ready_at,
                branch_ctx,
                arena,
                table,
                rec,
            )?;
            let cut_d = hoisted_cuts.len() * 2;
            for (stmt, pf_k) in hoisted_cuts.into_iter().rev() {
                let imp = rec.prove_imp_intro(stmt, cur_pf)?;
                cur_pf = rec.prove_imp_elim(imp, pf_k)?;
            }
            return Ok((cur_pf, sub_depth + cut_d));
        }

        if splits_left == 0 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }

        let eq_conj_t = args_eq_conj(&peer_args_c, &cur_args_c, param_tys);
        let eq_conj_sc = state
            .ctx
            .scoped_term(&eq_conj_t)
            .map_err(|_| ReconstructError::CoreCheck)?;

        // Branch 1: assume `peer_args == cur_args`. Reuse `peer`'s binder for `sk_term`!
        let ext_eq = state.ctx.extend_hypothesis(eq_conj_sc.clone());
        let eq_conj_pf = rec.use_hypothesis_in(&ext_eq, 0)?;
        let eq_pfs = split_args_eq_conj(eq_conj_pf, cur_args_c.len(), rec)?;
        let st_eq_base = SkolemState {
            work: state.work.clone(),
            ctx: ext_eq,
            opened_binders: state.opened_binders,
            added_hyps: state.added_hyps + 1,
            sk_level: state.sk_level.clone(),
            sk_drinker_hyp: state.sk_drinker_hyp.clone(),
            sk_neq_hyp: state.sk_neq_hyp.clone(),
            sk_eq_conj_hyp: state.sk_eq_conj_hyp.clone(),
            hoisted_lemmas: state.hoisted_lemmas.clone(),
            hoisted_lifts: state.hoisted_lifts.clone(),
            lift_guard_assumes: state.lift_guard_assumes.clone(),
            flipped_diseq_lemmas: state.flipped_diseq_lemmas.clone(),
        };
        let (fal_eq, d_eq) = reuse_peer_and_reconstruct(
            idx,
            sk_term,
            sk_ty,
            param_tys,
            is_pos_exists,
            body_template,
            peer,
            &peer_args_c,
            &cur_args_c,
            &peers[peer_pos + 1..],
            &eq_pfs,
            Some(state.added_hyps),
            sorted_skolems,
            peers_by_skolem,
            splits_left - 1,
            &st_eq_base,
            topo,
            ready_at,
            branch_ctx,
            arena,
            table,
            rec,
        )?;
        // From `eq_conj -> Falsum`, introduce `¬eq_conj` in `state.ctx`!
        let not_eq_pf = rec.prove_not_intro_in(&state.ctx, eq_conj_sc, fal_eq)?;

        // Branch 2: assume `¬(peer_args == cur_args)` and continue to next peer.
        let not_eq_sc = not_eq_pf.statement().clone();
        let ext_neq = state.ctx.extend_hypothesis(not_eq_sc.clone());
        let mut st_neq = SkolemState {
            work: state.work.clone(),
            ctx: ext_neq,
            opened_binders: state.opened_binders,
            added_hyps: state.added_hyps + 1,
            sk_level: state.sk_level.clone(),
            sk_drinker_hyp: state.sk_drinker_hyp.clone(),
            sk_neq_hyp: state.sk_neq_hyp.clone(),
            sk_eq_conj_hyp: state.sk_eq_conj_hyp.clone(),
            hoisted_lemmas: state.hoisted_lemmas.clone(),
            hoisted_lifts: state.hoisted_lifts.clone(),
            lift_guard_assumes: state.lift_guard_assumes.clone(),
            flipped_diseq_lemmas: state.flipped_diseq_lemmas.clone(),
        };
        st_neq
            .sk_neq_hyp
            .insert((peer.clone(), sk_term.clone()), state.added_hyps);
        let (fal_neq, d_neq) = open_one_skolem_with_peers(
            idx,
            sk_term,
            sk_ty,
            param_tys,
            is_pos_exists,
            body_template,
            sk_args,
            peers,
            peer_pos + 1,
            sorted_skolems,
            peers_by_skolem,
            splits_left - 1,
            &st_neq,
            topo,
            ready_at,
            branch_ctx,
            arena,
            table,
            rec,
        )?;
        let imp_neq = rec.prove_imp_intro(not_eq_sc, fal_neq)?;
        return Ok((rec.prove_imp_elim(imp_neq, not_eq_pf)?, d_eq.max(d_neq) + 4));
    }

    // All peers (if any) are known unequal: open a fresh Skolem binder via polymorphic Drinker's Paradox!
    let env = state.canon_env(table);
    let param_terms: Vec<CanonicalTerm<G>> =
        sk_args.iter().map(|a| env.to_canonical_term(a)).collect();
    // Instantiate `body_template` in `state.ctx.extend_binder(sk_ty)` (`inner_binders = 1`).
    let body_in_ext_b = body_template.instantiate(&param_terms, state.opened_binders, 1);

    let drinker_ex_pf = if is_pos_exists {
        prove_drinker_exists(&state.ctx, sk_ty, &body_in_ext_b, rec)?
    } else {
        prove_drinker_forall(&state.ctx, sk_ty, &body_in_ext_b, rec)?
    };
    let drinker_body = match drinker_ex_pf.statement().term() {
        CanonicalTerm::Exists(_, b) => b.as_ref().clone(),
        _ => return Err(ReconstructError::CoreCheck),
    };

    let ext_b = state.ctx.extend_binder(sk_ty.clone());
    let drinker_body_sc = ext_b
        .scoped_term(&drinker_body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ext_bh = ext_b.extend_hypothesis(drinker_body_sc.clone());

    let mut next_state = SkolemState {
        work: state.work.clone(),
        ctx: ext_bh,
        opened_binders: state.opened_binders + 1,
        added_hyps: state.added_hyps + 1,
        sk_level: state.sk_level.clone(),
        sk_drinker_hyp: state.sk_drinker_hyp.clone(),
        sk_neq_hyp: state.sk_neq_hyp.clone(),
        sk_eq_conj_hyp: state.sk_eq_conj_hyp.clone(),
        hoisted_lemmas: state.hoisted_lemmas.clone(),
        hoisted_lifts: state.hoisted_lifts.clone(),
        lift_guard_assumes: state.lift_guard_assumes.clone(),
        flipped_diseq_lemmas: state.flipped_diseq_lemmas.clone(),
    };
    next_state
        .sk_level
        .insert(sk_term.clone(), state.opened_binders);
    next_state
        .sk_drinker_hyp
        .insert(sk_term.clone(), state.added_hyps);

    let (inner_falsum, sub_depth) = open_skolems_and_reconstruct(
        idx + 1,
        sorted_skolems,
        peers_by_skolem,
        splits_left,
        &next_state,
        topo,
        ready_at,
        branch_ctx,
        arena,
        table,
        rec,
    )?;
    let body_imp = rec.prove_imp_intro(drinker_body_sc, inner_falsum)?;
    let falsum_sc = state
        .ctx
        .scoped_term(&CanonicalTerm::Falsum)
        .map_err(|_| ReconstructError::CoreCheck)?;
    Ok((
        rec.prove_exists_elim_in(&state.ctx, drinker_ex_pf, falsum_sc, body_imp)?,
        sub_depth + 4,
    ))
}
