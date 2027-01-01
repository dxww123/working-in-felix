//! Try ready DAG equalities in a private proof builder before spending a Skolem split.
//! Closing a disequality binds every selected node. Peer matching can inline small
//! single-use ancestors. Only a successful trial replaces the caller's builder.

use super::super::dag::{GroundClauseKey, GroundDagNode, LemmaRef};
use super::super::inference::reconstruct_step;
use super::super::spines::HoistedSpines;
use super::congruence::pure_cc_equates_args;
use super::transport::try_prove_args_eq_direct;
use super::SkolemState;
use crate::engines::superposition::calculus::ClauseArena;
use crate::engines::superposition::term::{CanonEnv, FoAtom, FoLit, FoTerm, SymTable};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::BuiltProof;
use std::collections::{BTreeMap, HashMap};

pub(super) struct ReadyEqualities<'a, G: Ord> {
    pub(super) idx: usize,
    pub(super) state: &'a SkolemState<G>,
    pub(super) topo: &'a [GroundDagNode],
    pub(super) ready_at: &'a [usize],
    pub(super) base_outer_depth: usize,
    pub(super) avatar_assumes: &'a HashMap<(bool, FoAtom), (usize, FoLit)>,
    pub(super) avatar_comp_assumes: &'a HashMap<u32, usize>,
    pub(super) arena: &'a ClauseArena,
    pub(super) table: &'a SymTable<G>,
}

pub(super) struct HoistedPeer<G> {
    pub(super) hoisted_state: SkolemState<G>,
    pub(super) hoisted_cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)>,
    pub(super) eq_pfs: Vec<BuiltProof<G>>,
}

impl<G: Clone + Ord> ReadyEqualities<'_, G> {
    /// Mark the unbound ancestors of the selected nodes in reverse topological order.
    fn include_ancestors(&self, want: &mut [bool]) -> usize {
        let Self { topo, state, .. } = *self;
        let mut key_to_idx: BTreeMap<&GroundClauseKey, usize> = BTreeMap::new();
        for (j, node) in topo.iter().enumerate() {
            key_to_idx.insert(&node.key, j);
        }
        for j in (0..topo.len()).rev() {
            if want[j] {
                for pk in &topo[j].parents {
                    if let Some(&pi) = key_to_idx.get(pk) {
                        if !state.hoisted_lemmas.contains_key(&topo[pi].key) {
                            want[pi] = true;
                        }
                    }
                }
            }
        }
        want.iter().filter(|&&w| w).count()
    }

    pub(super) fn refute_disequality(
        &self,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Self {
            idx,
            state,
            topo,
            ready_at,
            base_outer_depth,
            avatar_assumes,
            avatar_comp_assumes,
            arena,
            table,
        } = *self;
        if !state.sk_neq_hyp.is_empty() {
            let env = state.canon_env(table);
            let mut ready_eqs_c: Vec<(CanonicalTerm<G>, CanonicalTerm<G>)> = Vec::new();
            for (j, node) in topo.iter().enumerate() {
                if ready_at[j] <= idx
                    && node.g_lits.len() == 1
                    && node.g_lits[0].positive
                    && !state.hoisted_lemmas.contains_key(&node.key)
                {
                    if let FoAtom::Eq(l, r) = &node.g_lits[0].atom {
                        ready_eqs_c.push((env.to_canonical_term(l), env.to_canonical_term(r)));
                    }
                }
            }
            if !ready_eqs_c.is_empty() {
                let hit_neq = state.sk_neq_hyp.iter().find_map(|((p, q), &neq_lvl)| {
                    let (FoTerm::App(_, pa), FoTerm::App(_, qa)) = (p, q) else {
                        return None;
                    };
                    let pa_c: Vec<CanonicalTerm<G>> =
                        pa.iter().map(|a| env.to_canonical_term(a)).collect();
                    let qa_c: Vec<CanonicalTerm<G>> =
                        qa.iter().map(|a| env.to_canonical_term(a)).collect();
                    if pure_cc_equates_args(&state.ctx, &ready_eqs_c, &pa_c, &qa_c) {
                        let arg_tys: Vec<CoreType> =
                            pa.iter().map(|a| table.term_type(a).clone()).collect();
                        Some((pa_c, qa_c, arg_tys, neq_lvl))
                    } else {
                        None
                    }
                });
                if let Some((pa_c, qa_c, arg_tys, neq_lvl)) = hit_neq {
                    let mut want = vec![false; topo.len()];
                    for (j, node) in topo.iter().enumerate() {
                        if ready_at[j] <= idx
                            && node.g_lits.len() == 1
                            && node.g_lits[0].positive
                            && matches!(node.g_lits[0].atom, FoAtom::Eq(_, _))
                            && !state.hoisted_lemmas.contains_key(&node.key)
                        {
                            want[j] = true;
                        }
                    }
                    let subset_count = self.include_ancestors(&mut want);
                    if subset_count > 0 && subset_count <= 256 {
                        let mut trial_rec = rec.clone();
                        let mut hoisted_state = state.clone();
                        let mut hoisted_cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> =
                            Vec::new();
                        let mut sub_inlined: BTreeMap<
                            GroundClauseKey,
                            (usize, usize, BuiltProof<G>),
                        > = BTreeMap::new();
                        let mut hoist_ok = true;
                        let empty_spines: HoistedSpines = BTreeMap::new();
                        for (j, node) in topo.iter().enumerate() {
                            if !want[j] || hoisted_state.hoisted_lemmas.contains_key(&node.key) {
                                continue;
                            }
                            let hoist_outer =
                                base_outer_depth.max(2 * hoisted_state.added_hyps + 36);
                            if hoist_outer >= 1900 {
                                hoist_ok = false;
                                break;
                            }
                            let lemma_refs = hoisted_state.hoisted_lemmas.clone();
                            match reconstruct_step(
                                node,
                                arena,
                                &hoisted_state,
                                &env,
                                hoist_outer,
                                &lemma_refs,
                                &empty_spines,
                                avatar_assumes,
                                avatar_comp_assumes,
                                &mut sub_inlined,
                                table,
                                &mut trial_rec,
                            ) {
                                Ok((pf, est_d)) => {
                                    if hoist_outer.saturating_add(est_d) > 1980 {
                                        hoist_ok = false;
                                        break;
                                    }
                                    let stmt = pf.statement().clone();
                                    hoisted_state.ctx =
                                        hoisted_state.ctx.extend_hypothesis(stmt.clone());
                                    let level = hoisted_state.added_hyps;
                                    hoisted_state.added_hyps += 1;
                                    hoisted_state
                                        .hoisted_lemmas
                                        .insert(node.key.clone(), LemmaRef::direct(level));
                                    hoisted_cuts.push((stmt, pf));
                                }
                                Err(_) => {
                                    hoist_ok = false;
                                    break;
                                }
                            }
                        }
                        if hoist_ok && !hoisted_cuts.is_empty() {
                            let nodes_before_eq = trial_rec.remaining_nodes();
                            if let Some(mut eq_pfs) = try_prove_args_eq_direct(
                                &hoisted_state,
                                &pa_c,
                                &qa_c,
                                &arg_tys,
                                &mut trial_rec,
                            ) {
                                let eq_nodes =
                                    nodes_before_eq.saturating_sub(trial_rec.remaining_nodes());
                                let final_depth = 2 * hoisted_state.added_hyps
                                    + 36
                                    + eq_nodes
                                    + arg_tys.len() * 6
                                    + 16;
                                if final_depth <= 1980 {
                                    let close_res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                        let mut conj_pf =
                                            eq_pfs.pop().ok_or(ReconstructError::CoreCheck)?;
                                        while let Some(prev) = eq_pfs.pop() {
                                            conj_pf = trial_rec.prove_and_intro(prev, conj_pf)?;
                                        }
                                        let neq_pf = trial_rec.use_hypothesis_in(
                                            &hoisted_state.ctx,
                                            hoisted_state.hyp_ix_from_level(neq_lvl, 0),
                                        )?;
                                        let mut cur_pf = trial_rec.prove_not_elim_in(
                                            &hoisted_state.ctx,
                                            conj_pf,
                                            neq_pf,
                                        )?;
                                        for (stmt, pf_k) in hoisted_cuts.into_iter().rev() {
                                            let imp = trial_rec.prove_imp_intro(stmt, cur_pf)?;
                                            cur_pf = trial_rec.prove_imp_elim(imp, pf_k)?;
                                        }
                                        Ok(cur_pf)
                                    })();
                                    if let Ok(pf) = close_res {
                                        *rec = trial_rec;
                                        return Some(pf);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }

    pub(super) fn match_peer(
        &self,
        env: &CanonEnv<'_, G>,
        peer_args_c: &[CanonicalTerm<G>],
        cur_args_c: &[CanonicalTerm<G>],
        arg_tys: &[CoreType],
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<HoistedPeer<G>> {
        let Self {
            idx,
            state,
            topo,
            ready_at,
            base_outer_depth,
            avatar_assumes,
            avatar_comp_assumes,
            arena,
            table,
        } = *self;
        let mut want = vec![false; topo.len()];
        let mut ready_eqs_c: Vec<(CanonicalTerm<G>, CanonicalTerm<G>)> = Vec::new();
        for (j, node) in topo.iter().enumerate() {
            if ready_at[j] <= idx
                && node.g_lits.len() == 1
                && node.g_lits[0].positive
                && !state.hoisted_lemmas.contains_key(&node.key)
            {
                if let FoAtom::Eq(l, r) = &node.g_lits[0].atom {
                    want[j] = true;
                    ready_eqs_c.push((env.to_canonical_term(l), env.to_canonical_term(r)));
                }
            }
        }
        if !ready_eqs_c.is_empty()
            && pure_cc_equates_args(&state.ctx, &ready_eqs_c, peer_args_c, cur_args_c)
        {
            let subset_count = self.include_ancestors(&mut want);
            if subset_count > 0 && subset_count <= 512 {
                let mut trial_rec = rec.clone();
                let mut hoisted_state = state.clone();
                let mut hoisted_cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> = Vec::new();
                let mut hoist_ok = true;
                // Count uses within the hoisted subset to inline fanout-1 non-equality ancestors.
                let mut sub_uses: BTreeMap<GroundClauseKey, usize> = BTreeMap::new();
                for (j, node) in topo.iter().enumerate() {
                    if !want[j] {
                        continue;
                    }
                    for pk in &node.parents {
                        *sub_uses.entry(pk.clone()).or_insert(0) += 1;
                    }
                }
                // Also prevent inlining any node that is a positive unit eq (we want it bound
                // as a hypothesis in `hoisted_state.ctx` so `congruence` can see it!) or any
                // node still needed by non-hoisted DAG nodes later.
                for (j, node) in topo.iter().enumerate() {
                    if !want[j] {
                        for pk in &node.parents {
                            *sub_uses.entry(pk.clone()).or_insert(0) += 2;
                        }
                    }
                }
                let mut sub_inlined: BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)> =
                    BTreeMap::new();
                let empty_spines: HoistedSpines = BTreeMap::new();
                for (j, node) in topo.iter().enumerate() {
                    if !want[j] || hoisted_state.hoisted_lemmas.contains_key(&node.key) {
                        continue;
                    }
                    let is_pos_unit_eq = node.g_lits.len() == 1
                        && node.g_lits[0].positive
                        && matches!(node.g_lits[0].atom, FoAtom::Eq(_, _));
                    let hoist_outer = base_outer_depth.max(2 * hoisted_state.added_hyps + 36);
                    if hoist_outer >= 1900 {
                        hoist_ok = false;
                        break;
                    }
                    let lemma_refs = hoisted_state.hoisted_lemmas.clone();
                    match reconstruct_step(
                        node,
                        arena,
                        &hoisted_state,
                        env,
                        hoist_outer,
                        &lemma_refs,
                        &empty_spines,
                        avatar_assumes,
                        avatar_comp_assumes,
                        &mut sub_inlined,
                        table,
                        &mut trial_rec,
                    ) {
                        Ok((pf, est_d)) => {
                            if hoist_outer.saturating_add(est_d) > 1980 {
                                hoist_ok = false;
                                break;
                            }
                            let uses = sub_uses.get(&node.key).copied().unwrap_or(0);
                            let inline_cap = 96.min(1920usize.saturating_sub(hoist_outer) / 3);
                            if !is_pos_unit_eq && uses == 1 && est_d <= inline_cap {
                                sub_inlined.insert(
                                    node.key.clone(),
                                    (hoisted_state.added_hyps, est_d, pf),
                                );
                            } else {
                                let stmt = pf.statement().clone();
                                hoisted_state.ctx =
                                    hoisted_state.ctx.extend_hypothesis(stmt.clone());
                                let level = hoisted_state.added_hyps;
                                hoisted_state.added_hyps += 1;
                                hoisted_state
                                    .hoisted_lemmas
                                    .insert(node.key.clone(), LemmaRef::direct(level));
                                hoisted_cuts.push((stmt, pf));
                            }
                        }
                        Err(_) => {
                            hoist_ok = false;
                            break;
                        }
                    }
                }
                if hoist_ok && !hoisted_cuts.is_empty() {
                    let nodes_before_eq = trial_rec.remaining_nodes();
                    if let Some(eq_pfs) = try_prove_args_eq_direct(
                        &hoisted_state,
                        peer_args_c,
                        cur_args_c,
                        arg_tys,
                        &mut trial_rec,
                    ) {
                        let eq_nodes =
                            nodes_before_eq.saturating_sub(trial_rec.remaining_nodes());
                        let final_depth = 2 * hoisted_state.added_hyps
                            + 36
                            + eq_nodes
                            + arg_tys.len() * 6
                            + 16;
                        if final_depth <= 1980 {
                            *rec = trial_rec;
                            return Some(HoistedPeer {
                                hoisted_state,
                                hoisted_cuts,
                                eq_pfs,
                            });
                        }
                    }
                }
            }
        }
        None
    }
}
