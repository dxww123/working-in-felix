//! Reconstruct theory conflicts, scoped AVATAR proofs and SAT resolution chains.

use super::super::dag::{reconstruct_refutation_dag, GroundClauseKey};
use super::super::ground::{ground_lit, ground_term};
use super::super::sequent::{
    adapt_bar_lit, adapt_bar_sat_lit, apply_clause_to_falsum, apply_sat_clause_to_falsum,
    prove_clause_curried, prove_clause_curried_no_bars, prove_flipped_neg_eq,
    prove_sat_clause_curried, prove_sat_clause_curried_no_bars, sat_atom_canonical,
};
use super::super::skolem::{open_skolems_for_leaf, SkolemState};
use super::super::topology::{collect_refutation_topo_and_skolems, SkolemScan};
use super::{Step, StepProof};
use crate::engines::superposition::calculus::{ClauseArena, SatAtom, SatLit, SplitPart};
use crate::engines::superposition::term::{CanonEnv, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::CanonicalTerm;
use felix_kernel::{BuiltProof, ProofContext};
use std::collections::{BTreeMap, BTreeSet, HashMap};

impl<G: Clone + Ord> Step<'_, '_, G> {
    pub(super) fn ground_euf(self) -> StepProof<G> {
        let Self {
            state,
            outer_depth,
            rec,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        if g_lits.len() == 1 && g_lits[0].positive {
            if let FoAtom::Eq(l, r) = &g_lits[0].atom {
                if l == r {
                    let l_t = env.to_canonical_term(l);
                    let l_sc = sk_ctx
                        .scoped_term(&l_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    return Ok((rec.prove_refl(&l_sc)?, 1));
                }
            }
        }
        let depth_slack = 1980usize.saturating_sub(outer_depth + 8 + g_lits.len());
        if depth_slack < 16 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        let mut cong_nodes = 0usize;
        let pf = prove_clause_curried_no_bars(sk_ctx, g_lits, &env, rec, |ext, sh, rec| {
            let falsum_sc = ext
                .scoped_term(&CanonicalTerm::Falsum)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let nodes_before = rec.remaining_nodes();
            let res = state.work.congruence(
                crate::SolverBudget {
                    max_work: 2048,
                    max_clauses: 256,
                    max_proof_nodes: nodes_before.min(depth_slack).min(16_384),
                },
                |budget| {
                    crate::engines::congruence::solve_local_hyps_only(
                        ext, &falsum_sc, sh, budget, rec,
                    )
                },
            );
            cong_nodes = nodes_before.saturating_sub(rec.remaining_nodes());
            let pf = res?;
            if cong_nodes > depth_slack {
                return Err(ReconstructError::ProofNodeLimitExceeded);
            }
            Ok(pf)
        })?;
        // Proof depth of the congruence subproof is bounded above by its exact emitted node count.
        Ok((pf, cong_nodes + 4 + g_lits.len()))
    }

    pub(super) fn avatar_assume(self) -> StepProof<G> {
        let Self {
            avatar_assumes,
            rec,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        if g_lits.len() != 1 {
            return Err(ReconstructError::CoreCheck);
        }
        let lit = &g_lits[0];
        let key = (lit.positive, lit.atom.canonical_eq_key());
        let &(abs_lvl, ref orig_lit) = avatar_assumes
            .get(&key)
            .ok_or(ReconstructError::CoreCheck)?;
        let cur_len = sk_ctx.hypotheses().len();
        let hyp_ix = cur_len
            .checked_sub(1 + abs_lvl)
            .ok_or(ReconstructError::CoreCheck)?;
        let h_pf = rec.use_hypothesis_in(sk_ctx, hyp_ix)?;
        let eq_flip = match (&orig_lit.atom, &lit.atom) {
            (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
                !(l1 == l2 && r1 == r2) && l1 == r2 && r1 == l2
            }
            _ => false,
        };
        if !eq_flip {
            Ok((h_pf, 1))
        } else if lit.positive {
            Ok((rec.prove_symm_in(sk_ctx, h_pf)?, 2))
        } else {
            Ok((prove_flipped_neg_eq(sk_ctx, lit, h_pf, &env, rec)?, 3))
        }
    }

    pub(super) fn avatar_assume_comp(self, comp_id: u32) -> StepProof<G> {
        let Self {
            arena,
            avatar_comp_assumes,
            table,
            rec,
            ground_subst,
            env,
            sk_ctx,
            ..
        } = self;
        let &abs_lvl = avatar_comp_assumes
            .get(&comp_id)
            .ok_or(ReconstructError::CoreCheck)?;
        let cur_len = sk_ctx.hypotheses().len();
        let hyp_ix = cur_len
            .checked_sub(1 + abs_lvl)
            .ok_or(ReconstructError::CoreCheck)?;
        let mut pf = rec.use_hypothesis_in(sk_ctx, hyp_ix)?;
        let comp = &arena.avatar_comps[comp_id as usize];
        for (j, &sort) in comp.var_sorts.iter().enumerate() {
            let t_g = ground_term(&FoTerm::Var(VarId::new(j as u32, sort)), ground_subst, table);
            let c_t = env.to_canonical_term(&t_g);
            let c_sc = sk_ctx
                .scoped_term(&c_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            pf = rec.prove_forall_elim(pf, c_sc)?;
        }
        Ok((pf, 1 + comp.var_sorts.len()))
    }

    pub(super) fn lift_guard_assume(self, guard_lit_idx: usize) -> StepProof<G> {
        let Self {
            state,
            rec,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let &(abs_lvl, ref guard_pos_lit) = state
            .lift_guard_assumes
            .get(guard_lit_idx)
            .ok_or(ReconstructError::CoreCheck)?;
        let cur_len = sk_ctx.hypotheses().len();
        let hyp_ix = cur_len
            .checked_sub(1 + abs_lvl)
            .ok_or(ReconstructError::CoreCheck)?;
        let raw = rec.use_hypothesis_in(sk_ctx, hyp_ix)?;
        if g_lits.len() != 1 || g_lits[0].positive {
            return Err(ReconstructError::CoreCheck);
        }
        let eq_flip = match (&guard_pos_lit.atom, &g_lits[0].atom) {
            (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
                if l1 == l2 && r1 == r2 {
                    false
                } else if l1 == r2 && r1 == l2 {
                    true
                } else {
                    return Err(ReconstructError::CoreCheck);
                }
            }
            _ => return Err(ReconstructError::CoreCheck),
        };
        if eq_flip {
            let pf = prove_flipped_neg_eq(sk_ctx, &g_lits[0], raw, &env, rec)?;
            Ok((pf, 4))
        } else {
            Ok((raw, 1))
        }
    }

    pub(super) fn avatar_export(self, inner: &ClauseId, assumed: &[SatLit]) -> StepProof<G> {
        let Self {
            arena,
            state,
            outer_depth,
            table,
            rec,
            cid,
            env,
            sk_ctx,
            ..
        } = self;
        let sat_lits = arena.sat_lits(cid);
        let inner_lits = &arena.get(*inner).lits;
        let mut inner_depth = 0usize;
        let pf = prove_sat_clause_curried(
            sk_ctx,
            &sat_lits,
            arena,
            &env,
            rec,
            |ext, bar_lits, sh, rec| {
                let ext_len = ext.hypotheses().len();
                let mut sub_assumes: HashMap<(bool, FoAtom), (usize, FoLit)> =
                    HashMap::with_capacity(assumed.len());
                let mut sub_comp_assumes: HashMap<u32, usize> = HashMap::new();
                for a_lit in assumed {
                    let neg_key = (!a_lit.positive, a_lit.atom.canonical_key());
                    let pos = sat_lits
                        .iter()
                        .position(|gl| (gl.positive, gl.atom.canonical_key()) == neg_key)
                        .ok_or(ReconstructError::CoreCheck)?;
                    let abs_lvl = ext_len - sh + pos;
                    match &sat_lits[pos].atom {
                        SatAtom::Ground(ga) => {
                            let orig_assumed = FoLit {
                                positive: !sat_lits[pos].positive,
                                atom: ga.clone(),
                            };
                            sub_assumes
                                .insert((a_lit.positive, ga.canonical_eq_key()), (abs_lvl, orig_assumed));
                        }
                        SatAtom::Comp(comp_id) => {
                            if !a_lit.positive {
                                return Err(ReconstructError::CoreCheck);
                            }
                            sub_comp_assumes.insert(*comp_id, abs_lvl);
                        }
                    }
                }
                let mut sub_visited = BTreeSet::new();
                let mut sub_topo = Vec::new();
                let mut sub_scan = SkolemScan::default();
                let empty_subst = FoSubst::new();
                collect_refutation_topo_and_skolems(
                    *inner,
                    &empty_subst,
                    arena,
                    table,
                    &mut sub_visited,
                    &mut sub_topo,
                    &mut sub_scan,
                )?;
                for (nested_sk, nested_pairs) in
                    std::mem::take(&mut sub_scan.avatar_export_skolems)
                {
                    sub_scan.skolems.extend(nested_sk);
                    sub_scan.rewrite_pairs.extend(nested_pairs);
                }
                let mut sub_state = state.clone();
                sub_state.ctx = ext.clone();
                sub_state.added_hyps = state.added_hyps + sh;
                let sub_outer = outer_depth.saturating_add(16 + sat_lits.len() * 2);
                let mut local_skolems: Vec<FoTerm> = sub_scan
                    .skolems
                    .into_iter()
                    .filter(|sk| !sub_state.sk_level.contains_key(sk))
                    .collect();
                if !local_skolems.is_empty() {
                    let local_set: BTreeSet<&FoTerm> = local_skolems.iter().collect();
                    let local_pairs: BTreeSet<(FoTerm, FoTerm)> = sub_scan
                        .rewrite_pairs
                        .into_iter()
                        .filter(|(a, b)| local_set.contains(a) && local_set.contains(b))
                        .collect();
                    super::super::schedule::sort_skolems_topo_by_degree(
                        &mut local_skolems,
                        &local_pairs,
                    );
                    let local_direct =
                        super::super::schedule::build_direct_peers(&local_skolems, &local_pairs);
                    let sub_ready_at = super::super::schedule::compute_ready_at(
                        &sub_topo,
                        &local_skolems,
                        arena,
                        table,
                    );
                    let branch_ctx = super::super::skolem::SkolemBranchCtx {
                        base_outer_depth: sub_outer,
                        avatar_assumes: &sub_assumes,
                        avatar_comp_assumes: &sub_comp_assumes,
                        export_tail: (!inner_lits.is_empty()).then_some((
                            sat_lits.as_slice(),
                            inner_lits.as_slice(),
                            ext_len - sh,
                        )),
                    };
                    let mut trial_rec = (!local_pairs.is_empty()).then(|| rec.clone());
                    let direct_res = super::super::skolem::open_skolems_and_reconstruct(
                        0,
                        &local_skolems,
                        &local_direct,
                        6,
                        &sub_state,
                        &sub_topo,
                        &sub_ready_at,
                        &branch_ctx,
                        arena,
                        table,
                        trial_rec.as_mut().unwrap_or(rec),
                    );
                    let (pf, sub_depth) = match direct_res {
                        Ok(res) => {
                            if let Some(tr) = trial_rec {
                                *rec = tr;
                            }
                            res
                        }
                        Err(ReconstructError::CoreCheck) if !local_pairs.is_empty() => {
                            let local_chordal = super::super::schedule::build_chordal_peers(
                                &local_skolems,
                                &local_pairs,
                            );
                            if local_chordal == local_direct {
                                return Err(ReconstructError::CoreCheck);
                            }
                            super::super::skolem::open_skolems_and_reconstruct(
                                0,
                                &local_skolems,
                                &local_chordal,
                                6,
                                &sub_state,
                                &sub_topo,
                                &sub_ready_at,
                                &branch_ctx,
                                arena,
                                table,
                                rec,
                            )?
                        }
                        Err(e) => return Err(e),
                    };
                    inner_depth = sub_depth;
                    return Ok(pf);
                }
                let (inner_pf, sub_depth) = reconstruct_refutation_dag(
                    &sub_topo,
                    arena,
                    &sub_state,
                    sub_outer,
                    &sub_assumes,
                    &sub_comp_assumes,
                    table,
                    rec,
                )?;
                inner_depth = sub_depth;
                if inner_lits.is_empty() {
                    Ok(inner_pf)
                } else {
                    let mut args = Vec::with_capacity(inner_lits.len());
                    for il in inner_lits {
                        let key = (il.positive, SatAtom::Ground(il.atom.canonical_eq_key()));
                        let pos = sat_lits
                            .iter()
                            .position(|gl| (gl.positive, gl.atom.canonical_key()) == key)
                            .ok_or(ReconstructError::CoreCheck)?;
                        let eq_flip = match (&sat_lits[pos].atom, &il.atom) {
                            (SatAtom::Ground(FoAtom::Eq(l1, r1)), FoAtom::Eq(l2, r2)) => {
                                !(l1 == l2 && r1 == r2) && l1 == r2 && r1 == l2
                            }
                            _ => false,
                        };
                        args.push(adapt_bar_lit(
                            ext,
                            il,
                            bar_lits[pos].clone(),
                            eq_flip,
                            &env,
                            rec,
                        )?);
                    }
                    apply_clause_to_falsum(ext, inner_pf, inner_lits, args, rec)
                }
            },
        )?;
        Ok((pf, inner_depth + 16 + sat_lits.len() * 2))
    }

    pub(super) fn avatar_split(
        self,
        parent: ClauseId,
        assumed: &[SatLit],
        parts: &[SplitPart],
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            outer_depth,
            table,
            rec,
            cid,
            env,
            sk_ctx,
            ..
        } = self;
        let sat_lits = arena.sat_lits(cid);
        let parent_lits = &arena.get(parent).lits;
        let mut inner_depth = 0usize;

        let pf = prove_sat_clause_curried_no_bars(
            sk_ctx,
            &sat_lits,
            arena,
            &env,
            rec,
            |ext, sh, rec| {
                let ext_len = ext.hypotheses().len();
                let mut sub_assumes: HashMap<(bool, FoAtom), (usize, FoLit)> =
                    HashMap::with_capacity(assumed.len());
                let mut sub_comp_assumes: HashMap<u32, usize> = HashMap::new();
                for a_lit in assumed {
                    let neg_key = (!a_lit.positive, a_lit.atom.canonical_key());
                    let pos = sat_lits
                        .iter()
                        .position(|gl| (gl.positive, gl.atom.canonical_key()) == neg_key)
                        .ok_or(ReconstructError::CoreCheck)?;
                    let abs_lvl = ext_len - sh + pos;
                    match &sat_lits[pos].atom {
                        SatAtom::Ground(ga) => {
                            let orig_assumed = FoLit {
                                positive: !sat_lits[pos].positive,
                                atom: ga.clone(),
                            };
                            sub_assumes.insert(
                                (a_lit.positive, ga.canonical_eq_key()),
                                (abs_lvl, orig_assumed),
                            );
                        }
                        SatAtom::Comp(comp_id) => {
                            if !a_lit.positive {
                                return Err(ReconstructError::CoreCheck);
                            }
                            sub_comp_assumes.insert(*comp_id, abs_lvl);
                        }
                    }
                }

                // Locate each split part's assumption hypothesis level in `ext`.
                let mut part_lvls: Vec<(usize, bool)> = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        SplitPart::Ground { parent_lit_idx } => {
                            let orig = parent_lits
                                .get(*parent_lit_idx)
                                .ok_or(ReconstructError::CoreCheck)?;
                            let key = (orig.positive, SatAtom::Ground(orig.atom.canonical_eq_key()));
                            let pos = sat_lits
                                .iter()
                                .position(|gl| (gl.positive, gl.atom.canonical_key()) == key)
                                .ok_or(ReconstructError::CoreCheck)?;
                            let eq_flip = match (&sat_lits[pos].atom, &orig.atom) {
                                (SatAtom::Ground(FoAtom::Eq(l1, r1)), FoAtom::Eq(l2, r2)) => {
                                    !(l1 == l2 && r1 == r2) && l1 == r2 && r1 == l2
                                }
                                _ => false,
                            };
                            part_lvls.push((ext_len - sh + pos, eq_flip));
                        }
                        SplitPart::Comp { comp_id, .. } => {
                            let pos = sat_lits
                                .iter()
                                .position(|gl| gl.positive && gl.atom == SatAtom::Comp(*comp_id))
                                .ok_or(ReconstructError::CoreCheck)?;
                            part_lvls.push((ext_len - sh + pos, false));
                        }
                    }
                }

                let mut base_state = state.clone();
                base_state.ctx = ext.clone();
                base_state.added_hyps = state.added_hyps + sh;
                if parts.iter().any(|p| matches!(p, SplitPart::Comp { .. })) {
                    base_state.hoisted_lemmas.clear();
                }
                let mut parent_ground = FoSubst::new();
                let mut parent_bar_lvls: Vec<Option<(usize, bool)>> = vec![None; parent_lits.len()];
                let sub_outer = outer_depth.saturating_add(24 + sat_lits.len() * 2 + parts.len() * 6);
                let (fal_pf, sub_d) = prove_split_parts_rec(
                    0,
                    parent,
                    parts,
                    &part_lvls,
                    &base_state,
                    &mut parent_ground,
                    &mut parent_bar_lvls,
                    &sub_assumes,
                    &sub_comp_assumes,
                    sub_outer,
                    arena,
                    table,
                    rec,
                )?;
                inner_depth = sub_d;
                Ok(fal_pf)
            },
        )?;
        Ok((pf, inner_depth + 24 + sat_lits.len() * 2 + parts.len() * 6))
    }

    pub(super) fn sat_chain(
        self,
        steps: &[(usize, ClauseId)],
        conflict: &ClauseId,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            outer_depth,
            lemma_level,
            inlined,
            table,
            rec,
            cid,
            ground_subst,
            env,
            sk_ctx,
            ..
        } = self;
        let subst_sat_lits = |raw: Vec<SatLit>| -> Vec<SatLit> {
            if ground_subst.bindings.is_empty() {
                return raw;
            }
            raw.into_iter()
                .map(|sl| match sl.atom {
                    SatAtom::Ground(a) => {
                        let gl = ground_lit(
                            &FoLit {
                                positive: sl.positive,
                                atom: a,
                            },
                            ground_subst,
                            table,
                        );
                        SatLit::ground(&gl)
                    }
                    SatAtom::Comp(id) => SatLit {
                        positive: sl.positive,
                        atom: SatAtom::Comp(id),
                    },
                })
                .collect()
        };
        let target_lits = subst_sat_lits(arena.sat_lits(cid));
        let sk_len = sk_ctx.hypotheses().len();
        let resolve_sat_ref =
            |rcid: ClauseId,
             inlined: &mut BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)>,
             max_d: &mut usize|
             -> Result<(Vec<SatLit>, SatClauseRef<G>), ReconstructError> {
                let sl = subst_sat_lits(arena.sat_lits(rcid));
                let key_lits = if ground_subst.bindings.is_empty() {
                    arena.get(rcid).lits.clone()
                } else {
                    arena
                        .get(rcid)
                        .lits
                        .iter()
                        .map(|l| ground_lit(l, ground_subst, table))
                        .collect()
                };
                let key = (rcid, key_lits);
                if let Some((created_hyps, est_d, pf)) = inlined.remove(&key) {
                    let shift = state
                        .added_hyps
                        .checked_sub(created_hyps)
                        .ok_or(ReconstructError::CoreCheck)?;
                    let weakened = if shift == 0 {
                        pf
                    } else {
                        pf.weaken_hypotheses(shift)
                    };
                    *max_d = (*max_d).max(est_d);
                    return Ok((sl, SatClauseRef::Inlined(weakened)));
                }
                let lref = lemma_level
                    .get(&key)
                    .ok_or(ReconstructError::CoreCheck)?
                    .clone();
                *max_d = (*max_d).max(1 + lref.proj.len());
                Ok((sl, SatClauseRef::Lemma(lref)))
            };

        let mut step_pfs: Vec<(usize, Vec<SatLit>, SatClauseRef<G>)> =
            Vec::with_capacity(steps.len());
        let mut step_depths: Vec<usize> = Vec::with_capacity(steps.len());
        for &(pivot_idx, scid) in steps {
            let mut sd = 1usize;
            let (p_lits, p_ref) = resolve_sat_ref(scid, inlined, &mut sd)?;
            step_depths.push(sd);
            step_pfs.push((pivot_idx, p_lits, p_ref));
        }
        let mut confl_d = 1usize;
        let (confl_lits, confl_ref) = resolve_sat_ref(*conflict, inlined, &mut confl_d)?;

        // Precompute exact downstream use counts (separating exact vs flipped equality uses)
        // for every pivot so:
        // - 0-use pivots (both positive and negative) are skipped completely,
        // - 1-literal units with `uses == 1` OR (`is_direct_lemma && flipped_uses == 0`) are
        //   direct-inlined at their consumer (`-3` nodes & `-2` depth per unit pivot!),
        // - 1-literal units with `uses > 1 && flipped_uses > 0` bind their flipped orientation
        //   ONCE in `hyp_map` (and keep direct unflipped access if `unflipped_uses > 0`), avoiding
        //   duplicated `weaken_hypotheses` / `prove_flipped_neg_eq` replay visits in `felix-kernel`!
        // - single-use multi-literal negative pivots with bounded cumulative lazy depth `<= 64`
        //   are lazily reconstructed at their single consumer.
        const MAX_LAZY_MULTI_DEPTH: usize = 64;
        let mut downstream_exact: HashMap<(bool, SatAtom), usize> =
            HashMap::with_capacity(step_pfs.len() + confl_lits.len());
        let mut downstream_canon: HashMap<(bool, SatAtom), usize> =
            HashMap::with_capacity(step_pfs.len() + confl_lits.len());
        for l in &confl_lits {
            *downstream_exact
                .entry((l.positive, l.atom.clone()))
                .or_insert(0) += 1;
            *downstream_canon
                .entry((l.positive, l.atom.canonical_key()))
                .or_insert(0) += 1;
        }
        let mut step_downstream_uses = vec![0usize; step_pfs.len()];
        let mut step_flipped_uses = vec![0usize; step_pfs.len()];
        for i in (0..step_pfs.len()).rev() {
            let (pivot_idx, ref p_lits, _) = step_pfs[i];
            if let Some(piv) = p_lits.get(pivot_idx) {
                let neg_canon = (!piv.positive, piv.atom.canonical_key());
                let neg_exact = (!piv.positive, piv.atom.clone());
                let total = downstream_canon.get(&neg_canon).copied().unwrap_or(0);
                let unflipped = downstream_exact.get(&neg_exact).copied().unwrap_or(0);
                step_downstream_uses[i] = total;
                step_flipped_uses[i] = total.saturating_sub(unflipped);
            }
            for (li, l) in p_lits.iter().enumerate() {
                if li != pivot_idx {
                    *downstream_exact
                        .entry((l.positive, l.atom.clone()))
                        .or_insert(0) += 1;
                    *downstream_canon
                        .entry((l.positive, l.atom.canonical_key()))
                        .or_insert(0) += 1;
                }
            }
        }
        let mut direct_inline_depth: Vec<Option<usize>> = vec![None; step_pfs.len()];
        let mut hoist_flipped_unit: Vec<Option<SatLit>> = vec![None; step_pfs.len()];
        let mut active_direct_depth: HashMap<(bool, SatAtom), usize> = HashMap::new();
        for i in 0..step_pfs.len() {
            let (pivot_idx, ref p_lits, ref p_ref) = step_pfs[i];
            let Some(piv) = p_lits.get(pivot_idx) else {
                continue;
            };
            let neg_key = (!piv.positive, piv.atom.canonical_key());
            let uses = step_downstream_uses[i];
            let flipped = step_flipped_uses[i];
            let unflipped = uses.saturating_sub(flipped);
            if uses == 0 {
                direct_inline_depth[i] = Some(0);
                continue;
            }
            let is_direct_lemma =
                matches!(p_ref, SatClauseRef::Lemma(lref) if lref.proj.is_empty());
            if p_lits.len() == 1 && (uses == 1 || (is_direct_lemma && flipped == 0)) {
                let d = step_depths[i];
                direct_inline_depth[i] = Some(d);
                active_direct_depth.insert(neg_key, d);
            } else if p_lits.len() == 1
                && uses > 1
                && flipped > 0
                && (is_direct_lemma || flipped >= unflipped)
            {
                if let SatAtom::Ground(FoAtom::Eq(l, r)) = &piv.atom {
                    hoist_flipped_unit[i] = Some(SatLit {
                        positive: !piv.positive,
                        atom: SatAtom::Ground(FoAtom::Eq(r.clone(), l.clone())),
                    });
                }
            } else if !piv.positive && uses == 1 {
                let mut dep_d = 0usize;
                for (li, l) in p_lits.iter().enumerate() {
                    if li != pivot_idx {
                        if let Some(&dd) =
                            active_direct_depth.get(&(l.positive, l.atom.canonical_key()))
                        {
                            dep_d = dep_d.max(dd);
                        }
                    }
                }
                let lazy_d = step_depths[i].max(dep_d) + p_lits.len() + 5;
                if lazy_d <= MAX_LAZY_MULTI_DEPTH {
                    direct_inline_depth[i] = Some(lazy_d);
                    active_direct_depth.insert(neg_key, lazy_d);
                }
            }
        }

        // Accurate conservative bound on `prove_sat_chain_rec` recursion depth accounting
        // for both direct-inlined negative pivots (`direct_inline_depth`) and cut pivots.
        let max_direct_d = direct_inline_depth
            .iter()
            .flatten()
            .copied()
            .max()
            .unwrap_or(0);
        let mut rec_d = confl_d.max(max_direct_d).max(6) + confl_lits.len() + 3;
        for (i, ((pivot_idx, p_lits, _), &sd)) in
            step_pfs.iter().zip(step_depths.iter()).enumerate().rev()
        {
            if direct_inline_depth[i].is_some() {
                continue;
            }
            let piv_pos = p_lits.get(*pivot_idx).is_some_and(|l| l.positive);
            if hoist_flipped_unit[i].is_some() {
                let flip_d = sd + if piv_pos { 2 } else { 6 };
                rec_d = (rec_d + 2).max(flip_d);
            } else if piv_pos {
                let branch_d = sd.max(max_direct_d).max(6) + p_lits.len() + 4;
                rec_d = (rec_d + 4 + p_lits.len()).max(branch_d);
            } else {
                let sib_d = sd.max(max_direct_d).max(6) + p_lits.len() + 5;
                rec_d = (rec_d + 2).max(sib_d);
            }
        }
        let est_d = target_lits.len() + 4 + rec_d;
        if outer_depth.saturating_add(est_d) > 1980 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }

        let pf = prove_sat_clause_curried_no_bars(
            sk_ctx,
            &target_lits,
            arena,
            &env,
            rec,
            |ext, sh, rec| {
                let ext_len = ext.hypotheses().len();
                let mut hyp_map: HashMap<(bool, SatAtom), (usize, SatLit)> =
                    HashMap::with_capacity(target_lits.len() + step_pfs.len());
                for (i, lit) in target_lits.iter().enumerate() {
                    let abs_lvl = ext_len - sh + i;
                    hyp_map
                        .entry((lit.positive, lit.atom.canonical_key()))
                        .or_insert((abs_lvl, lit.clone()));
                }
                let mut direct_units: HashMap<(bool, SatAtom), (usize, SatLit)> = HashMap::new();
                prove_sat_chain_rec(
                    0,
                    ext,
                    &step_pfs,
                    &direct_inline_depth,
                    &hoist_flipped_unit,
                    &confl_lits,
                    &confl_ref,
                    &mut hyp_map,
                    &mut direct_units,
                    sk_len,
                    state,
                    arena,
                    &env,
                    rec,
                )
            },
        )?;
        Ok((pf, est_d))
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_split_parts_rec<G: Clone + Ord>(
    part_idx: usize,
    parent: ClauseId,
    parts: &[SplitPart],
    part_lvls: &[(usize, bool)],
    cur_state: &SkolemState<G>,
    parent_ground: &mut FoSubst,
    parent_bar_lvls: &mut [Option<(usize, bool)>],
    sub_assumes: &HashMap<(bool, FoAtom), (usize, FoLit)>,
    sub_comp_assumes: &HashMap<u32, usize>,
    sub_outer: usize,
    arena: &ClauseArena,
    table: &crate::engines::superposition::term::SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    if part_idx >= parts.len() {
        let mut sub_visited = BTreeSet::new();
        let mut sub_topo = Vec::new();
        let mut sub_scan = SkolemScan::default();
        collect_refutation_topo_and_skolems(
            parent,
            parent_ground,
            arena,
            table,
            &mut sub_visited,
            &mut sub_topo,
            &mut sub_scan,
        )?;
        let mut new_skolems: Vec<FoTerm> = sub_scan
            .skolems
            .into_iter()
            .filter(|sk| !cur_state.sk_level.contains_key(sk))
            .collect();
        if !new_skolems.is_empty() && !sub_scan.rewrite_pairs.is_empty() {
            let new_set: BTreeSet<&FoTerm> = new_skolems.iter().collect();
            if sub_scan
                .rewrite_pairs
                .iter()
                .any(|(a, b)| new_set.contains(a) || new_set.contains(b))
            {
                return Err(ReconstructError::CoreCheck);
            }
        }
        new_skolems.sort_by(|a, b| (a.weight(), a).cmp(&(b.weight(), b)));
        if sub_outer.saturating_add(24 + 4 * new_skolems.len()) > 1980 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        let g_parent_lits: Vec<FoLit> = arena
            .get(parent)
            .lits
            .iter()
            .map(|l| ground_lit(l, parent_ground, table))
            .collect();
        return open_skolems_for_leaf(0, &new_skolems, cur_state, table, rec, &|leaf_state, rec| {
            let (parent_pf, sub_d) = reconstruct_refutation_dag(
                &sub_topo,
                arena,
                leaf_state,
                sub_outer.saturating_add(4 * new_skolems.len()),
                sub_assumes,
                sub_comp_assumes,
                table,
                rec,
            )?;
            let leaf_env = leaf_state.canon_env(table);
            let ctx_len = leaf_state.ctx.hypotheses().len();
            let mut args = Vec::with_capacity(g_parent_lits.len());
            for (k, gl) in g_parent_lits.iter().enumerate() {
                let (abs_lvl, eq_flip) =
                    parent_bar_lvls[k].ok_or(ReconstructError::CoreCheck)?;
                let hyp_ix = ctx_len
                    .checked_sub(1 + abs_lvl)
                    .ok_or(ReconstructError::CoreCheck)?;
                let raw = rec.use_hypothesis_in(&leaf_state.ctx, hyp_ix)?;
                args.push(adapt_bar_lit(&leaf_state.ctx, gl, raw, eq_flip, &leaf_env, rec)?);
            }
            let fal = apply_clause_to_falsum(&leaf_state.ctx, parent_pf, &g_parent_lits, args, rec)?;
            Ok((fal, sub_d + g_parent_lits.len() + 4))
        });
    }

    let (abs_lvl, eq_flip) = part_lvls[part_idx];
    match &parts[part_idx] {
        SplitPart::Ground { parent_lit_idx } => {
            parent_bar_lvls[*parent_lit_idx] = Some((abs_lvl, eq_flip));
            let res = prove_split_parts_rec(
                part_idx + 1,
                parent,
                parts,
                part_lvls,
                cur_state,
                parent_ground,
                parent_bar_lvls,
                sub_assumes,
                sub_comp_assumes,
                sub_outer,
                arena,
                table,
                rec,
            );
            parent_bar_lvls[*parent_lit_idx] = None;
            res
        }
        SplitPart::Comp {
            comp_id,
            lit_map,
            var_map,
        } => {
            let comp = &arena.avatar_comps[*comp_id as usize];
            let mut next_state = cur_state.clone();
            let mut binder_ctxs = Vec::with_capacity(var_map.len());
            let mut comp_subst = FoSubst::new();
            let prev_bindings_len = parent_ground.bindings.len();
            for (j, &orig_var) in var_map.iter().enumerate() {
                let sort = comp.var_sorts[j];
                let ty = table.sort_type(sort).clone();
                let lvl = next_state.opened_binders;
                let rigid = VarId::rigid_binder(lvl as u32, sort);
                binder_ctxs.push((next_state.ctx.clone(), ty.clone()));
                next_state.ctx = next_state.ctx.extend_binder(ty);
                next_state.opened_binders += 1;
                next_state.sk_level.insert(FoTerm::Var(rigid), lvl);
                comp_subst.bind(VarId::new(j as u32, sort), FoTerm::Var(rigid));
                parent_ground.bind(orig_var, FoTerm::Var(rigid));
            }
            let inst_comp_lits: Vec<FoLit> = comp
                .lits
                .iter()
                .map(|l| comp_subst.apply_lit(l))
                .collect();
            let next_env = next_state.canon_env(table);
            let mut sub_depth = 0usize;
            let inner_pf = prove_clause_curried(
                &next_state.ctx,
                &inst_comp_lits,
                &next_env,
                rec,
                |c_ext, _bar_pfs, c_sh, rec| {
                    let c_ext_len = c_ext.hypotheses().len();
                    for (k, &(p_lit_idx, lit_eq_flip)) in lit_map.iter().enumerate() {
                        parent_bar_lvls[p_lit_idx] = Some((c_ext_len - c_sh + k, lit_eq_flip));
                    }
                    let mut leaf_state = next_state.clone();
                    leaf_state.ctx = c_ext.clone();
                    leaf_state.added_hyps += c_sh;
                    let res = prove_split_parts_rec(
                        part_idx + 1,
                        parent,
                        parts,
                        part_lvls,
                        &leaf_state,
                        parent_ground,
                        parent_bar_lvls,
                        sub_assumes,
                        sub_comp_assumes,
                        sub_outer.saturating_add(var_map.len() + c_sh + 4),
                        arena,
                        table,
                        rec,
                    );
                    for &(p_lit_idx, _) in lit_map {
                        parent_bar_lvls[p_lit_idx] = None;
                    }
                    let (fal, d) = res?;
                    sub_depth = d;
                    Ok(fal)
                },
            )?;
            parent_ground.bindings.truncate(prev_bindings_len);
            let mut phi_pf = inner_pf;
            for (outer_c, ty) in binder_ctxs.into_iter().rev() {
                phi_pf = rec.prove_forall_intro_in(&outer_c, ty, phi_pf)?;
            }
            let cur_len = cur_state.ctx.hypotheses().len();
            let neg_phi_ix = cur_len
                .checked_sub(1 + abs_lvl)
                .ok_or(ReconstructError::CoreCheck)?;
            let neg_phi_pf = rec.use_hypothesis_in(&cur_state.ctx, neg_phi_ix)?;
            let fal = rec.prove_not_elim_in(&cur_state.ctx, phi_pf, neg_phi_pf)?;
            Ok((fal, sub_depth + var_map.len() + comp.lits.len() + 4))
        }
    }
}

enum SatClauseRef<G> {
    Lemma(super::super::dag::LemmaRef),
    Inlined(BuiltProof<G>),
}

#[allow(clippy::too_many_arguments)]
fn fetch_sat_clause_pf<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    cref: &SatClauseRef<G>,
    sk_len: usize,
    state: &SkolemState<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let extra = ctx
        .hypotheses()
        .len()
        .checked_sub(sk_len)
        .ok_or(ReconstructError::CoreCheck)?;
    match cref {
        SatClauseRef::Lemma(lref) => {
            let mut pf =
                rec.use_hypothesis_in(ctx, state.hyp_ix_from_level(lref.level, extra))?;
            for &go_right in &lref.proj {
                pf = if go_right {
                    rec.prove_and_right(pf)?
                } else {
                    rec.prove_and_left(pf)?
                };
            }
            Ok(pf)
        }
        SatClauseRef::Inlined(pf) => {
            if extra == 0 {
                Ok(pf.clone())
            } else {
                Ok(pf.weaken_hypotheses(extra))
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_bar_sat_lit<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    req_lit: &SatLit,
    step_pfs: &[(usize, Vec<SatLit>, SatClauseRef<G>)],
    hmap: &HashMap<(bool, SatAtom), (usize, SatLit)>,
    dunits: &HashMap<(bool, SatAtom), (usize, SatLit)>,
    sk_len: usize,
    state: &SkolemState<G>,
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let key = (req_lit.positive, req_lit.atom.canonical_key());
    if let Some(&(abs_lvl, ref orig_lit)) = hmap.get(&key) {
        let eq_flipped = req_lit.atom != orig_lit.atom;
        // If `hmap` holds the flipped orientation while `dunits` holds an exact-orientation
        // direct 1-lit lemma, prefer the 1-node exact `dunits` lookup (0 `Symm`/`NotIntro` nodes)!
        if eq_flipped {
            if req_lit.positive {
                if let SatAtom::Ground(FoAtom::Eq(gl, gr)) = &req_lit.atom {
                    if let Some(lref) = state.flipped_diseq_lemmas.get(&(gl.clone(), gr.clone())) {
                        let extra = ctx
                            .hypotheses()
                            .len()
                            .checked_sub(sk_len)
                            .ok_or(ReconstructError::CoreCheck)?;
                        return super::super::dag::lookup_lemma_ref(lref, state, extra, ctx, rec)
                            .map(|(pf, _)| pf);
                    }
                }
            }
            if let Some(&(u_step_idx, ref d_orig)) = dunits.get(&key) {
                if req_lit.atom == d_orig.atom && step_pfs[u_step_idx].1.len() == 1 {
                    return fetch_sat_clause_pf(ctx, &step_pfs[u_step_idx].2, sk_len, state, rec);
                }
            }
        }
        let ix = ctx
            .hypotheses()
            .len()
            .checked_sub(1 + abs_lvl)
            .ok_or(ReconstructError::CoreCheck)?;
        let raw = rec.use_hypothesis_in(ctx, ix)?;
        return adapt_bar_sat_lit(ctx, req_lit, raw, eq_flipped, env, rec);
    }
    let &(u_step_idx, ref orig_lit) = dunits.get(&key).ok_or(ReconstructError::CoreCheck)?;
    let (u_pivot_idx, ref u_lits, ref u_ref) = step_pfs[u_step_idx];
    let raw = if u_lits.len() == 1 {
        fetch_sat_clause_pf(ctx, u_ref, sk_len, state, rec)?
    } else {
        // Lazy single-use multi-literal negative pivot: reconstruct `¬A` directly in `ctx`
        // (eliminating `UseHyp + ImpIntro + ImpElim` from the outer trail!).
        let u_piv = u_lits.get(u_pivot_idx).ok_or(ReconstructError::CoreCheck)?;
        let a_t = sat_atom_canonical(&u_piv.atom, arena, env);
        let a_sc = ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext_a = ctx.extend_hypothesis(a_sc.clone());
        let piv_key = (u_piv.positive, u_piv.atom.canonical_key());
        let mut args = Vec::with_capacity(u_lits.len());
        for (i, l) in u_lits.iter().enumerate() {
            if i == u_pivot_idx || (l.positive, l.atom.canonical_key()) == piv_key {
                let h = rec.use_hypothesis_in(&ext_a, 0)?;
                let eq_flipped = l.atom != u_piv.atom;
                args.push(adapt_bar_sat_lit(&ext_a, l, h, eq_flipped, env, rec)?);
            } else {
                args.push(resolve_bar_sat_lit(
                    &ext_a, l, step_pfs, hmap, dunits, sk_len, state, arena, env, rec,
                )?);
            }
        }
        let p_pf = fetch_sat_clause_pf(&ext_a, u_ref, sk_len, state, rec)?;
        let fal_i = apply_sat_clause_to_falsum(&ext_a, p_pf, u_lits, args, rec)?;
        rec.prove_not_intro_in(ctx, a_sc, fal_i)?
    };
    let eq_flipped = req_lit.atom != orig_lit.atom;
    if eq_flipped && req_lit.positive {
        if let SatAtom::Ground(FoAtom::Eq(gl, gr)) = &req_lit.atom {
            if let Some(lref) = state.flipped_diseq_lemmas.get(&(gl.clone(), gr.clone())) {
                let extra = ctx
                    .hypotheses()
                    .len()
                    .checked_sub(sk_len)
                    .ok_or(ReconstructError::CoreCheck)?;
                return super::super::dag::lookup_lemma_ref(lref, state, extra, ctx, rec)
                    .map(|(pf, _)| pf);
            }
        }
    }
    adapt_bar_sat_lit(ctx, req_lit, raw, eq_flipped, env, rec)
}

#[allow(clippy::too_many_arguments)]
fn prove_sat_chain_rec<G: Clone + Ord>(
    step_idx: usize,
    cur_ctx: &ProofContext<G>,
    step_pfs: &[(usize, Vec<SatLit>, SatClauseRef<G>)],
    direct_inline_depth: &[Option<usize>],
    hoist_flipped_unit: &[Option<SatLit>],
    confl_lits: &[SatLit],
    confl_ref: &SatClauseRef<G>,
    hyp_map: &mut HashMap<(bool, SatAtom), (usize, SatLit)>,
    direct_units: &mut HashMap<(bool, SatAtom), (usize, SatLit)>,
    sk_len: usize,
    state: &SkolemState<G>,
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if step_idx >= step_pfs.len() {
        let mut args = Vec::with_capacity(confl_lits.len());
        for l in confl_lits {
            args.push(resolve_bar_sat_lit(
                cur_ctx,
                l,
                step_pfs,
                hyp_map,
                direct_units,
                sk_len,
                state,
                arena,
                env,
                rec,
            )?);
        }
        let c_pf = fetch_sat_clause_pf(cur_ctx, confl_ref, sk_len, state, rec)?;
        return apply_sat_clause_to_falsum(cur_ctx, c_pf, confl_lits, args, rec);
    }

    let (pivot_idx, ref p_lits, ref p_ref) = step_pfs[step_idx];
    let piv = p_lits.get(pivot_idx).ok_or(ReconstructError::CoreCheck)?;
    let neg_piv = SatLit {
        positive: !piv.positive,
        atom: piv.atom.clone(),
    };
    let neg_key = (neg_piv.positive, neg_piv.atom.canonical_key());

    if hyp_map.contains_key(&neg_key) || direct_units.contains_key(&neg_key) {
        return prove_sat_chain_rec(
            step_idx + 1,
            cur_ctx,
            step_pfs,
            direct_inline_depth,
            hoist_flipped_unit,
            confl_lits,
            confl_ref,
            hyp_map,
            direct_units,
            sk_len,
            state,
            arena,
            env,
            rec,
        );
    }

    // Direct-inline 0-use pivots (any polarity/length), 1-literal units with `uses == 1` or
    // non-flipped direct lemma (`proj=[]`), and bounded single-use multi-literal negative pivots.
    if let Some(d_lim) = direct_inline_depth[step_idx] {
        if d_lim == 0 {
            return prove_sat_chain_rec(
                step_idx + 1,
                cur_ctx,
                step_pfs,
                direct_inline_depth,
                hoist_flipped_unit,
                confl_lits,
                confl_ref,
                hyp_map,
                direct_units,
                sk_len,
                state,
                arena,
                env,
                rec,
            );
        }
        direct_units.insert(neg_key.clone(), (step_idx, neg_piv));
        let res = prove_sat_chain_rec(
            step_idx + 1,
            cur_ctx,
            step_pfs,
            direct_inline_depth,
            hoist_flipped_unit,
            confl_lits,
            confl_ref,
            hyp_map,
            direct_units,
            sk_len,
            state,
            arena,
            env,
            rec,
        );
        direct_units.remove(&neg_key);
        return res;
    }

    // Multi-use flipped 1-literal equality unit (`uses > 1 && flipped_uses > 0`): build the
    // flipped proof ONCE in `cur_ctx` and bind it via `ImpIntro + ImpElim` in `hyp_map` (also
    // keeping direct unflipped access in `direct_units` when `p_ref` is a direct lemma), so
    // EVERY downstream use in EITHER orientation is a 1-node `UseHyp` with zero replay blowup!
    if let Some(ref flipped_lit) = hoist_flipped_unit[step_idx] {
        let raw_unit = fetch_sat_clause_pf(cur_ctx, p_ref, sk_len, state, rec)?;
        let flipped_pf = adapt_bar_sat_lit(cur_ctx, flipped_lit, raw_unit, true, env, rec)?;
        let flipped_sc = flipped_pf.statement().clone();
        let abs_lvl = cur_ctx.hypotheses().len();
        let ext_i = cur_ctx.extend_hypothesis(flipped_sc.clone());
        hyp_map.insert(neg_key.clone(), (abs_lvl, flipped_lit.clone()));
        let keep_direct = matches!(p_ref, SatClauseRef::Lemma(lref) if lref.proj.is_empty());
        if keep_direct {
            direct_units.insert(neg_key.clone(), (step_idx, neg_piv));
        }
        let fal_rest = prove_sat_chain_rec(
            step_idx + 1,
            &ext_i,
            step_pfs,
            direct_inline_depth,
            hoist_flipped_unit,
            confl_lits,
            confl_ref,
            hyp_map,
            direct_units,
            sk_len,
            state,
            arena,
            env,
            rec,
        );
        if keep_direct {
            direct_units.remove(&neg_key);
        }
        hyp_map.remove(&neg_key);
        let fal_rest = fal_rest?;
        let imp = rec.prove_imp_intro(flipped_sc, fal_rest)?;
        return rec.prove_imp_elim(imp, flipped_pf);
    }

    if piv.positive {
        let a_t = sat_atom_canonical(&piv.atom, arena, env);
        let a_sc = cur_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let abs_lvl = cur_ctx.hypotheses().len();
        let ext_i = cur_ctx.extend_hypothesis(a_sc.clone());
        hyp_map.insert(neg_key.clone(), (abs_lvl, neg_piv));
        let fal_rest = prove_sat_chain_rec(
            step_idx + 1,
            &ext_i,
            step_pfs,
            direct_inline_depth,
            hoist_flipped_unit,
            confl_lits,
            confl_ref,
            hyp_map,
            direct_units,
            sk_len,
            state,
            arena,
            env,
            rec,
        );
        hyp_map.remove(&neg_key);
        let fal_rest = fal_rest?;
        let not_a = rec.prove_not_intro_in(cur_ctx, a_sc, fal_rest)?;
        let piv_key = (piv.positive, piv.atom.canonical_key());
        let mut args = Vec::with_capacity(p_lits.len());
        for (i, l) in p_lits.iter().enumerate() {
            if i == pivot_idx || (l.positive, l.atom.canonical_key()) == piv_key {
                let eq_flipped = l.atom != piv.atom;
                args.push(adapt_bar_sat_lit(
                    cur_ctx,
                    l,
                    not_a.clone(),
                    eq_flipped,
                    env,
                    rec,
                )?);
            } else {
                args.push(resolve_bar_sat_lit(
                    cur_ctx,
                    l,
                    step_pfs,
                    hyp_map,
                    direct_units,
                    sk_len,
                    state,
                    arena,
                    env,
                    rec,
                )?);
            }
        }
        let p_pf = fetch_sat_clause_pf(cur_ctx, p_ref, sk_len, state, rec)?;
        apply_sat_clause_to_falsum(cur_ctx, p_pf, p_lits, args, rec)
    } else {
        let not_a = if p_lits.len() == 1 {
            fetch_sat_clause_pf(cur_ctx, p_ref, sk_len, state, rec)?
        } else {
            let a_t = sat_atom_canonical(&piv.atom, arena, env);
            let a_sc = cur_ctx
                .scoped_term(&a_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_a = cur_ctx.extend_hypothesis(a_sc.clone());
            let piv_key = (piv.positive, piv.atom.canonical_key());
            let mut args = Vec::with_capacity(p_lits.len());
            for (i, l) in p_lits.iter().enumerate() {
                if i == pivot_idx || (l.positive, l.atom.canonical_key()) == piv_key {
                    let h = rec.use_hypothesis_in(&ext_a, 0)?;
                    let eq_flipped = l.atom != piv.atom;
                    args.push(adapt_bar_sat_lit(&ext_a, l, h, eq_flipped, env, rec)?);
                } else {
                    args.push(resolve_bar_sat_lit(
                        &ext_a,
                        l,
                        step_pfs,
                        hyp_map,
                        direct_units,
                        sk_len,
                        state,
                        arena,
                        env,
                        rec,
                    )?);
                }
            }
            let p_pf = fetch_sat_clause_pf(&ext_a, p_ref, sk_len, state, rec)?;
            let fal_i = apply_sat_clause_to_falsum(&ext_a, p_pf, p_lits, args, rec)?;
            rec.prove_not_intro_in(cur_ctx, a_sc, fal_i)?
        };
        let not_a_sc = not_a.statement().clone();
        let abs_lvl = cur_ctx.hypotheses().len();
        let ext_i = cur_ctx.extend_hypothesis(not_a_sc.clone());
        hyp_map.insert(neg_key.clone(), (abs_lvl, neg_piv));
        let fal_rest = prove_sat_chain_rec(
            step_idx + 1,
            &ext_i,
            step_pfs,
            direct_inline_depth,
            hoist_flipped_unit,
            confl_lits,
            confl_ref,
            hyp_map,
            direct_units,
            sk_len,
            state,
            arena,
            env,
            rec,
        );
        hyp_map.remove(&neg_key);
        let fal_rest = fal_rest?;
        let imp = rec.prove_imp_intro(not_a_sc, fal_rest)?;
        rec.prove_imp_elim(imp, not_a)
    }
}
