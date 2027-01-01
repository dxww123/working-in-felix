//! Grounded refutation DAG reconstruction from `superposition` back into
//! `felix-kernel::BuiltProof<G>` via `ProofReconstructor`.
//!
//! Capabilities:
//! - Full choice-free Skolem elimination via **Drinker's Paradox**
//!   (`∃x. ((∃y. Φ(y)) → Φ(x))` for `+∃` and `∃x. (Ψ(x) → ∀y. Ψ(y))` for `-∀`)
//!   combined with on-demand finite congruence case splitting when equality
//!   rewriting descends into arguments of a Skolem function.
//! - Zero-overhead Plaisted–Greenbaum / Tseitin definition reconstruction
//!   (each `def_k(t̄)` expands directly to its defining proposition `rhs(t̄)`).
//! - Deterministic `CnfStep`-guided input clause reconstruction (no backtracking).
//! - DAG-memoized clause reconstruction so shared clauses are built once.

pub(super) mod dag;
mod ground;
mod inference;
mod rewrite;
mod schedule;
mod sequent;
mod skolem;
mod spines;
mod topology;
mod work;

use crate::engines::BudgetTracker;

use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
use crate::engines::superposition::cnf::OuterWrapper;
use crate::engines::superposition::term::{
    ClauseId, DynamicSym, FoAtom, FoLit, FoSubst, FoTerm, SymTable, VarId,
};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::ScopedCheckedCore;
use felix_kernel::{BuiltProof, ProofContext};
use schedule::{build_chordal_peers, GroundPlan};
use skolem::{open_skolems_and_reconstruct, SkolemBranchCtx, SkolemState};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const MAX_SKOLEM_CONG_SPLITS: usize = 8;

/// Reconstruct a refutation `ref_ctx ⊢ Falsum` from `empty_clause` without unwinding `wrappers`.
pub(super) fn reconstruct_refutation_in_ctx<G: Clone + Ord>(
    empty_clause: ClauseId,
    arena: &ClauseArena,
    ref_ctx: &ProofContext<G>,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<BuiltProof<G>, ReconstructError> {
    let mut local_table;
    let eff_table = if arena.dynamic_syms.is_empty() {
        table
    } else {
        local_table = table.clone();
        for (sym, dsym) in &arena.dynamic_syms {
            let got = match dsym {
                DynamicSym::Alias(target) => local_table.intern_alias(target.clone()),
                DynamicSym::PredCtxLam {
                    ret_sort,
                    dom_sort,
                    param_sorts,
                    target,
                } => local_table
                    .intern_dynamic_pred_ctx_lam(*ret_sort, *dom_sort, param_sorts, target)
                    .ok_or(ReconstructError::CoreCheck)?,
                DynamicSym::LamProto(spec) => local_table
                    .intern_dynamic_lam_proto(spec)
                    .ok_or(ReconstructError::CoreCheck)?,
            };
            if got != *sym {
                return Err(ReconstructError::CoreCheck);
            }
        }
        &local_table
    };
    let GroundPlan {
        topo,
        sorted_skolems,
        direct_peers_by_skolem,
        rewrite_pairs,
        ready_at,
        used_lifts,
    } = GroundPlan::collect(empty_clause, arena, eff_table)?;

    let mut root_state = SkolemState {
        work: work::RebuildBudget::new(budget),
        ctx: ref_ctx.clone(),
        opened_binders: 0,
        added_hyps: 0,
        sk_level: BTreeMap::new(),
        sk_drinker_hyp: BTreeMap::new(),
        sk_neq_hyp: BTreeMap::new(),
        sk_eq_conj_hyp: BTreeMap::new(),
        hoisted_lemmas: BTreeMap::new(),
        hoisted_lifts: BTreeMap::new(),
        lift_guard_assumes: Vec::new(),
        flipped_diseq_lemmas: HashMap::new(),
    };

    // Hoist each referenced `UniversalLift` lemma ONCE at root as a closed `Forall`-quantified
    // `Cut` hypothesis (ascending `ClauseId` order guarantees nested lift dependencies come first).
    let mut lift_cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> =
        Vec::with_capacity(used_lifts.len());
    let mut lift_ok = true;
    let mut lift_err: Option<ReconstructError> = None;
    for lift_cid in used_lifts {
        match hoist_universal_lift(lift_cid, arena, &mut root_state, lift_cuts.len(), eff_table, rec) {
            Ok((stmt, pf)) => lift_cuts.push((stmt, pf)),
            Err(e) => {
                lift_ok = false;
                lift_err = Some(e);
                break;
            }
        }
    }

    let result = if !lift_ok {
        Err(lift_err.unwrap_or(ReconstructError::CoreCheck))
    } else {
        let empty_assumes: HashMap<(bool, FoAtom), (usize, FoLit)> = HashMap::new();
        let empty_comp_assumes: HashMap<u32, usize> = HashMap::new();
        let root_branch_ctx = SkolemBranchCtx {
            base_outer_depth: 0,
            avatar_assumes: &empty_assumes,
            avatar_comp_assumes: &empty_comp_assumes,
            export_tail: None,
        };
        let mut trial_rec = (!rewrite_pairs.is_empty()).then(|| rec.clone());
        let direct_res = open_skolems_and_reconstruct(
            0,
            &sorted_skolems,
            &direct_peers_by_skolem,
            MAX_SKOLEM_CONG_SPLITS,
            &root_state,
            &topo,
            &ready_at,
            &root_branch_ctx,
            arena,
            eff_table,
            trial_rec.as_mut().unwrap_or(rec),
        );
        let sk_res = match direct_res {
            Ok((pf, _)) => {
                if let Some(tr) = trial_rec {
                    *rec = tr;
                }
                Ok(pf)
            }
            Err(ReconstructError::CoreCheck) if !rewrite_pairs.is_empty() => {
                let chordal_peers = build_chordal_peers(&sorted_skolems, &rewrite_pairs);
                if chordal_peers == direct_peers_by_skolem {
                    Err(ReconstructError::CoreCheck)
                } else {
                    open_skolems_and_reconstruct(
                        0,
                        &sorted_skolems,
                        &chordal_peers,
                        MAX_SKOLEM_CONG_SPLITS,
                        &root_state,
                        &topo,
                        &ready_at,
                        &root_branch_ctx,
                        arena,
                        eff_table,
                        rec,
                    )
                    .map(|(pf, _)| pf)
                }
            }
            Err(e) => Err(e),
        };
        sk_res.and_then(|mut cur_pf| {
            for (stmt, pf_k) in lift_cuts.into_iter().rev() {
                let imp = rec.prove_imp_intro(stmt, cur_pf)?;
                cur_pf = rec.prove_imp_elim(imp, pf_k)?;
            }
            Ok(cur_pf)
        })
    };
    root_state.work.finish(budget);
    result
}

/// Prove one closed `StepOrigin::UniversalLift` lemma in `cur_state.ctx` by opening `vars.len()`
/// rigid binders, reconstructing `inner_root` under its distinctness guard hypotheses, closing
/// with `ForallIntro`, and binding the resulting theorem as a single `Cut` hypothesis on `cur_state`.
fn hoist_universal_lift<G: Clone + Ord>(
    lift_cid: ClauseId,
    arena: &ClauseArena,
    cur_state: &mut SkolemState<G>,
    cuts_so_far: usize,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(ScopedCheckedCore<G>, BuiltProof<G>), ReconstructError> {
    let lift_cl = arena.get(lift_cid);
    let StepOrigin::UniversalLift {
        vars,
        guard_count,
        inner_root,
    } = &lift_cl.origin
    else {
        return Err(ReconstructError::CoreCheck);
    };
    if *guard_count > lift_cl.lits.len() {
        return Err(ReconstructError::CoreCheck);
    }
    let mut next_state = cur_state.clone();
    let mut binder_ctxs = Vec::with_capacity(vars.len());
    let mut lift_subst = FoSubst::new();
    for &v in vars {
        let ty = table.sort_type(v.sort()).clone();
        let lvl = next_state.opened_binders;
        let rigid = VarId::rigid_binder(lvl as u32, v.sort());
        binder_ctxs.push((next_state.ctx.clone(), ty.clone()));
        next_state.ctx = next_state.ctx.extend_binder(ty);
        next_state.opened_binders += 1;
        next_state.sk_level.insert(FoTerm::Var(rigid), lvl);
        lift_subst.bind(v, FoTerm::Var(rigid));
    }
    let inst_lits: Vec<FoLit> = lift_cl
        .lits
        .iter()
        .map(|l| lift_subst.apply_lit(l))
        .collect();
    let mut sub_visited = BTreeSet::new();
    let mut sub_topo = Vec::new();
    let mut sub_scan = topology::SkolemScan::default();
    topology::collect_refutation_topo_and_skolems(
        *inner_root,
        &lift_subst,
        arena,
        table,
        &mut sub_visited,
        &mut sub_topo,
        &mut sub_scan,
    )?;
    if !sub_scan.skolems.is_empty() {
        return Err(ReconstructError::CoreCheck);
    }
    let outer_depth = 2 * cuts_so_far + 2 * cur_state.added_hyps + vars.len() + 24;
    let next_env = next_state.canon_env(table);
    let inner_pf = sequent::prove_clause_curried(
        &next_state.ctx,
        &inst_lits,
        &next_env,
        rec,
        |ext, bar_lits, sh, rec| {
            let ext_len = ext.hypotheses().len();
            let mut leaf_state = next_state.clone();
            leaf_state.ctx = ext.clone();
            leaf_state.added_hyps += sh;
            leaf_state.lift_guard_assumes = (0..*guard_count)
                .map(|k| (ext_len - sh + k, inst_lits[k].clone()))
                .collect();
            let empty_assumes = HashMap::new();
            let empty_comp_assumes = HashMap::new();
            let (c_pf, _) = dag::reconstruct_refutation_dag(
                &sub_topo,
                arena,
                &leaf_state,
                outer_depth.saturating_add(sh + 8),
                &empty_assumes,
                &empty_comp_assumes,
                table,
                rec,
            )?;
            let args = bar_lits[*guard_count..].to_vec();
            sequent::apply_clause_to_falsum(ext, c_pf, &inst_lits[*guard_count..], args, rec)
        },
    )?;
    let mut phi_pf = inner_pf;
    for (outer_c, ty) in binder_ctxs.into_iter().rev() {
        phi_pf = rec.prove_forall_intro_in(&outer_c, ty, phi_pf)?;
    }
    let stmt = phi_pf.statement().clone();
    cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
    let lvl = cur_state.added_hyps;
    cur_state.added_hyps += 1;
    cur_state.hoisted_lifts.insert(lift_cid, lvl);
    Ok((stmt, phi_pf))
}

/// Unwind outer ND frames in reverse order back to `problem.ctx`.
pub(super) fn unwind_outer_wrappers<G: Clone + Ord>(
    mut cur_pf: BuiltProof<G>,
    wrappers: &[OuterWrapper<G>],
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    for wrapper in wrappers.iter().rev() {
        cur_pf = match wrapper {
            OuterWrapper::ByContradiction { outer_ctx, goal } => {
                rec.prove_by_contradiction_in(outer_ctx, goal, cur_pf)?
            }
            OuterWrapper::NotIntro { outer_ctx, premise } => {
                rec.prove_not_intro_in(outer_ctx, premise.clone(), cur_pf)?
            }
            OuterWrapper::ImpIntro { premise } => rec.prove_imp_intro(premise.clone(), cur_pf)?,
            OuterWrapper::ForallIntro { outer_ctx, ty } => {
                rec.prove_forall_intro_in(outer_ctx, ty.clone(), cur_pf)?
            }
            OuterWrapper::ExistsElim {
                outer_ctx,
                hyp_ix,
                body,
                goal_before,
            } => {
                let ex_pf = rec.use_hypothesis_in(outer_ctx, *hyp_ix)?;
                let body_imp = rec.prove_imp_intro(body.clone(), cur_pf)?;
                rec.prove_exists_elim_in(outer_ctx, ex_pf, goal_before.clone(), body_imp)?
            }
        };
    }
    Ok(cur_pf)
}

/// Reconstruct the complete `BuiltProof<G>` for `problem.goal` from a refutation
/// `empty_clause` inside `ref_ctx` and its peeled `OuterWrapper`s.
pub(super) fn reconstruct_refutation<G: Clone + Ord>(
    empty_clause: ClauseId,
    arena: &ClauseArena,
    ref_ctx: &ProofContext<G>,
    wrappers: &[OuterWrapper<G>],
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<BuiltProof<G>, ReconstructError> {
    let cur_pf = reconstruct_refutation_in_ctx(empty_clause, arena, ref_ctx, table, rec, budget)?;
    unwind_outer_wrappers(cur_pf, wrappers, rec)
}
