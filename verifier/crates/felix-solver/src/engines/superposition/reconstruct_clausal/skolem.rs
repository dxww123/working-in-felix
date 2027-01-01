//! Open Skolem witnesses in dependency order and discharge the resulting local hypotheses.

mod congruence;
mod drinker;
mod hoist;
mod peers;
mod transport;

use super::dag::{reconstruct_refutation_dag, GroundClauseKey, GroundDagNode, LemmaRef};
use super::sequent::{adapt_bar_lit, apply_clause_to_falsum};
use crate::engines::superposition::calculus::{ClauseArena, SatAtom, SatLit};
use crate::engines::superposition::term::{
    CanonEnv, ClauseId, FoAtom, FoLit, FoTerm, SymKind, SymTable,
};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_kernel::{BuiltProof, ProofContext};
use hoist::ReadyEqualities;
use peers::open_one_skolem_with_peers;
use std::collections::{BTreeMap, HashMap};

/// Active Skolem elimination state inside `open_skolems_and_reconstruct`.
#[derive(Clone)]
pub(super) struct SkolemState<G> {
    pub(super) work: super::work::RebuildBudget,
    pub(super) ctx: ProofContext<G>,
    pub(super) opened_binders: usize,
    pub(super) added_hyps: usize,
    /// Maps each ground Skolem term -> binder level (`0..opened_binders`).
    pub(super) sk_level: BTreeMap<FoTerm, usize>,
    /// Maps each ground Skolem term -> hypothesis level (`0..added_hyps`) of its Drinker implication.
    pub(super) sk_drinker_hyp: BTreeMap<FoTerm, usize>,
    /// Maps `(earlier_sk, later_sk)` -> hypothesis level of `¬(args_eq_conj)` in the `≠` branch.
    pub(super) sk_neq_hyp: BTreeMap<(FoTerm, FoTerm), usize>,
    /// Maps a reused Skolem term `sk` -> `(canonical_rep, eq_conj_hyp_level)` proving
    /// `args(canonical_rep) == args(sk)`, enabling O(1) distinct-binder deduplication.
    pub(super) sk_eq_conj_hyp: BTreeMap<FoTerm, (FoTerm, usize)>,
    /// Already-reconstructed DAG lemmas hoisted into `ctx` (ground key -> `LemmaRef`),
    /// reused by congruence closure, outer DAG, and cross-branch `AvatarExport` sub-DAGs.
    pub(super) hoisted_lemmas: BTreeMap<GroundClauseKey, LemmaRef>,
    /// Hoisted closed `StepOrigin::UniversalLift` lemmas (`lift_cid -> hypothesis level`),
    /// proved once at root and instantiated via `ForallElim` on every `GroundInstance`.
    pub(super) hoisted_lifts: BTreeMap<ClauseId, usize>,
    /// Active distinctness guard hypotheses `(abs_hyp_level, pos_eq_lit)` inside a
    /// `UniversalLift` body reconstruction (empty everywhere else).
    pub(super) lift_guard_assumes: Vec<(usize, FoLit)>,
    /// Hoisted flipped ground disequalities `(l, r) -> LemmaRef` proving `¬(l = r)` once
    /// from an existing `¬(r = l)` unit (avoids repeated 5-node `prove_flipped_neg_eq` proofs).
    pub(super) flipped_diseq_lemmas: HashMap<(FoTerm, FoTerm), LemmaRef>,
}

impl<G: Clone + Ord> SkolemState<G> {
    pub(super) fn canon_env<'a>(&'a self, table: &'a SymTable<G>) -> CanonEnv<'a, G> {
        CanonEnv::new(table, &self.sk_level, self.opened_binders)
    }

    pub(super) fn hyp_ix_from_level(&self, level: usize, extra_hyps: usize) -> usize {
        extra_hyps + (self.added_hyps - 1 - level)
    }

    pub(super) fn ref_ctx_hyp_ix(&self, orig_ix: usize, extra_hyps: usize) -> usize {
        extra_hyps + self.added_hyps + orig_ix
    }
}

/// Context describing where `open_skolems_and_reconstruct` is running (either root refutation
/// or a branch-local `AvatarExport` sub-proof whose `assumed` hypotheses are already in scope).
pub(super) struct SkolemBranchCtx<'a> {
    pub(super) base_outer_depth: usize,
    pub(super) avatar_assumes: &'a HashMap<(bool, FoAtom), (usize, FoLit)>,
    pub(super) avatar_comp_assumes: &'a HashMap<u32, usize>,
    /// When reconstructing an `AvatarExport` with `!inner_lits.is_empty()`, closes
    /// `inner_pf : inner_lits` against the branch's `bar_lits` at `bar_base_lvl` to `Falsum`.
    pub(super) export_tail: Option<(&'a [SatLit], &'a [FoLit], usize)>,
}

/// Recursively open `sorted_skolems[idx..]` (handling any congruence peers via classical
/// case splits), then reconstruct `Falsum` inside the fully-opened `SkolemState`!
#[allow(clippy::too_many_arguments)]
pub(super) fn open_skolems_and_reconstruct<G: Clone + Ord>(
    idx: usize,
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
    if idx >= sorted_skolems.len() {
        // Every Drinker hyp, hoisted lemma, peer `local_cut`, and congruence split increments `added_hyps`.
        let outer_depth = branch_ctx
            .base_outer_depth
            .max(2 * state.added_hyps + 36);
        let (inner_pf, sub_depth) = reconstruct_refutation_dag(
            topo,
            arena,
            state,
            outer_depth,
            branch_ctx.avatar_assumes,
            branch_ctx.avatar_comp_assumes,
            table,
            rec,
        )?;
        if let Some((sat_lits, inner_lits, bar_base_lvl)) = branch_ctx.export_tail {
            let env = state.canon_env(table);
            let cur_len = state.ctx.hypotheses().len();
            let mut args = Vec::with_capacity(inner_lits.len());
            for il in inner_lits {
                let key = (il.positive, SatAtom::Ground(il.atom.canonical_eq_key()));
                let pos = sat_lits
                    .iter()
                    .position(|gl| (gl.positive, gl.atom.canonical_key()) == key)
                    .ok_or(ReconstructError::CoreCheck)?;
                let hyp_ix = cur_len
                    .checked_sub(1 + bar_base_lvl + pos)
                    .ok_or(ReconstructError::CoreCheck)?;
                let bar_pf = rec.use_hypothesis_in(&state.ctx, hyp_ix)?;
                let eq_flip = match (&sat_lits[pos].atom, &il.atom) {
                    (SatAtom::Ground(FoAtom::Eq(l1, r1)), FoAtom::Eq(l2, r2)) => {
                        !(l1 == l2 && r1 == r2) && l1 == r2 && r1 == l2
                    }
                    _ => false,
                };
                args.push(adapt_bar_lit(&state.ctx, il, bar_pf, eq_flip, &env, rec)?);
            }
            let pf = apply_clause_to_falsum(&state.ctx, inner_pf, inner_lits, args, rec)?;
            return Ok((pf, sub_depth + inner_lits.len() * 2 + 4));
        }
        return Ok((inner_pf, sub_depth));
    }

    // An equality that has just become available can close a disequality branch.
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
    if let Some(proof) = ready.refute_disequality(rec) {
        return Ok((proof, 8));
    }

    let sk_term = &sorted_skolems[idx];
    let FoTerm::App(sk_sym, sk_args) = sk_term else {
        return Err(ReconstructError::CoreCheck);
    };
    let SymKind::Skolem {
        ty: sk_ty,
        param_sorts,
        is_pos_exists,
        body_template,
    } = table.kind(*sk_sym)
    else {
        return Err(ReconstructError::CoreCheck);
    };
    let param_tys: Vec<felix_core::CoreType> = param_sorts
        .iter()
        .map(|&s| table.sort_type(s).clone())
        .collect();

    // Check if there are any earlier congruence peers for `sk_term` that require case-splitting.
    let peers: Vec<FoTerm> = peers_by_skolem
        .get(sk_term)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter(|p| state.sk_level.contains_key(p))
        .collect();

    open_one_skolem_with_peers(
        idx,
        sk_term,
        sk_ty,
        &param_tys,
        *is_pos_exists,
        body_template,
        sk_args,
        &peers,
        0,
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
    )
}

/// Open any fresh non-peer Drinker Skolems needed inside an `AvatarSplit` leaf (e.g.
/// an ancestor Skolem `sk(rigid_x)` depending on a split component's rigid binder) and
/// discharge them back to `Falsum` in `state.ctx`.
pub(super) fn open_skolems_for_leaf<G, F>(
    idx: usize,
    sorted_skolems: &[FoTerm],
    state: &SkolemState<G>,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
    leaf: &F,
) -> Result<(BuiltProof<G>, usize), ReconstructError>
where
    G: Clone + Ord,
    F: Fn(&SkolemState<G>, &mut ProofReconstructor<'_, G>) -> Result<(BuiltProof<G>, usize), ReconstructError>,
{
    if idx >= sorted_skolems.len() {
        return leaf(state, rec);
    }
    let sk_term = &sorted_skolems[idx];
    let FoTerm::App(sk_sym, sk_args) = sk_term else {
        return Err(ReconstructError::CoreCheck);
    };
    let SymKind::Skolem {
        ty: sk_ty,
        is_pos_exists,
        body_template,
        ..
    } = table.kind(*sk_sym)
    else {
        return Err(ReconstructError::CoreCheck);
    };
    let env = state.canon_env(table);
    let c_args: Vec<felix_core::CanonicalTerm<G>> =
        sk_args.iter().map(|a| env.to_canonical_term(a)).collect();
    // `ProtoTerm::instantiate` already shifts `&c_args` by `inner_binders = 1`!
    let body_in_ext = body_template.instantiate(&c_args, state.opened_binders, 1);

    let drinker_ex_pf = if *is_pos_exists {
        drinker::prove_drinker_exists(&state.ctx, sk_ty, &body_in_ext, rec)?
    } else {
        drinker::prove_drinker_forall(&state.ctx, sk_ty, &body_in_ext, rec)?
    };
    let felix_core::CanonicalTerm::Exists(_, drinker_body) = drinker_ex_pf.statement().term() else {
        return Err(ReconstructError::CoreCheck);
    };

    let ctx_b = state.ctx.extend_binder(sk_ty.clone());
    let drinker_body_sc = ctx_b
        .scoped_term(drinker_body)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ctx_bh = ctx_b.extend_hypothesis(drinker_body_sc.clone());

    let mut next_state = state.clone();
    next_state.ctx = ctx_bh;
    next_state.sk_level.insert(sk_term.clone(), state.opened_binders);
    next_state.opened_binders = state.opened_binders + 1;
    next_state
        .sk_drinker_hyp
        .insert(sk_term.clone(), state.added_hyps);
    next_state.added_hyps = state.added_hyps + 1;

    let (fal_in_bh, sub_depth) =
        open_skolems_for_leaf(idx + 1, sorted_skolems, &next_state, table, rec, leaf)?;
    let body_imp_fal = rec.prove_imp_intro(drinker_body_sc, fal_in_bh)?;
    let falsum_sc = state
        .ctx
        .scoped_term(&felix_core::CanonicalTerm::Falsum)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let pf = rec.prove_exists_elim_in(&state.ctx, drinker_ex_pf, falsum_sc, body_imp_fal)?;
    Ok((pf, sub_depth + 4))
}
