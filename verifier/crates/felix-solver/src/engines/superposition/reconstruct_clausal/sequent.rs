//! Encode clauses as curried implications and discharge their literal assumptions.

use crate::engines::superposition::calculus::{AvatarComp, ClauseArena, SatAtom, SatLit};
use crate::engines::superposition::term::{CanonEnv, FoLit, FoTerm, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::CanonicalTerm;
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Negated assumption formula `bar(L)` used by the Curried Classical Sequent encoding:
/// - `bar(+A) = ¬A`
/// - `bar(¬A) = A` (avoids double negation `¬¬A` and eliminates `DNE` nodes!)
fn bar_lit_term<G: Clone + Ord>(lit: &FoLit, env: &CanonEnv<'_, G>) -> CanonicalTerm<G> {
    let atom = env.to_canonical_atom(&lit.atom);
    if lit.positive {
        CanonicalTerm::Not(Arc::new(atom))
    } else {
        atom
    }
}

/// Curried classical sequent proposition representing a ground clause:
/// - `[]` -> `⊥`
/// - `[L]` -> `L` directly (`+A` -> `A`, `¬A` -> `¬A`, preserving direct 1-lit unit rules!)
/// - `[L0, ..., Lk-1]` (`k >= 2`) -> `bar(L0) → ... → bar(Lk-1) → ⊥`.
///
/// Compared to right-nested disjunctions (`L0 ∨ (L1 ∨ ...)`), proving a `k`-literal clause
/// costs `k` nodes instead of `8(k-1)+5` and using an `m`-literal clause costs `m` nodes
/// instead of `6(m-1)+1`.
pub(super) fn prove_clause_curried<G: Clone + Ord, F>(
    sub_ctx: &ProofContext<G>,
    target_lits: &[FoLit],
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
    derive_falsum: F,
) -> Result<BuiltProof<G>, ReconstructError>
where
    F: FnOnce(
        &ProofContext<G>,
        &[BuiltProof<G>],
        usize,
        &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError>,
{
    let k = target_lits.len();
    if k == 0 {
        return derive_falsum(sub_ctx, &[], 0, rec);
    }
    if k == 1 {
        let lit = &target_lits[0];
        let bar_t = bar_lit_term(lit, env);
        let bar_sc = sub_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(bar_sc.clone());
        let h0 = rec.use_hypothesis_in(&ext, 0)?;
        let fal = derive_falsum(&ext, &[h0], 1, rec)?;
        if lit.positive {
            let goal_t = env.to_canonical_lit(lit);
            let goal_sc = sub_ctx
                .scoped_term(&goal_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            return rec.prove_by_contradiction_in(sub_ctx, &goal_sc, fal);
        } else {
            return rec.prove_not_intro_in(sub_ctx, bar_sc, fal);
        }
    }

    let mut cur_ctx = sub_ctx.clone();
    let mut bar_scs = Vec::with_capacity(k);
    for lit in target_lits {
        let bar_t = bar_lit_term(lit, env);
        let bar_sc = cur_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        cur_ctx = cur_ctx.extend_hypothesis(bar_sc.clone());
        bar_scs.push(bar_sc);
    }
    let mut bar_pfs = Vec::with_capacity(k);
    for i in 0..k {
        bar_pfs.push(rec.use_hypothesis_in(&cur_ctx, k - 1 - i)?);
    }
    let mut pf = derive_falsum(&cur_ctx, &bar_pfs, k, rec)?;
    for bar_sc in bar_scs.into_iter().rev() {
        pf = rec.prove_imp_intro(bar_sc, pf)?;
    }
    Ok(pf)
}

/// Apply an encoded clause proof `clause_pf : enc(lits)` to proofs `bar_args[i] : bar(lits[i])`
/// to derive `⊥` in `sub_ctx` in `lits.len()` kernel nodes!
pub(super) fn apply_clause_to_falsum<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    clause_pf: BuiltProof<G>,
    lits: &[FoLit],
    bar_args: Vec<BuiltProof<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if lits.is_empty() {
        return Ok(clause_pf);
    }
    if lits.len() == 1 {
        let arg = bar_args
            .into_iter()
            .next()
            .ok_or(ReconstructError::CoreCheck)?;
        return if lits[0].positive {
            rec.prove_not_elim_in(sub_ctx, clause_pf, arg)
        } else {
            rec.prove_not_elim_in(sub_ctx, arg, clause_pf)
        };
    }
    let mut pf = clause_pf;
    for arg in bar_args {
        pf = rec.prove_imp_elim(pf, arg)?;
    }
    Ok(pf)
}

/// Convert `pf_neg_rl : ¬(r = l)` into `¬(l = r)` when an equality literal was flipped.
pub(super) fn prove_flipped_neg_eq<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    pos_eq_lit: &FoLit,
    pf_neg_rl: BuiltProof<G>,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let eq_lr_t = env.to_canonical_atom(&pos_eq_lit.atom);
    let eq_lr_sc = sub_ctx
        .scoped_term(&eq_lr_t)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ext = sub_ctx.extend_hypothesis(eq_lr_sc.clone());
    let h_lr = rec.use_hypothesis_in(&ext, 0)?;
    let h_rl = rec.prove_symm_in(&ext, h_lr)?;
    let fal = rec.prove_not_elim_in(&ext, h_rl, pf_neg_rl.weaken_hypotheses(1))?;
    rec.prove_not_intro_in(sub_ctx, eq_lr_sc, fal)
}

/// Adapt `child_bar_pf : bar(child_lit)` into `bar(parent_lit)` (zero nodes unless `eq_flipped`!).
pub(super) fn adapt_bar_lit<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    parent_lit: &FoLit,
    child_bar_pf: BuiltProof<G>,
    eq_flipped: bool,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if !eq_flipped {
        return Ok(child_bar_pf);
    }
    if parent_lit.positive {
        prove_flipped_neg_eq(sub_ctx, parent_lit, child_bar_pf, env, rec)
    } else {
        // `parent_lit` is `¬(l = r)` so `bar(parent_lit)` is `l = r`, and `child_bar_pf` is `r = l`.
        rec.prove_symm_in(sub_ctx, child_bar_pf)
    }
}

/// Encode a canonical non-ground AVATAR component `C(x_0..x_{m-1})` as its closed universal
/// curried sequent formula `∀x_0:T_0 ... ∀x_{m-1}:T_{m-1}. enc(C)` inside `env`.
pub(super) fn comp_canonical_formula<G: Clone + Ord>(
    comp: &AvatarComp,
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    let m = comp.var_sorts.len();
    let mut ext_sk_level = env.sk_level.clone();
    for (j, &sort) in comp.var_sorts.iter().enumerate() {
        ext_sk_level.insert(
            FoTerm::Var(VarId::new(j as u32, sort)),
            env.opened_binders + j,
        );
    }
    let ext_env = CanonEnv::new(env.table, &ext_sk_level, env.opened_binders + m);
    let mut body = if comp.lits.is_empty() {
        CanonicalTerm::Falsum
    } else if comp.lits.len() == 1 {
        ext_env.to_canonical_lit(&comp.lits[0])
    } else {
        let mut acc = CanonicalTerm::Falsum;
        for lit in comp.lits.iter().rev() {
            acc = CanonicalTerm::Imp(Arc::new(bar_lit_term(lit, &ext_env)), Arc::new(acc));
        }
        acc
    };
    for &sort in comp.var_sorts.iter().rev() {
        body = CanonicalTerm::Forall(env.table.sort_type(sort).clone(), Arc::new(body));
    }
    body
}

pub(super) fn sat_atom_canonical<G: Clone + Ord>(
    atom: &SatAtom,
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    match atom {
        SatAtom::Ground(a) => env.to_canonical_atom(a),
        SatAtom::Comp(id) => comp_canonical_formula(&arena.avatar_comps[*id as usize], env),
    }
}

pub(super) fn bar_sat_lit_term<G: Clone + Ord>(
    lit: &SatLit,
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    let atom = sat_atom_canonical(&lit.atom, arena, env);
    if lit.positive {
        CanonicalTerm::Not(Arc::new(atom))
    } else {
        atom
    }
}

pub(super) fn to_canonical_sat_lit<G: Clone + Ord>(
    lit: &SatLit,
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    let atom = sat_atom_canonical(&lit.atom, arena, env);
    if lit.positive {
        atom
    } else {
        CanonicalTerm::Not(Arc::new(atom))
    }
}

pub(super) fn prove_clause_curried_no_bars<G: Clone + Ord, F>(
    sub_ctx: &ProofContext<G>,
    target_lits: &[FoLit],
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
    derive_falsum: F,
) -> Result<BuiltProof<G>, ReconstructError>
where
    F: FnOnce(
        &ProofContext<G>,
        usize,
        &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError>,
{
    let k = target_lits.len();
    if k == 0 {
        return derive_falsum(sub_ctx, 0, rec);
    }
    if k == 1 {
        let lit = &target_lits[0];
        let bar_t = bar_lit_term(lit, env);
        let bar_sc = sub_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(bar_sc.clone());
        let fal = derive_falsum(&ext, 1, rec)?;
        if lit.positive {
            let goal_t = env.to_canonical_lit(lit);
            let goal_sc = sub_ctx
                .scoped_term(&goal_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            return rec.prove_by_contradiction_in(sub_ctx, &goal_sc, fal);
        } else {
            return rec.prove_not_intro_in(sub_ctx, bar_sc, fal);
        }
    }
    let mut cur_ctx = sub_ctx.clone();
    let mut bar_scs = Vec::with_capacity(k);
    for lit in target_lits {
        let bar_t = bar_lit_term(lit, env);
        let bar_sc = cur_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        cur_ctx = cur_ctx.extend_hypothesis(bar_sc.clone());
        bar_scs.push(bar_sc);
    }
    let mut pf = derive_falsum(&cur_ctx, k, rec)?;
    for bar_sc in bar_scs.into_iter().rev() {
        pf = rec.prove_imp_intro(bar_sc, pf)?;
    }
    Ok(pf)
}

pub(super) fn prove_sat_clause_curried_no_bars<G: Clone + Ord, F>(
    sub_ctx: &ProofContext<G>,
    target_lits: &[SatLit],
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
    derive_falsum: F,
) -> Result<BuiltProof<G>, ReconstructError>
where
    F: FnOnce(
        &ProofContext<G>,
        usize,
        &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError>,
{
    let k = target_lits.len();
    if k == 0 {
        return derive_falsum(sub_ctx, 0, rec);
    }
    if k == 1 {
        let lit = &target_lits[0];
        let bar_t = bar_sat_lit_term(lit, arena, env);
        let bar_sc = sub_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(bar_sc.clone());
        let fal = derive_falsum(&ext, 1, rec)?;
        if lit.positive {
            let goal_t = to_canonical_sat_lit(lit, arena, env);
            let goal_sc = sub_ctx
                .scoped_term(&goal_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            return rec.prove_by_contradiction_in(sub_ctx, &goal_sc, fal);
        } else {
            return rec.prove_not_intro_in(sub_ctx, bar_sc, fal);
        }
    }
    let mut cur_ctx = sub_ctx.clone();
    let mut bar_scs = Vec::with_capacity(k);
    for lit in target_lits {
        let bar_t = bar_sat_lit_term(lit, arena, env);
        let bar_sc = cur_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        cur_ctx = cur_ctx.extend_hypothesis(bar_sc.clone());
        bar_scs.push(bar_sc);
    }
    let mut pf = derive_falsum(&cur_ctx, k, rec)?;
    for bar_sc in bar_scs.into_iter().rev() {
        pf = rec.prove_imp_intro(bar_sc, pf)?;
    }
    Ok(pf)
}

pub(super) fn prove_sat_clause_curried<G: Clone + Ord, F>(
    sub_ctx: &ProofContext<G>,
    target_lits: &[SatLit],
    arena: &ClauseArena,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
    derive_falsum: F,
) -> Result<BuiltProof<G>, ReconstructError>
where
    F: FnOnce(
        &ProofContext<G>,
        &[BuiltProof<G>],
        usize,
        &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError>,
{
    let k = target_lits.len();
    if k == 0 {
        return derive_falsum(sub_ctx, &[], 0, rec);
    }
    if k == 1 {
        let lit = &target_lits[0];
        let bar_t = bar_sat_lit_term(lit, arena, env);
        let bar_sc = sub_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(bar_sc.clone());
        let h0 = rec.use_hypothesis_in(&ext, 0)?;
        let fal = derive_falsum(&ext, &[h0], 1, rec)?;
        if lit.positive {
            let goal_t = to_canonical_sat_lit(lit, arena, env);
            let goal_sc = sub_ctx
                .scoped_term(&goal_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            return rec.prove_by_contradiction_in(sub_ctx, &goal_sc, fal);
        } else {
            return rec.prove_not_intro_in(sub_ctx, bar_sc, fal);
        }
    }

    let mut cur_ctx = sub_ctx.clone();
    let mut bar_scs = Vec::with_capacity(k);
    for lit in target_lits {
        let bar_t = bar_sat_lit_term(lit, arena, env);
        let bar_sc = cur_ctx
            .scoped_term(&bar_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        cur_ctx = cur_ctx.extend_hypothesis(bar_sc.clone());
        bar_scs.push(bar_sc);
    }
    let mut bar_pfs = Vec::with_capacity(k);
    for i in 0..k {
        bar_pfs.push(rec.use_hypothesis_in(&cur_ctx, k - 1 - i)?);
    }
    let mut pf = derive_falsum(&cur_ctx, &bar_pfs, k, rec)?;
    for bar_sc in bar_scs.into_iter().rev() {
        pf = rec.prove_imp_intro(bar_sc, pf)?;
    }
    Ok(pf)
}

pub(super) fn apply_sat_clause_to_falsum<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    clause_pf: BuiltProof<G>,
    lits: &[SatLit],
    bar_args: Vec<BuiltProof<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if lits.is_empty() {
        return Ok(clause_pf);
    }
    if lits.len() == 1 {
        let arg = bar_args
            .into_iter()
            .next()
            .ok_or(ReconstructError::CoreCheck)?;
        return if lits[0].positive {
            rec.prove_not_elim_in(sub_ctx, clause_pf, arg)
        } else {
            rec.prove_not_elim_in(sub_ctx, arg, clause_pf)
        };
    }
    let mut pf = clause_pf;
    for arg in bar_args {
        pf = rec.prove_imp_elim(pf, arg)?;
    }
    Ok(pf)
}

pub(super) fn adapt_bar_sat_lit<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    parent_lit: &SatLit,
    child_bar_pf: BuiltProof<G>,
    eq_flipped: bool,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if !eq_flipped {
        return Ok(child_bar_pf);
    }
    match &parent_lit.atom {
        SatAtom::Ground(a) => adapt_bar_lit(
            sub_ctx,
            &FoLit {
                positive: parent_lit.positive,
                atom: a.clone(),
            },
            child_bar_pf,
            true,
            env,
            rec,
        ),
        SatAtom::Comp(_) => Ok(child_bar_pf),
    }
}
