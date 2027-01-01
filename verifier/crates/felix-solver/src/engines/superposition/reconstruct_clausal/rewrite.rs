//! Transport literal proofs across term rewrites, including paths below Skolem symbols.

use super::ground::atom_arg;
use super::skolem::SkolemState;
use crate::engines::superposition::term::{CanonEnv, FoLit, FoTerm, SymTable};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::CanonicalTerm;
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Given `oriented_eq_pf : l = r` and `child_bar_after : bar(after_lit)`, derive `bar(tgt_lit)`
/// in `ext`, lifting through any Skolem terms along `path`.
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_bar_from_rewritten<G: Clone + Ord>(
    ext: &ProofContext<G>,
    tgt_lit: &FoLit,
    after_lit: &FoLit,
    child_bar_after: BuiltProof<G>,
    oriented_eq_pf: BuiltProof<G>,
    arg_index: usize,
    path: &[usize],
    env: &CanonEnv<'_, G>,
    state: &SkolemState<G>,
    extra_hyps: usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let tgt_t = env.to_canonical_lit(tgt_lit);
    let tgt_sc = ext
        .scoped_term(&tgt_t)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ext_t = ext.extend_hypothesis(tgt_sc.clone());
    let h_tgt = rec.use_hypothesis_in(&ext_t, 0)?;
    let rewritten_pf = prove_lit_rewrite_in(
        &ext_t,
        tgt_lit,
        after_lit,
        h_tgt,
        oriented_eq_pf.weaken_hypotheses(1),
        arg_index,
        path,
        env,
        state,
        extra_hyps + 1,
        rec,
    )?;
    let fal = if tgt_lit.positive {
        rec.prove_not_elim_in(&ext_t, rewritten_pf, child_bar_after.weaken_hypotheses(1))?
    } else {
        rec.prove_not_elim_in(&ext_t, child_bar_after.weaken_hypotheses(1), rewritten_pf)?
    };
    if tgt_lit.positive {
        rec.prove_not_intro_in(ext, tgt_sc, fal)
    } else {
        let atom_t = env.to_canonical_atom(&tgt_lit.atom);
        let atom_sc = ext
            .scoped_term(&atom_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        rec.prove_by_contradiction_in(ext, &atom_sc, fal)
    }
}

/// Prove `to_canon(before) = to_canon(after)` given `eq_pf : sub_before = sub_after` at `path`
/// inside `before`, lifting through any Skolem terms along `path` via `state.sk_neq_hyp`.
#[allow(clippy::too_many_arguments)]
fn prove_term_eq_through_skolem<G: Clone + Ord>(
    before: &FoTerm,
    after: &FoTerm,
    path: &[usize],
    eq_pf: BuiltProof<G>,
    b_ctx: &ProofContext<G>,
    env: &CanonEnv<'_, G>,
    state: &SkolemState<G>,
    extra_hyps: usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if path.is_empty() {
        return Ok(eq_pf);
    }
    let before_c = env.to_canonical_term(before);
    let after_c = env.to_canonical_term(after);
    if before_c == after_c {
        let sc = b_ctx
            .scoped_term(&before_c)
            .map_err(|_| ReconstructError::CoreCheck)?;
        return rec.prove_refl(&sc);
    }
    let (FoTerm::App(f1, a1), FoTerm::App(f2, a2)) = (before, after) else {
        return Err(ReconstructError::CoreCheck);
    };
    if f1 != f2 || a1.len() != a2.len() {
        return Err(ReconstructError::CoreCheck);
    }
    let idx = path[0];
    if idx >= a1.len() {
        return Err(ReconstructError::CoreCheck);
    }
    let child_eq = prove_term_eq_through_skolem(
        &a1[idx],
        &a2[idx],
        &path[1..],
        eq_pf,
        b_ctx,
        env,
        state,
        extra_hyps,
        rec,
    )?;

    if env.table.is_skolem(*f1) {
        // Check which direction `(peer, cur)` is stored in `state.sk_neq_hyp`.
        let (peer, cur, flip_child) =
            if let Some(&lvl) = state.sk_neq_hyp.get(&(before.clone(), after.clone())) {
                (before, after, (false, lvl))
            } else if let Some(&lvl) = state.sk_neq_hyp.get(&(after.clone(), before.clone())) {
                (after, before, (true, lvl))
            } else {
                return Err(ReconstructError::CoreCheck);
            };
        let (flipped, neq_level) = flip_child;
        let aligned_child_eq = if flipped {
            rec.prove_symm_in(b_ctx, child_eq)?
        } else {
            child_eq
        };
        let (FoTerm::App(_, p_args), FoTerm::App(_, c_args)) = (peer, cur) else {
            return Err(ReconstructError::CoreCheck);
        };
        let mut arg_eq_pfs = Vec::with_capacity(p_args.len());
        for (i, (pa, _ca)) in p_args.iter().zip(c_args.iter()).enumerate() {
            if i == idx {
                arg_eq_pfs.push(aligned_child_eq.clone());
            } else {
                let pa_sc = b_ctx
                    .scoped_term(&env.to_canonical_term(pa))
                    .map_err(|_| ReconstructError::CoreCheck)?;
                arg_eq_pfs.push(rec.prove_refl(&pa_sc)?);
            }
        }
        // Combine into right-nested conjunction matching `args_eq_conj`.
        let mut conj_pf = arg_eq_pfs.pop().ok_or(ReconstructError::CoreCheck)?;
        while let Some(prev) = arg_eq_pfs.pop() {
            conj_pf = rec.prove_and_intro(prev, conj_pf)?;
        }
        let neq_pf =
            rec.use_hypothesis_in(b_ctx, state.hyp_ix_from_level(neq_level, extra_hyps))?;
        let fal = rec.prove_not_elim_in(b_ctx, conj_pf, neq_pf)?;
        let target_ty = env.term_core_type(before);
        let target_eq_sc = b_ctx
            .scoped_term(&CanonicalTerm::Eq(
                target_ty,
                Arc::new(before_c),
                Arc::new(after_c),
            ))
            .map_err(|_| ReconstructError::CoreCheck)?;
        return rec.prove_ex_falso(fal, &target_eq_sc);
    }

    // Ordinary `Original` / `HoApp` / `TypedTemplate` symbol: lift via `prove_subst_eq_in`.
    let before_ty = env.term_core_type(before);
    let before_sc = b_ctx
        .scoped_term(&before_c)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let refl = rec.prove_refl(&before_sc)?;
    let shifted_before = felix_core::shift_canonical(1, 0, &before_c);
    let rhs_with_hole = env
        .to_canonical_term_with_hole(before, &[idx])
        .ok_or(ReconstructError::CoreCheck)?;
    let pred_body = CanonicalTerm::Eq(
        before_ty.clone(),
        Arc::new(shifted_before),
        Arc::new(rhs_with_hole),
    );
    let target = CanonicalTerm::Eq(before_ty, Arc::new(before_c), Arc::new(after_c));
    rec.prove_subst_eq_in(b_ctx, refl, child_eq, &pred_body, &target)
}

/// Find the outermost prefix of `path` inside `term` that lands on a Skolem symbol.
fn outermost_skolem_prefix<'a, G: Clone + Ord>(
    term: &FoTerm,
    path: &'a [usize],
    table: &SymTable<G>,
) -> Option<&'a [usize]> {
    let mut cur = term;
    for (depth, &step) in path.iter().enumerate() {
        if let FoTerm::App(sym, args) = cur {
            if table.is_skolem(*sym) {
                return Some(&path[..depth]);
            }
            cur = args.get(step)?;
        } else {
            return None;
        }
    }
    None
}

fn subterm_at<'a>(mut term: &'a FoTerm, path: &[usize]) -> Option<&'a FoTerm> {
    for &idx in path {
        match term {
            FoTerm::App(_, args) => term = args.get(idx)?,
            FoTerm::Var(_) => return None,
        }
    }
    Some(term)
}

/// Rewrite `tgt_lit_pf : tgt_lit` into `after_lit` using `oriented_eq_pf` at `(arg_index, path)`,
/// transparently lifting through any Skolem symbols along `path`.
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_lit_rewrite_in<G: Clone + Ord>(
    b_ctx: &ProofContext<G>,
    tgt_lit: &FoLit,
    after_lit: &FoLit,
    tgt_lit_pf: BuiltProof<G>,
    oriented_eq_pf: BuiltProof<G>,
    arg_index: usize,
    path: &[usize],
    env: &CanonEnv<'_, G>,
    state: &SkolemState<G>,
    extra_hyps: usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let rewritten_prop = env.to_canonical_lit(after_lit);
    if tgt_lit_pf.statement().term() == &rewritten_prop {
        return Ok(tgt_lit_pf);
    }

    // Fast path: no Skolem symbol along `path`.
    if let Some(pred_body) = env.to_canonical_lit_with_hole(tgt_lit, arg_index, path) {
        return rec.prove_subst_eq_in(
            b_ctx,
            tgt_lit_pf,
            oriented_eq_pf,
            &pred_body,
            &rewritten_prop,
        );
    }

    // Skolem-lift path: lift `oriented_eq_pf` up to the outermost Skolem along `path`.
    let before_root = atom_arg(&tgt_lit.atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
    let after_root = atom_arg(&after_lit.atom, arg_index).ok_or(ReconstructError::CoreCheck)?;
    let sk_prefix =
        outermost_skolem_prefix(before_root, path, env.table).ok_or(ReconstructError::CoreCheck)?;
    let sk_before = subterm_at(before_root, sk_prefix).ok_or(ReconstructError::CoreCheck)?;
    let sk_after = subterm_at(after_root, sk_prefix).ok_or(ReconstructError::CoreCheck)?;
    let lifted_eq = prove_term_eq_through_skolem(
        sk_before,
        sk_after,
        &path[sk_prefix.len()..],
        oriented_eq_pf,
        b_ctx,
        env,
        state,
        extra_hyps,
        rec,
    )?;
    let pred_body = env
        .to_canonical_lit_with_hole(tgt_lit, arg_index, sk_prefix)
        .ok_or(ReconstructError::CoreCheck)?;
    rec.prove_subst_eq_in(b_ctx, tgt_lit_pf, lifted_eq, &pred_body, &rewritten_prop)
}
