//! Derive a binary union membership clause from its source premises.

use super::super::super::ground::ground_term;
use crate::engines::superposition::cnf::{BinaryUnionDir, BinaryUnionSpec};
use crate::engines::superposition::term::{CanonEnv, FoSubst, FoTerm, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Reconstruct a ground instance of the Skolem-free derived binary-union lemma
/// `in(x, unions(pairset(a, b))) <=> (in(x, a) ∨ in(x, b))` strictly from the problem's
/// own `union_prem` and `pair_prem` premises inside `prove_clause_curried`'s `ext` context.
pub(super) fn reconstruct_derived_binary_union<G: Clone + Ord>(
    ext: &ProofContext<G>,
    bar_lits: &[BuiltProof<G>],
    spec: BinaryUnionSpec,
    ground_subst: &FoSubst,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let ga = ground_term(&FoTerm::Var(VarId(0)), ground_subst, env.table);
    let gb = ground_term(&FoTerm::Var(VarId(1)), ground_subst, env.table);
    let gx = ground_term(&FoTerm::Var(VarId(2)), ground_subst, env.table);
    let a_t = env.to_canonical_term(&ga);
    let b_t = env.to_canonical_term(&gb);
    let x_t = env.to_canonical_term(&gx);
    let pair_ab_fo = FoTerm::app(spec.pairset_sym, [ga, gb]);
    let pair_ab_t = env.to_canonical_term(&pair_ab_fo);

    let inst_union = |ctx: &ProofContext<G>,
                      u_t: &CanonicalTerm<G>,
                      x_arg: &CanonicalTerm<G>,
                      rec: &mut ProofReconstructor<'_, G>|
     -> Result<BuiltProof<G>, ReconstructError> {
        let mut pf = rec.use_premise_in(ctx, spec.union_prem)?;
        let u_sc = ctx
            .scoped_term(u_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let x_sc = ctx
            .scoped_term(x_arg)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let (first, second) = if spec.union_elem_first {
            (x_sc, u_sc)
        } else {
            (u_sc, x_sc)
        };
        pf = rec.prove_forall_elim(pf, first)?;
        pf = rec.prove_forall_elim(pf, second)?;
        if spec.union_flipped {
            pf = rec.prove_symm_in(ctx, pf)?;
        }
        Ok(pf)
    };

    let inst_pair = |ctx: &ProofContext<G>,
                     a_arg: &CanonicalTerm<G>,
                     b_arg: &CanonicalTerm<G>,
                     e_arg: &CanonicalTerm<G>,
                     rec: &mut ProofReconstructor<'_, G>|
     -> Result<BuiltProof<G>, ReconstructError> {
        let mut pf = rec.use_premise_in(ctx, spec.pair_prem)?;
        let a_sc = ctx
            .scoped_term(a_arg)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_sc = ctx
            .scoped_term(b_arg)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let e_sc = ctx
            .scoped_term(e_arg)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let mut slots: [Option<ScopedCheckedCore<G>>; 3] = [None, None, None];
        slots[spec.pair_arg_order[0] as usize] = Some(a_sc);
        slots[spec.pair_arg_order[1] as usize] = Some(b_sc);
        slots[spec.pair_arg_order[2] as usize] = Some(e_sc);
        for slot in slots {
            pf = rec.prove_forall_elim(pf, slot.ok_or(ReconstructError::CoreCheck)?)?;
        }
        if spec.pair_flipped {
            pf = rec.prove_symm_in(ctx, pf)?;
        }
        Ok(pf)
    };

    match spec.dir {
        BinaryUnionDir::Elim => {
            if bar_lits.len() != 3 {
                return Err(ReconstructError::CoreCheck);
            }
            let u_eq = inst_union(ext, &pair_ab_t, &x_t, rec)?;
            let ex_pf = rec.prove_eq_mp(u_eq, bar_lits[0].clone())?;
            let CanonicalTerm::Exists(_, ex_body) = ex_pf.statement().term() else {
                return Err(ReconstructError::CoreCheck);
            };
            let ext_b = ext.extend_binder(CoreType::Set);
            let ex_body_sc = ext_b
                .scoped_term(ex_body)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_bh = ext_b.extend_hypothesis(ex_body_sc.clone());
            let h_and = rec.use_hypothesis_in(&ext_bh, 0)?;
            let (h_c0, h_c1) = if spec.union_and_classical {
                let (c0_t, c1_t) = match h_and.statement().term() {
                    CanonicalTerm::Imp(inner, _) => match inner.as_ref() {
                        CanonicalTerm::Imp(a, inner_r) => match inner_r.as_ref() {
                            CanonicalTerm::Imp(b, _) => (a.clone(), b.clone()),
                            _ => return Err(ReconstructError::CoreCheck),
                        },
                        _ => return Err(ReconstructError::CoreCheck),
                    },
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let c0_sc = ext_bh
                    .scoped_term(&c0_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let c1_sc = ext_bh
                    .scoped_term(&c1_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                (
                    rec.prove_classical_and_left_in(&ext_bh, c0_sc, &c1_t, h_and.clone())?,
                    rec.prove_classical_and_right_in(&ext_bh, &c0_t, c1_sc, h_and)?,
                )
            } else {
                (
                    rec.prove_and_left(h_and.clone())?,
                    rec.prove_and_right(h_and)?,
                )
            };
            let (h_in_pair, h_x_in_y) = if spec.union_and_swapped {
                (h_c1, h_c0)
            } else {
                (h_c0, h_c1)
            };
            let a_s = felix_core::shift_canonical(1, 0, &a_t);
            let b_s = felix_core::shift_canonical(1, 0, &b_t);
            let y_s = CanonicalTerm::Bound(0);
            let p_eq = inst_pair(&ext_bh, &a_s, &b_s, &y_s, rec)?;
            let or_pf = rec.prove_eq_mp(p_eq, h_in_pair)?;
            let (eq0_t, eq1_t) = if spec.pair_or_classical {
                match or_pf.statement().term() {
                    CanonicalTerm::Imp(ant, e1) => match ant.as_ref() {
                        CanonicalTerm::Imp(e0, _) => (e0.clone(), e1.clone()),
                        _ => return Err(ReconstructError::CoreCheck),
                    },
                    _ => return Err(ReconstructError::CoreCheck),
                }
            } else {
                match or_pf.statement().term() {
                    CanonicalTerm::Or(e0, e1) => (e0.clone(), e1.clone()),
                    _ => return Err(ReconstructError::CoreCheck),
                }
            };
            let mem_x_s = match h_x_in_y.statement().term() {
                CanonicalTerm::App(m, _) => m.clone(),
                _ => return Err(ReconstructError::CoreCheck),
            };
            let pred_body = CanonicalTerm::App(
                Arc::new(felix_core::shift_canonical(1, 0, &mem_x_s)),
                Arc::new(CanonicalTerm::Bound(0)),
            );

            // Branch 0: `y = a_s` -> rewrite `in(x_s, y)` to `in(x_s, a_s)`, contradict `bar_lits[1]` (`ix = 3` in `ext_l`).
            let eq0_sc = ext_bh
                .scoped_term(&eq0_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_l = ext_bh.extend_hypothesis(eq0_sc.clone());
            let h_eq0 = rec.use_hypothesis_in(&ext_l, 0)?;
            let h_ya = if spec.pair_eq0_swapped {
                rec.prove_symm_in(&ext_l, h_eq0)?
            } else {
                h_eq0
            };
            let target_a = CanonicalTerm::App(mem_x_s.clone(), Arc::new(a_s));
            let in_xa = rec.prove_subst_eq_in(
                &ext_l,
                h_x_in_y.weaken_hypotheses(1),
                h_ya,
                &pred_body,
                &target_a,
            )?;
            let not_in_xa = rec.use_hypothesis_in(&ext_l, 3)?;
            let fal_l = rec.prove_not_elim_in(&ext_l, in_xa, not_in_xa)?;
            let imp_l = rec.prove_imp_intro(eq0_sc, fal_l)?;

            // Branch 1: `y = b_s` -> rewrite `in(x_s, y)` to `in(x_s, b_s)`, contradict `bar_lits[2]` (`ix = 2` in `ext_r`).
            let eq1_sc = ext_bh
                .scoped_term(&eq1_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_r = ext_bh.extend_hypothesis(eq1_sc.clone());
            let h_eq1 = rec.use_hypothesis_in(&ext_r, 0)?;
            let h_yb = if spec.pair_eq1_swapped {
                rec.prove_symm_in(&ext_r, h_eq1)?
            } else {
                h_eq1
            };
            let target_b = CanonicalTerm::App(mem_x_s, Arc::new(b_s));
            let in_xb = rec.prove_subst_eq_in(
                &ext_r,
                h_x_in_y.weaken_hypotheses(1),
                h_yb,
                &pred_body,
                &target_b,
            )?;
            let not_in_xb = rec.use_hypothesis_in(&ext_r, 2)?;
            let fal_r = rec.prove_not_elim_in(&ext_r, in_xb, not_in_xb)?;
            let imp_r = rec.prove_imp_intro(eq1_sc, fal_r)?;

            let fal_bh = if spec.pair_or_classical {
                let eq1_pf = rec.prove_imp_elim(or_pf, imp_l)?;
                rec.prove_imp_elim(imp_r, eq1_pf)?
            } else {
                rec.prove_or_elim_in(&ext_bh, or_pf, imp_l, imp_r)?
            };
            let body_imp = rec.prove_imp_intro(ex_body_sc, fal_bh)?;
            let fal_sc = ext
                .scoped_term(&CanonicalTerm::Falsum)
                .map_err(|_| ReconstructError::CoreCheck)?;
            rec.prove_exists_elim_in(ext, ex_pf, fal_sc, body_imp)
        }
        BinaryUnionDir::IntroLeft | BinaryUnionDir::IntroRight => {
            if bar_lits.len() != 2 {
                return Err(ReconstructError::CoreCheck);
            }
            let is_left = matches!(spec.dir, BinaryUnionDir::IntroLeft);
            let w_t = if is_left { &a_t } else { &b_t };
            let w_sc = ext
                .scoped_term(w_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let p_eq = inst_pair(ext, &a_t, &b_t, w_t, rec)?;
            let (eq0_t, eq1_t) = match p_eq.statement().term() {
                CanonicalTerm::Eq(CoreType::Prop, _, or_rhs) => {
                    if spec.pair_or_classical {
                        match or_rhs.as_ref() {
                            CanonicalTerm::Imp(ant, e1) => match ant.as_ref() {
                                CanonicalTerm::Imp(e0, _) => (e0.clone(), e1.clone()),
                                _ => return Err(ReconstructError::CoreCheck),
                            },
                            _ => return Err(ReconstructError::CoreCheck),
                        }
                    } else {
                        match or_rhs.as_ref() {
                            CanonicalTerm::Or(e0, e1) => (e0.clone(), e1.clone()),
                            _ => return Err(ReconstructError::CoreCheck),
                        }
                    }
                }
                _ => return Err(ReconstructError::CoreCheck),
            };
            let refl_w = rec.prove_refl(&w_sc)?;
            let or_pf = if spec.pair_or_classical {
                let not_eq0_t = CanonicalTerm::Imp(eq0_t.clone(), Arc::new(CanonicalTerm::Falsum));
                let not_eq0_sc = ext
                    .scoped_term(&not_eq0_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                if is_left {
                    let ext_n = ext.extend_hypothesis(not_eq0_sc.clone());
                    let h_not0 = rec.use_hypothesis_in(&ext_n, 0)?;
                    let fal = rec.prove_imp_elim(h_not0, refl_w.weaken_hypotheses(1))?;
                    let eq1_sc = ext_n
                        .scoped_term(&eq1_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let eq1_pf = rec.prove_ex_falso(fal, &eq1_sc)?;
                    rec.prove_imp_intro(not_eq0_sc, eq1_pf)?
                } else {
                    rec.prove_imp_intro(not_eq0_sc, refl_w.weaken_hypotheses(1))?
                }
            } else if is_left {
                let eq1_sc = ext
                    .scoped_term(&eq1_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_left_in(ext, refl_w, eq1_sc)?
            } else {
                let eq0_sc = ext
                    .scoped_term(&eq0_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_right_in(ext, eq0_sc, refl_w)?
            };
            let p_eq_rev = rec.prove_symm_in(ext, p_eq)?;
            let in_w_pair = rec.prove_eq_mp(p_eq_rev, or_pf)?;
            let (c0_pf, c1_pf) = if spec.union_and_swapped {
                (bar_lits[0].clone(), in_w_pair)
            } else {
                (in_w_pair, bar_lits[0].clone())
            };
            let and_pf = if spec.union_and_classical {
                rec.prove_classical_and_intro_in(ext, c0_pf, c1_pf)?
            } else {
                rec.prove_and_intro(c0_pf, c1_pf)?
            };
            let u_eq = inst_union(ext, &pair_ab_t, &x_t, rec)?;
            let ex_body = match u_eq.statement().term() {
                CanonicalTerm::Eq(CoreType::Prop, _, rhs) => match rhs.as_ref() {
                    CanonicalTerm::Exists(CoreType::Set, body) => body.clone(),
                    _ => return Err(ReconstructError::CoreCheck),
                },
                _ => return Err(ReconstructError::CoreCheck),
            };
            let ext_b = ext.extend_binder(CoreType::Set);
            let ex_body_sc = ext_b
                .scoped_term(&ex_body)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ex_pf = rec.prove_exists_intro_in(ext, w_sc, ex_body_sc, and_pf)?;
            let u_eq_rev = rec.prove_symm_in(ext, u_eq)?;
            let in_x_uni = rec.prove_eq_mp(u_eq_rev, ex_pf)?;
            rec.prove_not_elim_in(ext, in_x_uni, bar_lits[1].clone())
        }
    }
}
