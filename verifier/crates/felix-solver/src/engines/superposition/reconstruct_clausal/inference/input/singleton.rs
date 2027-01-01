//! Derive a singleton membership clause from its source premises.

use super::super::super::ground::ground_term;
use crate::engines::superposition::cnf::{EmptyAxKind, SingletonDir, SingletonSpec};
use crate::engines::superposition::term::{CanonEnv, FoSubst, FoTerm, VarId};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};
use std::sync::Arc;

/// Reconstruct a ground instance of the Skolem-free derived singleton lemma
/// `in(x, unions(pairset(pairset(a, a), empty))) <=> x = a` strictly from the problem's
/// own `union_prem`, `pair_prem`, and `empty_prem` premises inside `prove_clause_curried`.
pub(super) fn reconstruct_derived_singleton<G: Clone + Ord>(
    ext: &ProofContext<G>,
    bar_lits: &[BuiltProof<G>],
    spec: SingletonSpec,
    ground_subst: &FoSubst,
    env: &CanonEnv<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let ga = ground_term(&FoTerm::Var(VarId(0)), ground_subst, env.table);
    let a_t = env.to_canonical_term(&ga);
    let pair_aa_fo = FoTerm::app(spec.pairset_sym, [ga.clone(), ga]);
    let pair_aa_t = env.to_canonical_term(&pair_aa_fo);
    let emp_fo = FoTerm::constant(spec.empty_sym);
    let emp_t = env.to_canonical_term(&emp_fo);
    let outer_pair_fo = if spec.empty_on_left {
        FoTerm::app(spec.pairset_sym, [emp_fo, pair_aa_fo])
    } else {
        FoTerm::app(spec.pairset_sym, [pair_aa_fo, emp_fo])
    };
    let outer_pair_t = env.to_canonical_term(&outer_pair_fo);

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

    let prove_in_pair_from_refl = |ctx: &ProofContext<G>,
                                   pa_t: &CanonicalTerm<G>,
                                   pb_t: &CanonicalTerm<G>,
                                   w_t: &CanonicalTerm<G>,
                                   is_left: bool,
                                   rec: &mut ProofReconstructor<'_, G>|
     -> Result<BuiltProof<G>, ReconstructError> {
        let w_sc = ctx
            .scoped_term(w_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let p_eq = inst_pair(ctx, pa_t, pb_t, w_t, rec)?;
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
            let not_eq0_sc = ctx
                .scoped_term(&not_eq0_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            if is_left {
                let ext_n = ctx.extend_hypothesis(not_eq0_sc.clone());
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
            let eq1_sc = ctx
                .scoped_term(&eq1_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            rec.prove_or_left_in(ctx, refl_w, eq1_sc)?
        } else {
            let eq0_sc = ctx
                .scoped_term(&eq0_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            rec.prove_or_right_in(ctx, eq0_sc, refl_w)?
        };
        let p_eq_rev = rec.prove_symm_in(ctx, p_eq)?;
        rec.prove_eq_mp(p_eq_rev, or_pf)
    };

    match spec.dir {
        SingletonDir::Elim => {
            if bar_lits.len() != 2 {
                return Err(ReconstructError::CoreCheck);
            }
            let gx = ground_term(&FoTerm::Var(VarId(1)), ground_subst, env.table);
            let x_t = env.to_canonical_term(&gx);
            let u_eq = inst_union(ext, &outer_pair_t, &x_t, rec)?;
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
            let (h_in_outer, h_x_in_y) = if spec.union_and_swapped {
                (h_c1, h_c0)
            } else {
                (h_c0, h_c1)
            };

            let a_s = felix_core::shift_canonical(1, 0, &a_t);
            let x_s = felix_core::shift_canonical(1, 0, &x_t);
            let pair_aa_s = felix_core::shift_canonical(1, 0, &pair_aa_t);
            let emp_s = felix_core::shift_canonical(1, 0, &emp_t);
            let y_s = CanonicalTerm::Bound(0);
            let (left_arg, right_arg) = if spec.empty_on_left {
                (&emp_s, &pair_aa_s)
            } else {
                (&pair_aa_s, &emp_s)
            };
            let p_eq = inst_pair(&ext_bh, left_arg, right_arg, &y_s, rec)?;
            let or_pf = rec.prove_eq_mp(p_eq, h_in_outer)?;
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

            let prove_branch_empty = |eq_t: &CanonicalTerm<G>,
                                      swapped: bool,
                                      rec: &mut ProofReconstructor<'_, G>|
             -> Result<BuiltProof<G>, ReconstructError> {
                let eq_sc = ext_bh
                    .scoped_term(eq_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_br = ext_bh.extend_hypothesis(eq_sc.clone());
                let h_eq = rec.use_hypothesis_in(&ext_br, 0)?;
                let h_ye = if swapped {
                    rec.prove_symm_in(&ext_br, h_eq)?
                } else {
                    h_eq
                };
                let target_e = CanonicalTerm::App(mem_x_s.clone(), Arc::new(emp_s.clone()));
                let in_xe = rec.prove_subst_eq_in(
                    &ext_br,
                    h_x_in_y.weaken_hypotheses(1),
                    h_ye,
                    &pred_body,
                    &target_e,
                )?;
                let emp_pf = rec.use_premise_in(&ext_br, spec.empty_prem)?;
                let x_sc = ext_br
                    .scoped_term(&x_s)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let not_in_xe = rec.prove_forall_elim(emp_pf, x_sc)?;
                let fal = match spec.empty_kind {
                    EmptyAxKind::ImpFalsum => rec.prove_imp_elim(not_in_xe, in_xe)?,
                    EmptyAxKind::Not => rec.prove_not_elim_in(&ext_br, in_xe, not_in_xe)?,
                };
                rec.prove_imp_intro(eq_sc, fal)
            };

            let prove_branch_pair_aa = |eq_t: &CanonicalTerm<G>,
                                        swapped: bool,
                                        rec: &mut ProofReconstructor<'_, G>|
             -> Result<BuiltProof<G>, ReconstructError> {
                let eq_sc = ext_bh
                    .scoped_term(eq_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_br = ext_bh.extend_hypothesis(eq_sc.clone());
                let h_eq = rec.use_hypothesis_in(&ext_br, 0)?;
                let h_yp = if swapped {
                    rec.prove_symm_in(&ext_br, h_eq)?
                } else {
                    h_eq
                };
                let target_p = CanonicalTerm::App(mem_x_s.clone(), Arc::new(pair_aa_s.clone()));
                let in_xp = rec.prove_subst_eq_in(
                    &ext_br,
                    h_x_in_y.weaken_hypotheses(1),
                    h_yp,
                    &pred_body,
                    &target_p,
                )?;
                let p_inner = inst_pair(&ext_br, &a_s, &a_s, &x_s, rec)?;
                let or_xa = rec.prove_eq_mp(p_inner, in_xp)?;
                let (xe0_t, xe1_t) = if spec.pair_or_classical {
                    match or_xa.statement().term() {
                        CanonicalTerm::Imp(ant, e1) => match ant.as_ref() {
                            CanonicalTerm::Imp(e0, _) => (e0.clone(), e1.clone()),
                            _ => return Err(ReconstructError::CoreCheck),
                        },
                        _ => return Err(ReconstructError::CoreCheck),
                    }
                } else {
                    match or_xa.statement().term() {
                        CanonicalTerm::Or(e0, e1) => (e0.clone(), e1.clone()),
                        _ => return Err(ReconstructError::CoreCheck),
                    }
                };
                let close_xa = |e_t: &CanonicalTerm<G>,
                                eq_swapped: bool,
                                rec: &mut ProofReconstructor<'_, G>|
                 -> Result<BuiltProof<G>, ReconstructError> {
                    let e_sc = ext_br
                        .scoped_term(e_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_leaf = ext_br.extend_hypothesis(e_sc.clone());
                    let h_xa0 = rec.use_hypothesis_in(&ext_leaf, 0)?;
                    let h_xa = if eq_swapped {
                        rec.prove_symm_in(&ext_leaf, h_xa0)?
                    } else {
                        h_xa0
                    };
                    // `ext` had `[bar_lits[1] = ¬(x=a), bar_lits[0]]`; after `ext_bh` (+1), `ext_br` (+1), `ext_leaf` (+1), `¬(x=a)` is at index 3!
                    let not_xa = rec.use_hypothesis_in(&ext_leaf, 3)?;
                    let fal = rec.prove_not_elim_in(&ext_leaf, h_xa, not_xa)?;
                    rec.prove_imp_intro(e_sc, fal)
                };
                let imp_x0 = close_xa(&xe0_t, spec.pair_eq0_swapped, rec)?;
                let imp_x1 = close_xa(&xe1_t, spec.pair_eq1_swapped, rec)?;
                let fal_br = if spec.pair_or_classical {
                    let e1_pf = rec.prove_imp_elim(or_xa, imp_x0)?;
                    rec.prove_imp_elim(imp_x1, e1_pf)?
                } else {
                    rec.prove_or_elim_in(&ext_br, or_xa, imp_x0, imp_x1)?
                };
                rec.prove_imp_intro(eq_sc, fal_br)
            };

            let (imp_l, imp_r) = if spec.empty_on_left {
                (
                    prove_branch_empty(&eq0_t, spec.pair_eq0_swapped, rec)?,
                    prove_branch_pair_aa(&eq1_t, spec.pair_eq1_swapped, rec)?,
                )
            } else {
                (
                    prove_branch_pair_aa(&eq0_t, spec.pair_eq0_swapped, rec)?,
                    prove_branch_empty(&eq1_t, spec.pair_eq1_swapped, rec)?,
                )
            };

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
        SingletonDir::Intro => {
            if bar_lits.len() != 1 {
                return Err(ReconstructError::CoreCheck);
            }
            let in_a_pair = prove_in_pair_from_refl(ext, &a_t, &a_t, &a_t, true, rec)?;
            let (left_arg, right_arg, is_left) = if spec.empty_on_left {
                (&emp_t, &pair_aa_t, false)
            } else {
                (&pair_aa_t, &emp_t, true)
            };
            let in_pair_outer =
                prove_in_pair_from_refl(ext, left_arg, right_arg, &pair_aa_t, is_left, rec)?;
            let (c0_pf, c1_pf) = if spec.union_and_swapped {
                (in_a_pair, in_pair_outer)
            } else {
                (in_pair_outer, in_a_pair)
            };
            let and_pf = if spec.union_and_classical {
                rec.prove_classical_and_intro_in(ext, c0_pf, c1_pf)?
            } else {
                rec.prove_and_intro(c0_pf, c1_pf)?
            };
            let u_eq = inst_union(ext, &outer_pair_t, &a_t, rec)?;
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
            let w_sc = ext
                .scoped_term(&pair_aa_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ex_pf = rec.prove_exists_intro_in(ext, w_sc, ex_body_sc, and_pf)?;
            let u_eq_rev = rec.prove_symm_in(ext, u_eq)?;
            let in_a_uni = rec.prove_eq_mp(u_eq_rev, ex_pf)?;
            rec.prove_not_elim_in(ext, in_a_uni, bar_lits[0].clone())
        }
    }
}
