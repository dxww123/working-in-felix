//! Reconstruct ordered superposition and demodulation with the recorded rewrite positions.

use super::super::dag::{lookup_lemma_pf, lookup_lemma_ref};
use super::super::ground::{ground_lit, ground_term, lift_ground_subst};
use super::super::rewrite::{prove_bar_from_rewritten, prove_lit_rewrite_in};
use super::super::sequent::{
    apply_clause_to_falsum, prove_clause_curried, prove_flipped_neg_eq,
};
use super::{Step, StepProof};
use crate::engines::superposition::calculus::StepOrigin;
use crate::engines::superposition::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, VarId};
use crate::reconstruct::ReconstructError;
use felix_core::{CanonicalTerm, CoreType};
use std::sync::Arc;

impl<G: Clone + Ord> Step<'_, '_, G> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn superposition(
        self,
        eq_c: &ClauseId,
        eq_lit: &usize,
        lhs_to_rhs: &bool,
        target_c: &ClauseId,
        target_lit: &usize,
        target_offset: &u32,
        arg_index: &usize,
        path: &[usize],
        mgu: &FoSubst,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_eq = arena.get(*eq_c);
        let cl_tgt = arena.get(*target_c);
        let s_eq = match &cl_eq.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let s_tgt = match &cl_tgt.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_eq = lift_ground_subst(&cl_eq.lits, s_eq, 0, mgu, ground_subst, table);
        let g_tgt = lift_ground_subst(
            &cl_tgt.lits,
            s_tgt,
            *target_offset,
            mgu,
            ground_subst,
            table,
        );
        let eq_lits: Vec<FoLit> = cl_eq
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_eq, table))
            .collect();
        let tgt_lits: Vec<FoLit> = cl_tgt
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_tgt, table))
            .collect();
        let (pf_eq, d_eq) = lookup_lemma_pf(*eq_c, &eq_lits, state, lemma_level, inlined, rec)?;
        let (pf_tgt, d_tgt) =
            lookup_lemma_pf(*target_c, &tgt_lits, state, lemma_level, inlined, rec)?;
        // Direct unit-on-unit superposition shortcut (saves 4+ kernel nodes per step!).
        if eq_lits.len() == 1 && tgt_lits.len() == 1 && g_lits.len() == 1 {
            let oriented_eq = if *lhs_to_rhs {
                pf_eq
            } else {
                rec.prove_symm_in(sk_ctx, pf_eq)?
            };
            let rewritten_pf = prove_lit_rewrite_in(
                sk_ctx,
                &tgt_lits[0],
                &g_lits[0],
                pf_tgt,
                oriented_eq,
                *arg_index,
                path,
                &env,
                state,
                0,
                rec,
            )?;
            return Ok((rewritten_pf, d_eq.max(d_tgt) + 8 + 6 * path.len()));
        }
        let eq_rest_len = eq_lits.len() - 1;

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            if eq_lits.len() == 1 {
                let eq_sh = pf_eq.weaken_hypotheses(sh);
                let oriented_eq = if *lhs_to_rhs {
                    eq_sh
                } else {
                    rec.prove_symm_in(ext, eq_sh)?
                };
                let mut tgt_args = Vec::with_capacity(tgt_lits.len());
                for j in 0..tgt_lits.len() {
                    if j == *target_lit {
                        tgt_args.push(prove_bar_from_rewritten(
                            ext,
                            &tgt_lits[*target_lit],
                            &g_lits[0],
                            bar_child[0].clone(),
                            oriented_eq.clone(),
                            *arg_index,
                            path,
                            &env,
                            state,
                            sh,
                            rec,
                        )?);
                    } else {
                        let tj = 1 + if j < *target_lit { j } else { j - 1 };
                        tgt_args.push(bar_child[tj].clone());
                    }
                }
                return apply_clause_to_falsum(
                    ext,
                    pf_tgt.weaken_hypotheses(sh),
                    &tgt_lits,
                    tgt_args,
                    rec,
                );
            }

            // Multi-literal `eq_c`: prove `¬eq_lit` by assuming `eq_lit` and refuting `target_c`.
            let eq_lit_t = env.to_canonical_lit(&eq_lits[*eq_lit]);
            let eq_lit_sc = ext
                .scoped_term(&eq_lit_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_e = ext.extend_hypothesis(eq_lit_sc.clone());
            let h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
            let oriented_eq = if *lhs_to_rhs {
                h_eq
            } else {
                rec.prove_symm_in(&ext_e, h_eq)?
            };
            let mut tgt_args = Vec::with_capacity(tgt_lits.len());
            for j in 0..tgt_lits.len() {
                if j == *target_lit {
                    tgt_args.push(prove_bar_from_rewritten(
                        &ext_e,
                        &tgt_lits[*target_lit],
                        &g_lits[0],
                        bar_child[0].weaken_hypotheses(1),
                        oriented_eq.clone(),
                        *arg_index,
                        path,
                        &env,
                        state,
                        sh + 1,
                        rec,
                    )?);
                } else {
                    let tj = 1 + eq_rest_len + if j < *target_lit { j } else { j - 1 };
                    tgt_args.push(bar_child[tj].weaken_hypotheses(1));
                }
            }
            let fal_e = apply_clause_to_falsum(
                &ext_e,
                pf_tgt.weaken_hypotheses(sh + 1),
                &tgt_lits,
                tgt_args,
                rec,
            )?;
            let not_eq_pf = rec.prove_not_intro_in(ext, eq_lit_sc, fal_e)?;

            let mut eq_args = Vec::with_capacity(eq_lits.len());
            for i in 0..eq_lits.len() {
                if i == *eq_lit {
                    eq_args.push(not_eq_pf.clone());
                } else {
                    let ti = 1 + if i < *eq_lit { i } else { i - 1 };
                    eq_args.push(bar_child[ti].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_eq.weaken_hypotheses(sh), &eq_lits, eq_args, rec)
        })?;
        Ok((
            pf,
            d_eq.max(d_tgt) + 16 + 6 * path.len() + eq_lits.len() + tgt_lits.len() + g_lits.len(),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn demodulation(
        self,
        eq_c: &ClauseId,
        lhs_to_rhs: &bool,
        target_c: &ClauseId,
        target_lit: &usize,
        arg_index: &usize,
        path: &[usize],
        matcher: &FoSubst,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_eq = arena.get(*eq_c);
        let cl_tgt = arena.get(*target_c);
        let s_eq = match &cl_eq.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let s_tgt = match &cl_tgt.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_tgt = lift_ground_subst(&cl_tgt.lits, s_tgt, 0, &FoSubst::new(), ground_subst, table);
        let g_eq = lift_ground_subst(&cl_eq.lits, s_eq, 0, matcher, &g_tgt, table);
        let eq_lits: Vec<FoLit> = cl_eq
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_eq, table))
            .collect();
        let tgt_lits: Vec<FoLit> = cl_tgt
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_tgt, table))
            .collect();
        let (pf_eq_raw, d_eq) =
            lookup_lemma_pf(*eq_c, &eq_lits, state, lemma_level, inlined, rec)?;
        let (pf_tgt, d_tgt) =
            lookup_lemma_pf(*target_c, &tgt_lits, state, lemma_level, inlined, rec)?;
        let oriented_eq = if *lhs_to_rhs {
            pf_eq_raw
        } else {
            rec.prove_symm_in(sk_ctx, pf_eq_raw)?
        };
        // Direct unit demodulation shortcut (saves 4+ kernel nodes per step!).
        if tgt_lits.len() == 1 && g_lits.len() == 1 {
            let rewritten_pf = prove_lit_rewrite_in(
                sk_ctx,
                &tgt_lits[0],
                &g_lits[0],
                pf_tgt,
                oriented_eq,
                *arg_index,
                path,
                &env,
                state,
                0,
                rec,
            )?;
            return Ok((rewritten_pf, d_eq.max(d_tgt) + 8 + 6 * path.len()));
        }

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let eq_sh = oriented_eq.weaken_hypotheses(sh);
            let mut tgt_args = Vec::with_capacity(tgt_lits.len());
            for j in 0..tgt_lits.len() {
                if j == *target_lit {
                    tgt_args.push(prove_bar_from_rewritten(
                        ext,
                        &tgt_lits[*target_lit],
                        &g_lits[*target_lit],
                        bar_child[*target_lit].clone(),
                        eq_sh.clone(),
                        *arg_index,
                        path,
                        &env,
                        state,
                        sh,
                        rec,
                    )?);
                } else {
                    tgt_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_tgt.weaken_hypotheses(sh), &tgt_lits, tgt_args, rec)
        })?;
        Ok((pf, d_eq.max(d_tgt) + 12 + 6 * path.len() + tgt_lits.len() + g_lits.len()))
    }

    pub(super) fn fool_paramod(
        self,
        parent: &ClauseId,
        lit_idx: &usize,
        arg_index: &usize,
        path: &[usize],
        replace_with_top: bool,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if g_lits.len() != p_lits.len() + 1 || *lit_idx >= p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let FoLit {
            positive: true,
            atom: FoAtom::Eq(sub_s, _guard),
        } = &g_lits[p_lits.len()]
        else {
            return Err(ReconstructError::CoreCheck);
        };
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let s_t = env.to_canonical_term(sub_s);
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let s_sc = ext
                .scoped_term(&s_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let fal_sc = ext
                .scoped_term(&CanonicalTerm::Falsum)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let eq_top_sc = ext
                .scoped_term(&CanonicalTerm::Eq(
                    CoreType::Prop,
                    Arc::new(s_t.clone()),
                    Arc::new(CanonicalTerm::Truth),
                ))
                .map_err(|_| ReconstructError::CoreCheck)?;
            let eq_bot_sc = ext
                .scoped_term(&CanonicalTerm::Eq(
                    CoreType::Prop,
                    Arc::new(s_t.clone()),
                    Arc::new(CanonicalTerm::Falsum),
                ))
                .map_err(|_| ReconstructError::CoreCheck)?;

            let prove_rewrite_branch = |ext_eq: &felix_kernel::ProofContext<G>,
                                        rec: &mut crate::reconstruct::ProofReconstructor<'_, G>| {
                let h_eq = rec.use_hypothesis_in(ext_eq, 0)?;
                let mut p_args = Vec::with_capacity(p_lits.len());
                for j in 0..p_lits.len() {
                    if j == *lit_idx {
                        p_args.push(prove_bar_from_rewritten(
                            ext_eq,
                            &p_lits[*lit_idx],
                            &g_lits[*lit_idx],
                            bar_child[*lit_idx].weaken_hypotheses(1),
                            h_eq.clone(),
                            *arg_index,
                            path,
                            &env,
                            state,
                            sh + 1,
                            rec,
                        )?);
                    } else {
                        p_args.push(bar_child[j].weaken_hypotheses(1));
                    }
                }
                apply_clause_to_falsum(
                    ext_eq,
                    pf_p.weaken_hypotheses(sh + 1),
                    &p_lits,
                    p_args,
                    rec,
                )
            };
            let prove_guard_branch = |ext_eq: &felix_kernel::ProofContext<G>,
                                      rec: &mut crate::reconstruct::ProofReconstructor<'_, G>| {
                let h_eq = rec.use_hypothesis_in(ext_eq, 0)?;
                rec.prove_not_elim_in(
                    ext_eq,
                    h_eq,
                    bar_child[p_lits.len()].weaken_hypotheses(1),
                )
            };

            let ext_top = ext.extend_hypothesis(eq_top_sc);
            let ext_bot = ext.extend_hypothesis(eq_bot_sc);
            let (pf_when_top, pf_when_bot) = if replace_with_top {
                (
                    prove_rewrite_branch(&ext_top, rec)?,
                    prove_guard_branch(&ext_bot, rec)?,
                )
            } else {
                (
                    prove_guard_branch(&ext_top, rec)?,
                    prove_rewrite_branch(&ext_bot, rec)?,
                )
            };

            rec.prove_by_bool_cases_in(ext, s_sc, &fal_sc, pf_when_top, pf_when_bot)
        })?;
        Ok((pf, d_p + 28 + 6 * path.len() + 2 * p_lits.len()))
    }

    pub(super) fn arg_cong(
        self,
        parent: &ClauseId,
        eq_lit: &usize,
        fresh_var: &VarId,
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, &FoSubst::new(), ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        if *eq_lit >= p_lits.len() || g_lits.len() != p_lits.len() {
            return Err(ReconstructError::CoreCheck);
        }
        let (pf_p, d_p) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let x_g = ground_term(&FoTerm::Var(*fresh_var), ground_subst, table);
        let x_t = env.to_canonical_term(&x_g);
        if p_lits.len() == 1 && g_lits.len() == 1 {
            let x_sc = sk_ctx
                .scoped_term(&x_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let x_refl = rec.prove_refl(&x_sc)?;
            let cong_pf = rec.prove_cong_app(pf_p, x_refl)?;
            return Ok((cong_pf, d_p + 2));
        }
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let eq_lit_t = env.to_canonical_lit(&p_lits[*eq_lit]);
            let eq_lit_sc = ext
                .scoped_term(&eq_lit_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_e = ext.extend_hypothesis(eq_lit_sc.clone());
            let h_eq = rec.use_hypothesis_in(&ext_e, 0)?;
            let x_sc = ext_e
                .scoped_term(&x_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let x_refl = rec.prove_refl(&x_sc)?;
            let cong_pf = rec.prove_cong_app(h_eq, x_refl)?;
            let fal_e =
                rec.prove_not_elim_in(&ext_e, cong_pf, bar_child[*eq_lit].weaken_hypotheses(1))?;
            let not_eq_pf = rec.prove_not_intro_in(ext, eq_lit_sc, fal_e)?;
            let mut p_args = Vec::with_capacity(p_lits.len());
            for j in 0..p_lits.len() {
                if j == *eq_lit {
                    p_args.push(not_eq_pf.clone());
                } else {
                    p_args.push(bar_child[j].clone());
                }
            }
            apply_clause_to_falsum(ext, pf_p.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, d_p + 6 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn ground_instance(self, parent: &ClauseId, subst: &FoSubst) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        if let StepOrigin::UniversalLift { vars, .. } = &cl_p.origin {
            let &lvl = state
                .hoisted_lifts
                .get(parent)
                .ok_or(ReconstructError::CoreCheck)?;
            let mut pf = rec.use_hypothesis_in(sk_ctx, state.hyp_ix_from_level(lvl, 0))?;
            for &v in vars {
                let raw_t = subst.apply_term(&FoTerm::Var(v));
                let t_g = ground_term(&raw_t, ground_subst, table);
                let c_t = env.to_canonical_term(&t_g);
                let c_sc = sk_ctx
                    .scoped_term(&c_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                pf = rec.prove_forall_elim(pf, c_sc)?;
            }
            return Ok((pf, 1 + vars.len()));
        }
        let s_p = match &cl_p.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&cl_p.lits, s_p, 0, subst, ground_subst, table);
        let p_lits: Vec<FoLit> = cl_p
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)
    }

    pub(super) fn direct_guard_strip(
        self,
        parent: &ClauseId,
        subst: &FoSubst,
        guard_units: &[ClauseId],
    ) -> StepProof<G> {
        let Self {
            arena,
            state,
            lemma_level,
            inlined,
            table,
            rec,
            ground_subst,
            g_lits,
            env,
            sk_ctx,
            ..
        } = self;
        let cl_p = arena.get(*parent);
        let StepOrigin::UniversalLift {
            vars, guard_count, ..
        } = &cl_p.origin
        else {
            return Err(ReconstructError::CoreCheck);
        };
        if *guard_count == 0
            || guard_units.len() != *guard_count
            || cl_p.lits.len() != guard_count.saturating_add(g_lits.len())
        {
            return Err(ReconstructError::CoreCheck);
        }
        let &lvl = state
            .hoisted_lifts
            .get(parent)
            .ok_or(ReconstructError::CoreCheck)?;
        let mut pf = rec.use_hypothesis_in(sk_ctx, state.hyp_ix_from_level(lvl, 0))?;
        let mut composed = FoSubst::new();
        for &v in vars {
            let raw_t = subst.apply_term(&FoTerm::Var(v));
            let t_g = ground_term(&raw_t, ground_subst, table);
            let c_t = env.to_canonical_term(&t_g);
            let c_sc = sk_ctx
                .scoped_term(&c_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            pf = rec.prove_forall_elim(pf, c_sc)?;
            composed.bind(v, t_g);
        }
        let mut depth = 1 + vars.len();
        for (i, &u_cid) in guard_units.iter().enumerate() {
            let g_guard = ground_lit(&cl_p.lits[i], &composed, table);
            if !g_guard.positive {
                return Err(ReconstructError::CoreCheck);
            }
            let u_cl = arena.get(u_cid);
            if u_cl.lits.len() != 1 {
                return Err(ReconstructError::CoreCheck);
            }
            let u_lit = ground_lit(&u_cl.lits[0], ground_subst, table);
            if u_lit.positive {
                return Err(ReconstructError::CoreCheck);
            }
            let u_lits = vec![u_lit.clone()];
            let expected_neg = FoLit {
                positive: false,
                atom: g_guard.atom.clone(),
            };
            let (adapted, step_d) = if u_lit.atom == g_guard.atom {
                lookup_lemma_pf(u_cid, &u_lits, state, lemma_level, inlined, rec)?
            } else if u_lit.atom.eq_mod_symm(&g_guard.atom) {
                if let FoAtom::Eq(gl, gr) = &g_guard.atom {
                    if let Some(lref) = state.flipped_diseq_lemmas.get(&(gl.clone(), gr.clone())) {
                        lookup_lemma_ref(lref, state, 0, sk_ctx, rec)?
                    } else {
                        let (u_pf, u_d) =
                            lookup_lemma_pf(u_cid, &u_lits, state, lemma_level, inlined, rec)?;
                        (
                            prove_flipped_neg_eq(sk_ctx, &expected_neg, u_pf, &env, rec)?,
                            u_d + 3,
                        )
                    }
                } else {
                    return Err(ReconstructError::CoreCheck);
                }
            } else {
                return Err(ReconstructError::CoreCheck);
            };
            pf = rec.prove_imp_elim(pf, adapted)?;
            depth = depth.max(step_d) + 1;
        }
        if g_lits.len() == 1 {
            // `UniversalLift` has `lits.len() >= 2`, so after stripping all leading guards
            // `pf` has type `bar(L0) → ⊥`; convert to direct 1-lit `enc([L0]) = L0`.
            let lit = &g_lits[0];
            let atom_t = env.to_canonical_atom(&lit.atom);
            let bar_t = if lit.positive {
                CanonicalTerm::Not(Arc::new(atom_t.clone()))
            } else {
                atom_t.clone()
            };
            let bar_sc = sk_ctx
                .scoped_term(&bar_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext = sk_ctx.extend_hypothesis(bar_sc.clone());
            let h0 = rec.use_hypothesis_in(&ext, 0)?;
            let fal = rec.prove_imp_elim(pf.weaken_hypotheses(1), h0)?;
            let wrapped = if lit.positive {
                let goal_sc = sk_ctx
                    .scoped_term(&atom_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_by_contradiction_in(sk_ctx, &goal_sc, fal)?
            } else {
                rec.prove_not_intro_in(sk_ctx, bar_sc, fal)?
            };
            return Ok((wrapped, depth + 4));
        }
        Ok((pf, depth))
    }
}
