//! Reconstruct resolution, unit cuts and predicate disequalities.

use super::super::dag::{lookup_lemma_pf, lookup_lemma_ref};
use super::super::ground::{ground_lit, lift_ground_subst};
use super::super::rewrite::prove_lit_rewrite_in;
use super::super::sequent::{
    adapt_bar_lit, apply_clause_to_falsum, prove_clause_curried, prove_flipped_neg_eq,
};
use super::{Step, StepProof};
use crate::engines::superposition::calculus::StepOrigin;
use crate::engines::superposition::term::{ClauseId, FoAtom, FoLit, FoSubst};
use crate::reconstruct::ReconstructError;
use felix_kernel::BuiltProof;

impl<G: Clone + Ord> Step<'_, '_, G> {
    pub(super) fn unit_predicate_disequality(
        self,
        pos_c: &ClauseId,
        neg_c: &ClauseId,
        neg_offset: &u32,
        diff_arg: &usize,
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
        let p_cl = arena.get(*pos_c);
        let n_cl = arena.get(*neg_c);
        let p_step = match &p_cl.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let n_step = match &n_cl.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_p = lift_ground_subst(&p_cl.lits, p_step, 0, mgu, ground_subst, table);
        let g_n = lift_ground_subst(&n_cl.lits, n_step, *neg_offset, mgu, ground_subst, table);
        let pos_lits: Vec<FoLit> = p_cl
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_p, table))
            .collect();
        let neg_lits: Vec<FoLit> = n_cl
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_n, table))
            .collect();
        let (pf_pos, d_pos) = lookup_lemma_pf(*pos_c, &pos_lits, state, lemma_level, inlined, rec)?;
        let (pf_neg, d_neg) = lookup_lemma_pf(*neg_c, &neg_lits, state, lemma_level, inlined, rec)?;
        if pos_lits.len() != 1 || neg_lits.len() != 1 || g_lits.len() != 1 {
            return Err(ReconstructError::CoreCheck);
        }
        let eq_t = env.to_canonical_atom(&g_lits[0].atom);
        let eq_sc = sk_ctx
            .scoped_term(&eq_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sk_ctx.extend_hypothesis(eq_sc.clone());
        let h_eq = rec.use_hypothesis_in(&ext, 0)?;
        let pos_target_lit = FoLit {
            positive: true,
            atom: neg_lits[0].atom.clone(),
        };
        let rewritten_pos = prove_lit_rewrite_in(
            &ext,
            &pos_lits[0],
            &pos_target_lit,
            pf_pos.weaken_hypotheses(1),
            h_eq,
            *diff_arg,
            &[],
            &env,
            state,
            1,
            rec,
        )?;
        let fal = rec.prove_not_elim_in(&ext, rewritten_pos, pf_neg.weaken_hypotheses(1))?;
        let pf = rec.prove_not_intro_in(sk_ctx, eq_sc, fal)?;
        Ok((pf, d_pos.max(d_neg) + 5))
    }

    pub(super) fn equality_resolution(
        self,
        parent: &ClauseId,
        lit: &usize,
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
        let p_clause = arena.get(*parent);
        let p_step = match &p_clause.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let p_ground = lift_ground_subst(&p_clause.lits, p_step, 0, mgu, ground_subst, table);
        let p_lits: Vec<FoLit> = p_clause
            .lits
            .iter()
            .map(|l| ground_lit(l, &p_ground, table))
            .collect();
        let (p_pf, p_d) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (idx, p_lit) in p_lits.iter().enumerate() {
                if idx == *lit {
                    let t_term = match &p_lit.atom {
                        FoAtom::Eq(s, _) => env.to_canonical_term(s),
                        _ => return Err(ReconstructError::CoreCheck),
                    };
                    let t_sc = ext
                        .scoped_term(&t_term)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    p_args.push(rec.prove_refl(&t_sc)?);
                } else {
                    let target_idx = if idx < *lit { idx } else { idx - 1 };
                    p_args.push(bar_child[target_idx].clone());
                }
            }
            apply_clause_to_falsum(ext, p_pf.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, p_d + 2 + p_lits.len() + g_lits.len()))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolution(
        self,
        c1: &ClauseId,
        lit1: &usize,
        c2: &ClauseId,
        lit2: &usize,
        c2_offset: &u32,
        eq_flipped: &bool,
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
        let cl1 = arena.get(*c1);
        let cl2 = arena.get(*c2);
        let s1 = match &cl1.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let s2 = match &cl2.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g1 = lift_ground_subst(&cl1.lits, s1, 0, mgu, ground_subst, table);
        let g2 = lift_ground_subst(&cl2.lits, s2, *c2_offset, mgu, ground_subst, table);
        let lits1: Vec<FoLit> = cl1.lits.iter().map(|l| ground_lit(l, &g1, table)).collect();
        let lits2: Vec<FoLit> = cl2.lits.iter().map(|l| ground_lit(l, &g2, table)).collect();
        let (pf1, d1) = lookup_lemma_pf(*c1, &lits1, state, lemma_level, inlined, rec)?;
        let (pf2, d2) = lookup_lemma_pf(*c2, &lits2, state, lemma_level, inlined, rec)?;
        let c1_rest_len = lits1.len() - 1;

        // Orient `(neg, pos)` so `neg[neg_idx] = ¬A` and `pos[pos_idx] = +A`:
        // gives ZERO DNE & ZERO `OrElim` (only `m1 + m2` nodes total!).
        let (neg_pf, neg_lits, neg_idx, neg_base, pos_pf, pos_lits, pos_idx, pos_base) =
            if !lits1[*lit1].positive && lits2[*lit2].positive {
                (pf1, &lits1, *lit1, 0usize, pf2, &lits2, *lit2, c1_rest_len)
            } else if lits1[*lit1].positive && !lits2[*lit2].positive {
                (pf2, &lits2, *lit2, c1_rest_len, pf1, &lits1, *lit1, 0usize)
            } else {
                return Err(ReconstructError::CoreCheck);
            };

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            if pos_lits.len() == 1 {
                let pos_sh = pos_pf.weaken_hypotheses(sh);
                let a_neg_pf = if *eq_flipped {
                    rec.prove_symm_in(ext, pos_sh)?
                } else {
                    pos_sh
                };
                let mut neg_args = Vec::with_capacity(neg_lits.len());
                for i in 0..neg_lits.len() {
                    if i == neg_idx {
                        neg_args.push(a_neg_pf.clone());
                    } else {
                        let ti = neg_base + if i < neg_idx { i } else { i - 1 };
                        neg_args.push(bar_child[ti].clone());
                    }
                }
                return apply_clause_to_falsum(
                    ext,
                    neg_pf.weaken_hypotheses(sh),
                    neg_lits,
                    neg_args,
                    rec,
                );
            }

            if neg_lits.len() == 1 {
                let neg_sh = neg_pf.weaken_hypotheses(sh);
                let not_a_pos_pf = if *eq_flipped {
                    prove_flipped_neg_eq(ext, &pos_lits[pos_idx], neg_sh, &env, rec)?
                } else {
                    neg_sh
                };
                let mut pos_args = Vec::with_capacity(pos_lits.len());
                for j in 0..pos_lits.len() {
                    if j == pos_idx {
                        pos_args.push(not_a_pos_pf.clone());
                    } else {
                        let tj = pos_base + if j < pos_idx { j } else { j - 1 };
                        pos_args.push(bar_child[tj].clone());
                    }
                }
                return apply_clause_to_falsum(
                    ext,
                    pos_pf.weaken_hypotheses(sh),
                    pos_lits,
                    pos_args,
                    rec,
                );
            }

            // General binary resolution: prove `¬A_pos` by assuming `A_pos` and refuting `neg`,
            // then feed `¬A_pos` directly into `pos`!
            let a_pos_t = env.to_canonical_atom(&pos_lits[pos_idx].atom);
            let a_pos_sc = ext
                .scoped_term(&a_pos_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let ext_a = ext.extend_hypothesis(a_pos_sc.clone());
            let h_a = rec.use_hypothesis_in(&ext_a, 0)?;
            let a_neg_pf = if *eq_flipped {
                rec.prove_symm_in(&ext_a, h_a)?
            } else {
                h_a
            };
            let mut neg_args = Vec::with_capacity(neg_lits.len());
            for i in 0..neg_lits.len() {
                if i == neg_idx {
                    neg_args.push(a_neg_pf.clone());
                } else {
                    let ti = neg_base + if i < neg_idx { i } else { i - 1 };
                    neg_args.push(bar_child[ti].weaken_hypotheses(1));
                }
            }
            let fal_a = apply_clause_to_falsum(
                &ext_a,
                neg_pf.weaken_hypotheses(sh + 1),
                neg_lits,
                neg_args,
                rec,
            )?;
            let not_a_pos_pf = rec.prove_not_intro_in(ext, a_pos_sc, fal_a)?;

            let mut pos_args = Vec::with_capacity(pos_lits.len());
            for j in 0..pos_lits.len() {
                if j == pos_idx {
                    pos_args.push(not_a_pos_pf.clone());
                } else {
                    let tj = pos_base + if j < pos_idx { j } else { j - 1 };
                    pos_args.push(bar_child[tj].clone());
                }
            }
            apply_clause_to_falsum(ext, pos_pf.weaken_hypotheses(sh), pos_lits, pos_args, rec)
        })?;
        Ok((pf, d1.max(d2) + 4 + lits1.len() + lits2.len() + g_lits.len()))
    }

    pub(super) fn unit_cut(
        self,
        parent: &ClauseId,
        cuts: &[(usize, ClauseId, u32, bool, FoSubst)],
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
        let p_clause = arena.get(*parent);
        let p_step = match &p_clause.origin {
            StepOrigin::Input(m) => Some(m.step.as_ref()),
            _ => None,
        };
        let g_parent = lift_ground_subst(
            &p_clause.lits,
            p_step,
            0,
            &FoSubst::new(),
            ground_subst,
            table,
        );
        let p_lits: Vec<FoLit> = p_clause
            .lits
            .iter()
            .map(|l| ground_lit(l, &g_parent, table))
            .collect();
        let (p_pf, mut max_d) =
            lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;

        let mut cut_info: Vec<Option<(BuiltProof<G>, bool)>> = vec![None; p_lits.len()];
        for &(lit_idx, u_c, u_offset, eq_flipped, ref matcher) in cuts {
            let u_cl = arena.get(u_c);
            let u_step = match &u_cl.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g_u = lift_ground_subst(&u_cl.lits, u_step, u_offset, matcher, &g_parent, table);
            let u_lits: Vec<FoLit> = u_cl
                .lits
                .iter()
                .map(|l| ground_lit(l, &g_u, table))
                .collect();
            if u_lits.len() != 1 || lit_idx >= p_lits.len() {
                return Err(ReconstructError::CoreCheck);
            }
            if eq_flipped && p_lits[lit_idx].positive {
                if let FoAtom::Eq(pl, pr) = &p_lits[lit_idx].atom {
                    if let Some(lref) = state.flipped_diseq_lemmas.get(&(pl.clone(), pr.clone())) {
                        let (f_pf, f_d) = lookup_lemma_ref(lref, state, 0, sk_ctx, rec)?;
                        max_d = max_d.max(f_d);
                        cut_info[lit_idx] = Some((f_pf, false));
                        continue;
                    }
                }
            }
            let (u_pf, u_d) = lookup_lemma_pf(u_c, &u_lits, state, lemma_level, inlined, rec)?;
            max_d = max_d.max(u_d);
            cut_info[lit_idx] = Some((u_pf, eq_flipped));
        }

        let mut surv_map: Vec<usize> = vec![0; p_lits.len()];
        let mut s_idx = 0usize;
        for (i, ci) in cut_info.iter().enumerate() {
            if ci.is_none() {
                surv_map[i] = s_idx;
                s_idx += 1;
            }
        }

        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (idx, p_lit) in p_lits.iter().enumerate() {
                if let Some((u_pf, eq_flipped)) = &cut_info[idx] {
                    let u_sh = u_pf.weaken_hypotheses(sh);
                    p_args.push(adapt_bar_lit(ext, p_lit, u_sh, *eq_flipped, &env, rec)?);
                } else {
                    p_args.push(bar_child[surv_map[idx]].clone());
                }
            }
            apply_clause_to_falsum(ext, p_pf.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, max_d + 2 + p_lits.len() + g_lits.len()))
    }
}
