//! Reconstruct duplicate deletion, ordinary factoring and equality factoring.

use super::super::dag::lookup_lemma_pf;
use super::super::ground::{ground_lit, lift_ground_subst};
use super::super::sequent::{adapt_bar_lit, apply_clause_to_falsum, prove_clause_curried};
use super::{Step, StepProof};
use crate::engines::superposition::calculus::StepOrigin;
use crate::engines::superposition::term::{ClauseId, FoLit, FoSubst};
use crate::reconstruct::ReconstructError;

impl<G: Clone + Ord> Step<'_, '_, G> {
    pub(super) fn deduplicate(
        self,
        parent: &ClauseId,
        keep_lit: &usize,
        drop_lit: &usize,
        flipped: &bool,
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
        let p_ground = lift_ground_subst(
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
            .map(|l| ground_lit(l, &p_ground, table))
            .collect();
        let (p_pf, p_d) = lookup_lemma_pf(*parent, &p_lits, state, lemma_level, inlined, rec)?;
        let keep_idx_in_child = if *keep_lit < *drop_lit {
            *keep_lit
        } else {
            *keep_lit - 1
        };
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (idx, p_lit) in p_lits.iter().enumerate() {
                let (target_idx, eq_flip) = if idx == *drop_lit {
                    (keep_idx_in_child, *flipped)
                } else if idx < *drop_lit {
                    (idx, false)
                } else {
                    (idx - 1, false)
                };
                p_args.push(adapt_bar_lit(
                    ext,
                    p_lit,
                    bar_child[target_idx].clone(),
                    eq_flip,
                    &env,
                    rec,
                )?);
            }
            apply_clause_to_falsum(ext, p_pf.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, p_d + 2 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn factor(
        self,
        parent: &ClauseId,
        keep_lit: &usize,
        drop_lit: &usize,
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
        let keep_idx_in_child = if *keep_lit < *drop_lit {
            *keep_lit
        } else {
            *keep_lit - 1
        };
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (idx, p_lit) in p_lits.iter().enumerate() {
                let (target_idx, eq_flip) = if idx == *drop_lit {
                    (keep_idx_in_child, *eq_flipped)
                } else if idx < *drop_lit {
                    (idx, false)
                } else {
                    (idx - 1, false)
                };
                p_args.push(adapt_bar_lit(
                    ext,
                    p_lit,
                    bar_child[target_idx].clone(),
                    eq_flip,
                    &env,
                    rec,
                )?);
            }
            apply_clause_to_falsum(ext, p_pf.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, p_d + 2 + p_lits.len() + g_lits.len()))
    }

    pub(super) fn equality_factoring(
        self,
        parent: &ClauseId,
        lit1: &usize,
        lit2: &usize,
        flip1: &bool,
        flip2: &bool,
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
        let lit2_in_child = 1 + if *lit2 < *lit1 { *lit2 } else { *lit2 - 1 };
        let pf = prove_clause_curried(sk_ctx, g_lits, &env, rec, |ext, bar_child, sh, rec| {
            // `g_lits[0]` is `¬(t = t')`, so `bar_child[0]` IS DIRECTLY `t = t'` (ZERO DNE!).
            let pf_t_eq_tp = &bar_child[0];
            let mut p_args = Vec::with_capacity(p_lits.len());
            for (idx, p_lit) in p_lits.iter().enumerate() {
                if idx == *lit1 {
                    let lit1_t = env.to_canonical_lit(p_lit);
                    let lit1_sc = ext
                        .scoped_term(&lit1_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ext_s = ext.extend_hypothesis(lit1_sc.clone());
                    let h_l1 = rec.use_hypothesis_in(&ext_s, 0)?;
                    let pf_s_eq_t = if *flip1 {
                        rec.prove_symm_in(&ext_s, h_l1)?
                    } else {
                        h_l1
                    };
                    let pf_s_eq_tp =
                        rec.prove_trans_in(&ext_s, pf_s_eq_t, pf_t_eq_tp.weaken_hypotheses(1))?;
                    let aligned = if *flip2 {
                        rec.prove_symm_in(&ext_s, pf_s_eq_tp)?
                    } else {
                        pf_s_eq_tp
                    };
                    let fal = rec.prove_not_elim_in(
                        &ext_s,
                        aligned,
                        bar_child[lit2_in_child].weaken_hypotheses(1),
                    )?;
                    p_args.push(rec.prove_not_intro_in(ext, lit1_sc, fal)?);
                } else {
                    let target_idx = 1 + if idx < *lit1 { idx } else { idx - 1 };
                    p_args.push(bar_child[target_idx].clone());
                }
            }
            apply_clause_to_falsum(ext, p_pf.weaken_hypotheses(sh), &p_lits, p_args, rec)
        })?;
        Ok((pf, p_d + 4 + p_lits.len() + g_lits.len()))
    }
}
