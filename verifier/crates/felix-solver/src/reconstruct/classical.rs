//! Derived propositional equivalences, case analysis and classical connectives.
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType, FoundationAxiomTag, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

use super::{ProofReconstructor, ReconstructError};

impl<G: Clone + Ord> ProofReconstructor<'_, G> {
    /// Derive `A =_Prop B` from `a_to_b : A → B` and `b_to_a : B → A` using `PropositionalExtensionality`.
    pub fn prove_prop_eq_from_iff_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        a: ScopedCheckedCore<G>,
        b: ScopedCheckedCore<G>,
        a_to_b: BuiltProof<G>,
        b_to_a: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let pe =
            self.use_foundation_in(sub_ctx, FoundationAxiomTag::PropositionalExtensionality)?;
        let pe_a = self.prove_forall_elim(pe, a)?;
        let pe_ab = self.prove_forall_elim(pe_a, b)?;
        let imp2 = self.prove_imp_elim(pe_ab, a_to_b)?;
        self.prove_imp_elim(imp2, b_to_a)
    }

    /// Derive `P =_Prop ⊤` from `p_pf : P` in `sub_ctx` (8 kernel nodes).
    pub fn prove_eq_truth_from_pos_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        p_sc: ScopedCheckedCore<G>,
        p_pf: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let top_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Truth)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_p = sub_ctx.extend_hypothesis(p_sc.clone());
        let top_in_p = self.prove_truth_in(&ctx_p)?;
        let p_to_top = self.prove_imp_intro(p_sc.clone(), top_in_p)?;
        let top_to_p = self.prove_imp_intro(top_sc.clone(), p_pf.weaken_hypotheses(1))?;
        self.prove_prop_eq_from_iff_in(sub_ctx, p_sc, top_sc, p_to_top, top_to_p)
    }

    /// Derive `P =_Prop ⊥` from `not_p_pf : ¬P` in `sub_ctx` (9 kernel nodes).
    pub fn prove_eq_falsum_from_neg_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        p_sc: ScopedCheckedCore<G>,
        not_p_pf: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let bot_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Falsum)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_p = sub_ctx.extend_hypothesis(p_sc.clone());
        let h_p = self.use_hypothesis_in(&ctx_p, 0)?;
        let fal_in_p = self.prove_not_elim_in(&ctx_p, h_p, not_p_pf.weaken_hypotheses(1))?;
        let p_to_bot = self.prove_imp_intro(p_sc.clone(), fal_in_p)?;
        let ctx_bot = sub_ctx.extend_hypothesis(bot_sc.clone());
        let h_bot = self.use_hypothesis_in(&ctx_bot, 0)?;
        let p_in_bot_sc = ctx_bot
            .scoped_term(p_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let p_in_bot = self.prove_ex_falso(h_bot, &p_in_bot_sc)?;
        let bot_to_p = self.prove_imp_intro(bot_sc.clone(), p_in_bot)?;
        self.prove_prop_eq_from_iff_in(sub_ctx, p_sc, bot_sc, p_to_bot, bot_to_p)
    }

    /// Classical Boolean case split on `p_sc : Prop` in `sub_ctx` (~25 kernel nodes):
    /// given `pf_when_top : goal` proved in `sub_ctx.extend_hypothesis(P =_Prop ⊤)` and
    /// `pf_when_bot : goal` proved in `sub_ctx.extend_hypothesis(P =_Prop ⊥)`, proves `goal` in `sub_ctx`.
    pub fn prove_by_bool_cases_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        p_sc: ScopedCheckedCore<G>,
        goal_sc: &ScopedCheckedCore<G>,
        pf_when_top: BuiltProof<G>,
        pf_when_bot: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let eq_top_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(p_sc.term().clone()),
                Arc::new(CanonicalTerm::Truth),
            ))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let eq_bot_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(p_sc.term().clone()),
                Arc::new(CanonicalTerm::Falsum),
            ))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let imp_top = self.prove_imp_intro(eq_top_sc, pf_when_top)?;
        let imp_bot = self.prove_imp_intro(eq_bot_sc, pf_when_bot)?;

        // Fast path when proving `⊥`: avoid introducing `¬⊥` and `prove_by_contradiction_in` (~10 fewer nodes!).
        if *goal_sc.term() == CanonicalTerm::Falsum {
            let ctx_p = sub_ctx.extend_hypothesis(p_sc.clone());
            let h_p = self.use_hypothesis_in(&ctx_p, 0)?;
            let p_in_p = ctx_p
                .scoped_term(p_sc.term())
                .map_err(|_| ReconstructError::CoreCheck)?;
            let eq_top_pf = self.prove_eq_truth_from_pos_in(&ctx_p, p_in_p, h_p)?;
            let fal_p = self.prove_imp_elim(imp_top.weaken_hypotheses(1), eq_top_pf)?;
            let not_p_pf = self.prove_not_intro_in(sub_ctx, p_sc.clone(), fal_p)?;
            let eq_bot_pf = self.prove_eq_falsum_from_neg_in(sub_ctx, p_sc, not_p_pf)?;
            return self.prove_imp_elim(imp_bot, eq_bot_pf);
        }

        let not_goal_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(goal_sc.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_ng = sub_ctx.extend_hypothesis(not_goal_sc);
        let p_in_ng = ctx_ng
            .scoped_term(p_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;

        // In `ctx_ng.extend_hypothesis(P)`: derive `P = ⊤`, then `goal`, contradicting `¬goal`.
        let ctx_ng_p = ctx_ng.extend_hypothesis(p_in_ng.clone());
        let h_p = self.use_hypothesis_in(&ctx_ng_p, 0)?;
        let p_in_ng_p = ctx_ng_p
            .scoped_term(p_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let eq_top_pf = self.prove_eq_truth_from_pos_in(&ctx_ng_p, p_in_ng_p, h_p)?;
        let goal_from_top = self.prove_imp_elim(imp_top.weaken_hypotheses(2), eq_top_pf)?;
        let h_ng_2 = self.use_hypothesis_in(&ctx_ng_p, 1)?;
        let fal_p = self.prove_not_elim_in(&ctx_ng_p, goal_from_top, h_ng_2)?;
        let not_p_pf = self.prove_not_intro_in(&ctx_ng, p_in_ng.clone(), fal_p)?;

        // In `ctx_ng`: derive `P = ⊥`, then `goal`, contradicting `¬goal`.
        let eq_bot_pf = self.prove_eq_falsum_from_neg_in(&ctx_ng, p_in_ng, not_p_pf)?;
        let goal_from_bot = self.prove_imp_elim(imp_bot.weaken_hypotheses(1), eq_bot_pf)?;
        let h_ng_1 = self.use_hypothesis_in(&ctx_ng, 0)?;
        let fal_ng = self.prove_not_elim_in(&ctx_ng, goal_from_bot, h_ng_1)?;
        self.prove_by_contradiction_in(sub_ctx, goal_sc, fal_ng)
    }

    /// Eliminate a classical disjunction encoded as `(A → ⊥) → B` (`is_not = false`) or
    /// `(¬A) → B` (`is_not = true`) in `sub_ctx` (~11 kernel nodes).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_classical_disj_elim_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        disj_pf: BuiltProof<G>,
        is_not: bool,
        a_sc: ScopedCheckedCore<G>,
        b_sc: ScopedCheckedCore<G>,
        goal_sc: &ScopedCheckedCore<G>,
        pf_a: BuiltProof<G>,
        pf_b: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Fast path when proving `⊥`: discharge `¬A` (or `A → ⊥`) directly from `pf_a : ⊥`
        // and apply `B → ⊥` to `disj_pf ant_pf` (4 kernel nodes instead of 15, zero `DNE`).
        if *goal_sc.term() == CanonicalTerm::Falsum {
            let ant_pf = if is_not {
                self.prove_not_intro_in(sub_ctx, a_sc, pf_a)?
            } else {
                self.prove_imp_intro(a_sc, pf_a)?
            };
            let b_pf = self.prove_imp_elim(disj_pf, ant_pf)?;
            let imp_b = self.prove_imp_intro(b_sc, pf_b)?;
            return self.prove_imp_elim(imp_b, b_pf);
        }
        let imp_a = self.prove_imp_intro(a_sc.clone(), pf_a)?;
        let imp_b = self.prove_imp_intro(b_sc, pf_b)?;
        let not_goal_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(goal_sc.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_ng = sub_ctx.extend_hypothesis(not_goal_sc);
        let a_in_ng = ctx_ng
            .scoped_term(a_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_ng_a = ctx_ng.extend_hypothesis(a_in_ng.clone());
        let h_a = self.use_hypothesis_in(&ctx_ng_a, 0)?;
        let g_from_a = self.prove_imp_elim(imp_a.weaken_hypotheses(2), h_a)?;
        let h_ng_2 = self.use_hypothesis_in(&ctx_ng_a, 1)?;
        let fal_a = self.prove_not_elim_in(&ctx_ng_a, g_from_a, h_ng_2)?;
        let ant_pf = if is_not {
            self.prove_not_intro_in(&ctx_ng, a_in_ng, fal_a)?
        } else {
            self.prove_imp_intro(a_in_ng, fal_a)?
        };
        let b_pf = self.prove_imp_elim(disj_pf.weaken_hypotheses(1), ant_pf)?;
        let g_from_b = self.prove_imp_elim(imp_b.weaken_hypotheses(1), b_pf)?;
        let h_ng_1 = self.use_hypothesis_in(&ctx_ng, 0)?;
        let fal_ng = self.prove_not_elim_in(&ctx_ng, g_from_b, h_ng_1)?;
        self.prove_by_contradiction_in(sub_ctx, goal_sc, fal_ng)
    }

    /// Prove Felix classical conjunction `((A → (B → ⊥)) → ⊥)` from `pf_a : A` and `pf_b : B` in `sub_ctx` (5 nodes).
    pub fn prove_classical_and_intro_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        pf_a: BuiltProof<G>,
        pf_b: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let a_t = pf_a.statement().term().clone();
        let b_t = pf_b.statement().term().clone();
        let ant_t = CanonicalTerm::Imp(
            Arc::new(a_t),
            Arc::new(CanonicalTerm::Imp(
                Arc::new(b_t),
                Arc::new(CanonicalTerm::Falsum),
            )),
        );
        let ant_sc = sub_ctx
            .scoped_term(&ant_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(ant_sc.clone());
        let h = self.use_hypothesis_in(&ext, 0)?;
        let b_to_fal = self.prove_imp_elim(h, pf_a.weaken_hypotheses(1))?;
        let fal = self.prove_imp_elim(b_to_fal, pf_b.weaken_hypotheses(1))?;
        self.prove_imp_intro(ant_sc, fal)
    }

    /// Project left conjunct `A` from Felix classical conjunction `cand_pf : ((A → (B → ⊥)) → ⊥)` in `sub_ctx`.
    pub fn prove_classical_and_left_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        a_sc: ScopedCheckedCore<G>,
        b_t: &CanonicalTerm<G>,
        cand_pf: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let not_a_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(a_sc.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_na = sub_ctx.extend_hypothesis(not_a_sc);
        let a_in_na = ctx_na
            .scoped_term(a_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_na_a = ctx_na.extend_hypothesis(a_in_na.clone());
        let h_a = self.use_hypothesis_in(&ctx_na_a, 0)?;
        let h_na = self.use_hypothesis_in(&ctx_na_a, 1)?;
        let fal_a = self.prove_not_elim_in(&ctx_na_a, h_a, h_na)?;
        let b_to_fal_sc = ctx_na_a
            .scoped_term(&CanonicalTerm::Imp(
                Arc::new(b_t.clone()),
                Arc::new(CanonicalTerm::Falsum),
            ))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_to_fal = self.prove_ex_falso(fal_a, &b_to_fal_sc)?;
        let a_to_b_to_fal = self.prove_imp_intro(a_in_na, b_to_fal)?;
        let fal = self.prove_imp_elim(cand_pf.weaken_hypotheses(1), a_to_b_to_fal)?;
        self.prove_by_contradiction_in(sub_ctx, &a_sc, fal)
    }

    /// Project right conjunct `B` from Felix classical conjunction `cand_pf : ((A → (B → ⊥)) → ⊥)` in `sub_ctx`.
    pub fn prove_classical_and_right_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        a_t: &CanonicalTerm<G>,
        b_sc: ScopedCheckedCore<G>,
        cand_pf: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let not_b_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(b_sc.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_nb = sub_ctx.extend_hypothesis(not_b_sc);
        let a_in_nb = ctx_nb
            .scoped_term(a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_nb_a = ctx_nb.extend_hypothesis(a_in_nb.clone());
        let b_in_nba = ctx_nb_a
            .scoped_term(b_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_nb_ab = ctx_nb_a.extend_hypothesis(b_in_nba.clone());
        let h_b = self.use_hypothesis_in(&ctx_nb_ab, 0)?;
        let h_nb = self.use_hypothesis_in(&ctx_nb_ab, 2)?;
        let fal_b = self.prove_not_elim_in(&ctx_nb_ab, h_b, h_nb)?;
        let b_to_fal = self.prove_imp_intro(b_in_nba, fal_b)?;
        let a_to_b_to_fal = self.prove_imp_intro(a_in_nb, b_to_fal)?;
        let fal = self.prove_imp_elim(cand_pf.weaken_hypotheses(1), a_to_b_to_fal)?;
        self.prove_by_contradiction_in(sub_ctx, &b_sc, fal)
    }

    /// Derive `∃x:dom_ty. ¬(f @ x =_cod g @ x)` from `not_eq_pf : ¬(f =_{fun_ty} g)`
    /// (or `(f = g) → ⊥`) in `sub_ctx` via classical contradiction + `prove_fun_ext_in`!
    #[allow(clippy::too_many_arguments)]
    pub fn prove_neg_ext_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        dom_ty: CoreType,
        cod_ty: CoreType,
        f_t: &CanonicalTerm<G>,
        g_t: &CanonicalTerm<G>,
        not_eq_pf: BuiltProof<G>,
        is_imp_falsum: bool,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let fun_ty = CoreType::Arrow(Arc::new(dom_ty.clone()), Arc::new(cod_ty.clone()));
        let f_s1 = felix_core::shift_canonical(1, 0, f_t);
        let g_s1 = felix_core::shift_canonical(1, 0, g_t);
        let pt_eq = CanonicalTerm::Eq(
            cod_ty,
            Arc::new(CanonicalTerm::App(
                Arc::new(f_s1),
                Arc::new(CanonicalTerm::Bound(0)),
            )),
            Arc::new(CanonicalTerm::App(
                Arc::new(g_s1),
                Arc::new(CanonicalTerm::Bound(0)),
            )),
        );
        let ex_body = CanonicalTerm::Not(Arc::new(pt_eq.clone()));
        let ex_t = CanonicalTerm::Exists(dom_ty.clone(), Arc::new(ex_body.clone()));
        let ex_sc = sub_ctx
            .scoped_term(&ex_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_ex_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(ex_t)))
            .map_err(|_| ReconstructError::CoreCheck)?;
        // Assume `h_no : ¬(∃x:dom. ¬(f @ x = g @ x))`.
        let ctx_no = sub_ctx.extend_hypothesis(not_ex_sc);
        // Extend binder `x : dom`, prove `f @ x = g @ x` by contradiction.
        let ctx_no_x = ctx_no.extend_binder(dom_ty.clone());
        let pt_eq_sc = ctx_no_x
            .scoped_term(&pt_eq)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_pt_sc = ctx_no_x
            .scoped_term(&ex_body)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_no_xh = ctx_no_x.extend_hypothesis(not_pt_sc);
        let h_npt = self.use_hypothesis_in(&ctx_no_xh, 0)?;
        let x_sc = ctx_no_xh
            .scoped_term(&CanonicalTerm::Bound(0))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_no_xh_y = ctx_no_xh.extend_binder(dom_ty.clone());
        let ex_body_s1 = felix_core::shift_canonical(1, 1, &ex_body);
        let ex_body_sc = ctx_no_xh_y
            .scoped_term(&ex_body_s1)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ex_pf = self.prove_exists_intro_in(&ctx_no_xh, x_sc, ex_body_sc, h_npt)?;
        let h_no = self.use_hypothesis_in(&ctx_no_xh, 1)?;
        let fal_x = self.prove_not_elim_in(&ctx_no_xh, ex_pf, h_no)?;
        let pt_pf = self.prove_by_contradiction_in(&ctx_no_x, &pt_eq_sc, fal_x)?;
        let fg_pf = self.prove_fun_ext_in(&ctx_no, dom_ty, fun_ty, f_t, g_t, pt_pf)?;
        let neq_sh = not_eq_pf.weaken_hypotheses(1);
        let fal = if is_imp_falsum {
            self.prove_imp_elim(neq_sh, fg_pf)?
        } else {
            self.prove_not_elim_in(&ctx_no, fg_pf, neq_sh)?
        };
        self.prove_by_contradiction_in(sub_ctx, &ex_sc, fal)
    }

    /// Prove `A ∨ B` in `sub_ctx` given `b_given_not_a : B` proved under `sub_ctx.extend_hypothesis(¬A)`.
    pub fn prove_classical_or_goal_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        a_sc: ScopedCheckedCore<G>,
        b_sc: ScopedCheckedCore<G>,
        b_given_not_a: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let or_t = CanonicalTerm::Or(Arc::new(a_sc.term().clone()), Arc::new(b_sc.term().clone()));
        let or_sc = sub_ctx
            .scoped_term(&or_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_or_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(or_t)))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_a_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(a_sc.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        // `¬A → B` in `sub_ctx`, then weaken into `ctx_nor = sub_ctx + ¬(A ∨ B)`.
        let imp_na_b = self.prove_imp_intro(not_a_sc, b_given_not_a)?;
        let ctx_nor = sub_ctx.extend_hypothesis(not_or_sc);
        // Prove `¬A` under `ctx_nor`: assume `A`, derive `A ∨ B`, contradict `¬(A ∨ B)`.
        let a_in_nor = ctx_nor
            .scoped_term(a_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ctx_nor_a = ctx_nor.extend_hypothesis(a_in_nor.clone());
        let h_a = self.use_hypothesis_in(&ctx_nor_a, 0)?;
        let b_in_nora = ctx_nor_a
            .scoped_term(b_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let or_l = self.prove_or_left_in(&ctx_nor_a, h_a, b_in_nora)?;
        let h_nor_a = self.use_hypothesis_in(&ctx_nor_a, 1)?;
        let fal_a = self.prove_not_elim_in(&ctx_nor_a, or_l, h_nor_a)?;
        let not_a_pf = self.prove_not_intro_in(&ctx_nor, a_in_nor, fal_a)?;
        // Detach `B`, inject `A ∨ B`, contradict `¬(A ∨ B)`.
        let b_pf = self.prove_imp_elim(imp_na_b.weaken_hypotheses(1), not_a_pf)?;
        let a_in_nor2 = ctx_nor
            .scoped_term(a_sc.term())
            .map_err(|_| ReconstructError::CoreCheck)?;
        let or_r = self.prove_or_right_in(&ctx_nor, a_in_nor2, b_pf)?;
        let h_nor = self.use_hypothesis_in(&ctx_nor, 0)?;
        let fal = self.prove_not_elim_in(&ctx_nor, or_r, h_nor)?;
        self.prove_by_contradiction_in(sub_ctx, &or_sc, fal)
    }
}
