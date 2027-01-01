//! Classical rules reconstructed from falsity, negation and case analysis.
use super::*;
impl<G: Clone + Ord> FactPool<G> {
    pub(super) fn imp_falsum_dne(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        p: usize,
        id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `(A → False) → False`, prove `A` via `prove_by_contradiction_in`.
        let p_pf = self.materialize(p, sub_ctx, rec)?;
        let a_t = self.facts[id].term.clone();
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_a_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(a_t.clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext1 = sub_ctx.extend_hypothesis(not_a_sc);
        let a_sc_1 = ext1
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext2 = ext1.extend_hypothesis(a_sc_1.clone());
        let a_pf_2 = rec.use_hypothesis_in(&ext2, 0)?;
        let not_a_pf_2 = rec.use_hypothesis_in(&ext2, 1)?;
        let fal_2 = rec.prove_not_elim_in(&ext2, a_pf_2, not_a_pf_2)?;
        let a_to_fal = rec.prove_imp_intro(a_sc_1, fal_2)?;
        let fal_1 = rec.prove_imp_elim(p_pf.weaken_hypotheses(1), a_to_fal)?;
        rec.prove_by_contradiction_in(sub_ctx, &a_sc, fal_1)
    }

    pub(super) fn imp_falsum_and_left(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        p: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `(A → (B → False)) → False`, prove `A` classically.
        let p_pf = self.materialize(p, sub_ctx, rec)?;
        let (a_t, b_t) = match p_pf.statement().term() {
            CanonicalTerm::Imp(lhs, rhs) if *rhs.as_ref() == CanonicalTerm::Falsum => {
                match lhs.as_ref() {
                    CanonicalTerm::Imp(a, inner) => match inner.as_ref() {
                        CanonicalTerm::Imp(b, f2) if *f2.as_ref() == CanonicalTerm::Falsum => {
                            (a.as_ref().clone(), b.as_ref().clone())
                        }
                        _ => return Err(ReconstructError::CoreCheck),
                    },
                    _ => return Err(ReconstructError::CoreCheck),
                }
            }
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_a_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(a_t.clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext1 = sub_ctx.extend_hypothesis(not_a_sc);
        let a_sc_1 = ext1
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext2 = ext1.extend_hypothesis(a_sc_1.clone());
        let a_pf_2 = rec.use_hypothesis_in(&ext2, 0)?;
        let not_a_pf_2 = rec.use_hypothesis_in(&ext2, 1)?;
        let b_imp_fal_sc = ext2
            .scoped_term(&CanonicalTerm::Imp(
                Arc::new(b_t),
                Arc::new(CanonicalTerm::Falsum),
            ))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_imp_fal =
            rec.prove_from_contradiction_in(&ext2, a_pf_2, not_a_pf_2, &b_imp_fal_sc)?;
        let outer_imp = rec.prove_imp_intro(a_sc_1, b_imp_fal)?;
        let fal_1 = rec.prove_imp_elim(p_pf.weaken_hypotheses(1), outer_imp)?;
        rec.prove_by_contradiction_in(sub_ctx, &a_sc, fal_1)
    }

    pub(super) fn imp_falsum_and_right(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        p: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `(A → (B → False)) → False`, prove `B` classically.
        let p_pf = self.materialize(p, sub_ctx, rec)?;
        let (a_t, b_t) = match p_pf.statement().term() {
            CanonicalTerm::Imp(lhs, rhs) if *rhs.as_ref() == CanonicalTerm::Falsum => {
                match lhs.as_ref() {
                    CanonicalTerm::Imp(a, inner) => match inner.as_ref() {
                        CanonicalTerm::Imp(b, f2) if *f2.as_ref() == CanonicalTerm::Falsum => {
                            (a.as_ref().clone(), b.as_ref().clone())
                        }
                        _ => return Err(ReconstructError::CoreCheck),
                    },
                    _ => return Err(ReconstructError::CoreCheck),
                }
            }
            _ => return Err(ReconstructError::CoreCheck),
        };
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_b_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(b_t.clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext1 = sub_ctx.extend_hypothesis(not_b_sc);
        let a_sc_1 = ext1
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext2 = ext1.extend_hypothesis(a_sc_1.clone());
        let b_sc_2 = ext2
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext3 = ext2.extend_hypothesis(b_sc_2.clone());
        let b_pf_3 = rec.use_hypothesis_in(&ext3, 0)?;
        let not_b_pf_3 = rec.use_hypothesis_in(&ext3, 2)?;
        let fal_3 = rec.prove_not_elim_in(&ext3, b_pf_3, not_b_pf_3)?;
        let b_to_fal = rec.prove_imp_intro(b_sc_2, fal_3)?;
        let outer_imp = rec.prove_imp_intro(a_sc_1, b_to_fal)?;
        let fal_1 = rec.prove_imp_elim(p_pf.weaken_hypotheses(1), outer_imp)?;
        rec.prove_by_contradiction_in(sub_ctx, &b_sc, fal_1)
    }

    pub(super) fn modus_tollens(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        imp_id: usize,
        neg_b_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `A → B` and `¬B`, prove `¬A`:
        // assume `A`, derive `B`, contradict `¬B`.
        let imp_pf = self.materialize(imp_id, sub_ctx, rec)?;
        let neg_b_pf = self.materialize(neg_b_id, sub_ctx, rec)?;
        let a_term = match imp_pf.statement().term() {
            CanonicalTerm::Imp(a, _) => a.as_ref().clone(),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_scoped = sub_ctx
            .scoped_term(&a_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(a_scoped.clone());
        let a_pf = rec.use_hypothesis_in(&ext, 0)?;
        let b_pf = rec.prove_imp_elim(imp_pf.weaken_hypotheses(1), a_pf)?;
        let falsum = rec.prove_not_elim_in(&ext, b_pf, neg_b_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, a_scoped, falsum)
    }

    pub(super) fn iff_neg_mp(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        eq_id: usize,
        neg_a_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `A =_Prop B` and `¬A`, prove `¬B`:
        // assume `B`, derive `A` via symm+eq_mp, contradict `¬A`.
        let eq_pf = self.materialize(eq_id, sub_ctx, rec)?;
        let neg_a_pf = self.materialize(neg_a_id, sub_ctx, rec)?;
        let b_term = match eq_pf.statement().term() {
            CanonicalTerm::Eq(_, _, b) => b.as_ref().clone(),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let b_scoped = sub_ctx
            .scoped_term(&b_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(b_scoped.clone());
        let b_pf = rec.use_hypothesis_in(&ext, 0)?;
        let sym = rec.prove_symm_in(&ext, eq_pf.weaken_hypotheses(1))?;
        let a_pf = rec.prove_eq_mp(sym, b_pf)?;
        let falsum = rec.prove_not_elim_in(&ext, a_pf, neg_a_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, b_scoped, falsum)
    }

    pub(super) fn iff_neg_mpr(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        eq_id: usize,
        neg_b_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `A =_Prop B` and `¬B`, prove `¬A`:
        // assume `A`, derive `B` via eq_mp, contradict `¬B`.
        let eq_pf = self.materialize(eq_id, sub_ctx, rec)?;
        let neg_b_pf = self.materialize(neg_b_id, sub_ctx, rec)?;
        let a_term = match eq_pf.statement().term() {
            CanonicalTerm::Eq(_, a, _) => a.as_ref().clone(),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_scoped = sub_ctx
            .scoped_term(&a_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(a_scoped.clone());
        let a_pf = rec.use_hypothesis_in(&ext, 0)?;
        let b_pf = rec.prove_eq_mp(eq_pf.weaken_hypotheses(1), a_pf)?;
        let falsum = rec.prove_not_elim_in(&ext, b_pf, neg_b_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, a_scoped, falsum)
    }

    pub(super) fn not_or_left(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_or_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A ∨ B)`, prove `¬A`.
        let neg_or_pf = self.materialize(neg_or_id, sub_ctx, rec)?;
        let (a_t, b_t) = match neg_or_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::Or(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(a_sc.clone());
        let a_pf = rec.use_hypothesis_in(&ext, 0)?;
        let b_sc = ext
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let or_pf = rec.prove_or_left_in(&ext, a_pf, b_sc)?;
        let falsum = rec.prove_not_elim_in(&ext, or_pf, neg_or_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, a_sc, falsum)
    }

    pub(super) fn not_or_right(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_or_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A ∨ B)`, prove `¬B`.
        let neg_or_pf = self.materialize(neg_or_id, sub_ctx, rec)?;
        let (a_t, b_t) = match neg_or_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::Or(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(b_sc.clone());
        let b_pf = rec.use_hypothesis_in(&ext, 0)?;
        let a_sc = ext
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let or_pf = rec.prove_or_right_in(&ext, a_sc, b_pf)?;
        let falsum = rec.prove_not_elim_in(&ext, or_pf, neg_or_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, b_sc, falsum)
    }

    pub(super) fn not_imp_left(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_imp_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A → B)`, prove `A` classically:
        // assume `¬A`, build `A → B` via ex_falso, contradict `¬(A → B)`.
        let neg_imp_pf = self.materialize(neg_imp_id, sub_ctx, rec)?;
        let (a_t, b_t) = match neg_imp_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::Imp(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let not_a_sc = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(a_t.clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext1 = sub_ctx.extend_hypothesis(not_a_sc);
        let a_sc_1 = ext1
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext2 = ext1.extend_hypothesis(a_sc_1.clone());
        let a_pf = rec.use_hypothesis_in(&ext2, 0)?;
        let not_a_pf = rec.use_hypothesis_in(&ext2, 1)?;
        let b_sc_2 = ext2
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_pf = rec.prove_from_contradiction_in(&ext2, a_pf, not_a_pf, &b_sc_2)?;
        let imp_pf = rec.prove_imp_intro(a_sc_1, b_pf)?;
        let falsum = rec.prove_not_elim_in(&ext1, imp_pf, neg_imp_pf.weaken_hypotheses(1))?;
        rec.prove_by_contradiction_in(sub_ctx, &a_sc, falsum)
    }

    pub(super) fn not_imp_right(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_imp_id: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A → B)`, prove `¬B`:
        // assume `B`, build `A → B` ignoring `A`, contradict `¬(A → B)`.
        let neg_imp_pf = self.materialize(neg_imp_id, sub_ctx, rec)?;
        let (a_t, b_t) = match neg_imp_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::Imp(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext1 = sub_ctx.extend_hypothesis(b_sc.clone());
        let a_sc_1 = ext1
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext2 = ext1.extend_hypothesis(a_sc_1.clone());
        let b_pf_2 = rec.use_hypothesis_in(&ext2, 1)?;
        let imp_pf = rec.prove_imp_intro(a_sc_1, b_pf_2)?;
        let falsum = rec.prove_not_elim_in(&ext1, imp_pf, neg_imp_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, b_sc, falsum)
    }

    pub(super) fn not_and_left(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_and: usize,
        right: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A ∧ B)` and `B`, prove `¬A`.
        let neg_and_pf = self.materialize(neg_and, sub_ctx, rec)?;
        let right_pf = self.materialize(right, sub_ctx, rec)?;
        let a_t = match neg_and_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::And(a, _) => a.as_ref().clone(),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(a_sc.clone());
        let a_pf = rec.use_hypothesis_in(&ext, 0)?;
        let conj = rec.prove_and_intro(a_pf, right_pf.weaken_hypotheses(1))?;
        let falsum = rec.prove_not_elim_in(&ext, conj, neg_and_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, a_sc, falsum)
    }

    pub(super) fn not_and_right(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        neg_and: usize,
        left: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `¬(A ∧ B)` and `A`, prove `¬B`.
        let neg_and_pf = self.materialize(neg_and, sub_ctx, rec)?;
        let left_pf = self.materialize(left, sub_ctx, rec)?;
        let b_t = match neg_and_pf.statement().term() {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::And(_, b) => b.as_ref().clone(),
                _ => return Err(ReconstructError::CoreCheck),
            },
            _ => return Err(ReconstructError::CoreCheck),
        };
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext = sub_ctx.extend_hypothesis(b_sc.clone());
        let b_pf = rec.use_hypothesis_in(&ext, 0)?;
        let conj = rec.prove_and_intro(left_pf.weaken_hypotheses(1), b_pf)?;
        let falsum = rec.prove_not_elim_in(&ext, conj, neg_and_pf.weaken_hypotheses(1))?;
        rec.prove_not_intro_in(sub_ctx, b_sc, falsum)
    }

    pub(super) fn disj_syll_left(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        disj: usize,
        neg_left: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `A ∨ B` and `¬A`, prove `B`.
        let disj_pf = self.materialize(disj, sub_ctx, rec)?;
        let neg_l_pf = self.materialize(neg_left, sub_ctx, rec)?;
        let (a_t, b_t) = match disj_pf.statement().term() {
            CanonicalTerm::Or(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        // Left branch: A → B (by contradiction with ¬A)
        let ext_l = sub_ctx.extend_hypothesis(a_sc.clone());
        let a_pf = rec.use_hypothesis_in(&ext_l, 0)?;
        let b_from_a =
            rec.prove_from_contradiction_in(&ext_l, a_pf, neg_l_pf.weaken_hypotheses(1), &b_sc)?;
        let left_imp = rec.prove_imp_intro(a_sc, b_from_a)?;
        // Right branch: B → B
        let ext_r = sub_ctx.extend_hypothesis(b_sc.clone());
        let b_pf = rec.use_hypothesis_in(&ext_r, 0)?;
        let right_imp = rec.prove_imp_intro(b_sc, b_pf)?;
        rec.prove_or_elim_in(sub_ctx, disj_pf, left_imp, right_imp)
    }

    pub(super) fn disj_syll_right(
        &mut self,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        disj: usize,
        neg_right: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Given `A ∨ B` and `¬B`, prove `A`.
        let disj_pf = self.materialize(disj, sub_ctx, rec)?;
        let neg_r_pf = self.materialize(neg_right, sub_ctx, rec)?;
        let (a_t, b_t) = match disj_pf.statement().term() {
            CanonicalTerm::Or(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let a_sc = sub_ctx
            .scoped_term(&a_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let b_sc = sub_ctx
            .scoped_term(&b_t)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let ext_l = sub_ctx.extend_hypothesis(a_sc.clone());
        let a_pf = rec.use_hypothesis_in(&ext_l, 0)?;
        let left_imp = rec.prove_imp_intro(a_sc.clone(), a_pf)?;
        let ext_r = sub_ctx.extend_hypothesis(b_sc.clone());
        let b_pf = rec.use_hypothesis_in(&ext_r, 0)?;
        let a_from_b =
            rec.prove_from_contradiction_in(&ext_r, b_pf, neg_r_pf.weaken_hypotheses(1), &a_sc)?;
        let right_imp = rec.prove_imp_intro(b_sc, a_from_b)?;
        rec.prove_or_elim_in(sub_ctx, disj_pf, left_imp, right_imp)
    }
}
