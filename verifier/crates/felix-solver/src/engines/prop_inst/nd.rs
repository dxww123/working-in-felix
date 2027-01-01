//! Natural deduction. The search shares its budget and reconstructor.
//! Limits are branch-local: sibling subgoals inherit the same allowances.
use super::*;
use instantiation::run_instantiation_wave;
use saturation::SatState;
mod alternatives;
mod leaf;
#[cfg(test)]
mod tests;

pub(super) fn prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    // The tracker includes nested congruence attempts, even when they fail.
    let before = budget.remaining_work();
    let mut search = Search {
        premises: problem.premises,
        budget,
        rec,
    };
    let limits = Limits {
        depth: 0,
        splits: MAX_SPLITS,
        backward: MAX_BWD_STEPS,
        classical: true,
    };
    let proof = search.prove(problem.ctx, problem.goal, &[], limits);
    *work += before - budget.remaining_work();
    proof
}

#[derive(Clone, Copy)]
struct Limits {
    depth: usize,
    splits: usize,
    backward: usize,
    classical: bool,
}
impl Limits {
    fn child(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }
}
struct Search<'s, 'p, 'r, G> {
    premises: &'s [SolverPremise<'p, G>],
    budget: &'s mut BudgetTracker,
    rec: &'s mut ProofReconstructor<'r, G>,
}

impl<G: Clone + Ord> Search<'_, '_, '_, G> {
    /// Only ordinary search misses can be followed by another alternative.
    fn searching(&self) -> Option<()> {
        (self.rec.rejection().is_none() && self.budget.rejection().is_none()).then_some(())
    }

    /// Commit only a complete alternative, including its final introduction
    /// or elimination. A failed child can leave earlier siblings installed.
    fn attempt(
        &mut self,
        build: impl FnOnce(&mut Self) -> Option<BuiltProof<G>>,
    ) -> Option<BuiltProof<G>> {
        self.searching()?;
        let mark = self.rec.checkpoint();
        let proof = build(self).filter(|_| self.searching().is_some());
        if proof.is_none() {
            self.rec.rollback(mark);
        }
        proof
    }

    fn attempt_in(
        &mut self,
        pool: &mut FactPool<G>,
        build: impl FnOnce(&mut Self, &mut FactPool<G>) -> Option<BuiltProof<G>>,
    ) -> Option<BuiltProof<G>> {
        let mark = pool.cache_mark();
        let proof = self.attempt(|s| build(s, pool));
        if proof.is_none() {
            pool.rollback_cache(mark);
        }
        proof
    }

    fn prove(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
    ) -> Option<BuiltProof<G>> {
        self.attempt(|s| s.introduce_or_close(sub_ctx, goal, opened_exists, limits))
    }

    fn introduce_or_close(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
    ) -> Option<BuiltProof<G>> {
        if limits.depth > MAX_ND_DEPTH {
            return None;
        }
        if !self.budget.consume_work(1) {
            return None;
        }

        let goal_term = goal.term();

        // Invertible introductions precede saturation. A failed biconditional
        // introduction still allows a direct proof from the pool.
        match goal_term {
            CanonicalTerm::Truth => return self.rec.prove_truth_in(sub_ctx).ok(),
            CanonicalTerm::And(l, r) => {
                let l_sc = sub_ctx.scoped_term(l).ok()?;
                let r_sc = sub_ctx.scoped_term(r).ok()?;
                let l_pf = self.prove(sub_ctx, &l_sc, opened_exists, limits.child())?;
                let r_pf = self.prove(sub_ctx, &r_sc, opened_exists, limits.child())?;
                return self.rec.prove_and_intro(l_pf, r_pf).ok();
            }
            CanonicalTerm::Imp(a, b) => {
                let a_sc = sub_ctx.scoped_term(a).ok()?;
                let ext = sub_ctx.extend_hypothesis(a_sc.clone());
                let b_sc = ext.scoped_term(b).ok()?;
                let b_pf = self.prove(&ext, &b_sc, opened_exists, limits.child())?;
                return self.rec.prove_imp_intro(a_sc, b_pf).ok();
            }
            CanonicalTerm::Not(a) => {
                let a_sc = sub_ctx.scoped_term(a).ok()?;
                let ext = sub_ctx.extend_hypothesis(a_sc.clone());
                let falsum_sc = ext.scoped_term(&CanonicalTerm::Falsum).ok()?;
                let falsum_pf = self.prove(
                    &ext,
                    &falsum_sc,
                    opened_exists,
                    Limits {
                        classical: false,
                        ..limits.child()
                    },
                )?;
                return self.rec.prove_not_intro_in(sub_ctx, a_sc, falsum_pf).ok();
            }
            CanonicalTerm::Forall(ty, body) => {
                let ext = sub_ctx.extend_binder(ty.clone());
                let body_sc = ext.scoped_term(body).ok()?;
                let shifted_opened: Vec<CanonicalTerm<G>> = opened_exists
                    .iter()
                    .map(|t| felix_core::shift_canonical(1, 0, t))
                    .collect();
                let body_pf = self.prove(&ext, &body_sc, &shifted_opened, limits.child())?;
                return self
                    .rec
                    .prove_forall_intro_in(sub_ctx, ty.clone(), body_pf)
                    .ok();
            }
            CanonicalTerm::Eq(CoreType::Prop, a, b) => {
                // First try to prove `A → B` and `B → A` via PropositionalExtensionality.
                let a_sc = sub_ctx.scoped_term(a).ok()?;
                let b_sc = sub_ctx.scoped_term(b).ok()?;
                let ab_imp = sub_ctx
                    .scoped_term(&CanonicalTerm::Imp(a.clone(), b.clone()))
                    .ok()?;
                let ba_imp = sub_ctx
                    .scoped_term(&CanonicalTerm::Imp(b.clone(), a.clone()))
                    .ok()?;
                if let Some(proof) = self.attempt(|s| {
                    let ab = s.prove(sub_ctx, &ab_imp, opened_exists, limits.child())?;
                    let ba = s.prove(sub_ctx, &ba_imp, opened_exists, limits.child())?;
                    s.rec
                        .prove_prop_eq_from_iff_in(sub_ctx, a_sc, b_sc, ab, ba)
                        .ok()
                }) {
                    return Some(proof);
                }
            }
            _ => {}
        }

        self.searching()?;
        self.close(sub_ctx, goal, opened_exists, limits)
    }

    fn close(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
    ) -> Option<BuiltProof<G>> {
        let goal_term = goal.term();
        // Add local facts first to preserve the preferred proof origin.
        let mut pool = FactPool::new();
        for (ix, hyp) in sub_ctx.hypotheses().iter().enumerate() {
            pool.insert(hyp.term().clone(), FactOrigin::Hyp(ix));
        }
        // Frozen premises are closed. Embedding in a larger binder context
        // leaves every index unchanged, including those inside lambdas.
        for (ix, prem) in self.premises.iter().enumerate() {
            pool.insert(prem.fact.term().clone(), FactOrigin::Premise(ix));
        }

        let mut sat = SatState::default();
        let mut last_cc_extras: Option<usize> = None;

        // After the initial closure each wave adds only new instances.
        // Skip duplicate congruence work if its input facts are unchanged.
        for wave in 0..=MAX_INST_WAVES {
            if wave > 0 && run_instantiation_wave(sub_ctx, goal_term, &mut pool, self.budget) == 0 {
                break;
            }
            if !sat.saturate(&mut pool, self.budget) {
                return None;
            }
            if let Some(pf) = self.try_close_leaf(sub_ctx, goal, &mut pool, &mut last_cc_extras) {
                return Some(pf);
            }
            self.searching()?;
        }
        self.attempt_in(&mut pool, |s, p| {
            s.eliminate_exists(sub_ctx, goal, opened_exists, limits, p)
        })
        .or_else(|| {
            self.attempt_in(&mut pool, |s, p| {
                s.split_disjunction(sub_ctx, goal, opened_exists, limits, p)
            })
        })
        .or_else(|| {
            self.searching()?;
            self.unfold(sub_ctx, goal, opened_exists, limits, &mut pool)
        })
        .or_else(|| {
            self.searching()?;
            self.choose_side(sub_ctx, goal, opened_exists, limits)
        })
        .or_else(|| {
            self.searching()?;
            self.choose_witness(sub_ctx, goal, opened_exists, limits, &pool)
        })
        .or_else(|| {
            self.searching()?;
            self.contradiction(sub_ctx, goal, opened_exists, limits)
        })
    }
}
