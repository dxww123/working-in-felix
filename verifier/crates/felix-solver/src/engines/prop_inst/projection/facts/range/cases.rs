//! Transfer a membership condition through a decomposition and prove
//! the same consequence on every branch of the supplied characterization.
use super::*;
use Term::Or;

impl<G: Clone + Ord> Local<'_, G> {
    // Pattern matching allows aliases of an argument. Equality elimination
    // requires its exact left side. Build the transport from local evidence
    // before applying the rule, or decline the match if there is no path.
    fn apply_characterization(
        &mut self,
        law: BuiltProof<G>,
        input: BuiltProof<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Prop, left, _) = law.statement().term() else {
            return None;
        };
        let actual = input.statement().term();
        let aligned = if actual == left.as_ref() {
            input
        } else {
            let change = self.congruence(actual, left, rec)?;
            rec.prove_eq_mp(change, input).ok()?
        };
        rec.prove_eq_mp(law, aligned).ok()
    }

    pub(super) fn through_cases(
        &mut self,
        scope: &ProofContext<G>,
        guard: &Term<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !rec.premises().iter().take(MAX_RULES).any(|p|
            matches!(conclusion(p.fact.term()).2,Eq(Prop,_,rhs) if matches!(rhs.as_ref(),Or(..)))){
            return None;
        }
        let (x, set) = member(guard)?;
        if member(goal)?.0 != x {
            return None;
        }
        let mut trial = rec.clone();
        let given = trial.use_hypothesis_in(self.ctx, 0).ok()?;
        let (input, law) = if let Some(direct) =
            self.characterization_where(guard, budget, &mut trial, |rhs| matches!(rhs, Or(..)))
        {
            (given, direct)
        } else {
            // Resolve the decomposition before assuming the element's
            // membership. A guard on an intermediate parameter can otherwise
            // bind it to the fresh element and hide the ambient decomposition.
            let eq = Local::projected(scope, budget)?
                .apply(set, budget, &mut trial, true)?
                .weaken_hypotheses(1);
            let App(f, _) = guard else {
                return None;
            };
            let head = trial.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
            let step = trial.prove_cong_app(head, eq).ok()?;
            let pf = self.apply_characterization(step, given, &mut trial)?;
            let law =
                self.characterization_where(pf.statement().term(), budget, &mut trial, |rhs| {
                    matches!(rhs, Or(..))
                })?;
            (pf, law)
        };
        let split = self.apply_characterization(law, input, &mut trial)?;
        let result = branches(self.ctx, split, goal, budget, &mut trial, MAX_DEPTH)?;
        *rec = trial;
        Some(result)
    }
}

fn branches<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    choice: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let Or(left, right) = choice.statement().term() else {
        let mut db = Local::projected(ctx, budget)?;
        return db
            .known(goal, rec)
            .or_else(|| db.through_inclusion(goal, budget, rec));
    };
    let mut prove = |term: &Term<G>| {
        let hyp = ctx.scoped_term(term).ok()?;
        let branch = ctx.extend_hypothesis(hyp.clone());
        let fact = rec.use_hypothesis_in(&branch, 0).ok()?;
        let done = branches(&branch, fact, goal, budget, rec, depth - 1)?;
        rec.prove_imp_intro(hyp, done).ok()
    };
    let a = prove(left)?;
    let b = prove(right)?;
    rec.prove_or_elim_in(ctx, choice, a, b).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    #[test]
    fn a_case_law_matching_an_alias_requires_an_explicit_transport() {
        let membership = |set| {
            Term::app(
                Term::app(Intrinsic(CoreIntrinsicTag::Member), Term::Global(0u32)),
                Term::Global(set),
            )
        };
        let root = ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(|_| Some(Set)),
        );
        let guard = membership(1);
        let goal = membership(3);
        let law = Eq(
            Prop,
            membership(2).into(),
            Or(goal.clone().into(), goal.clone().into()).into(),
        );
        let fact = root.scoped_term(&law).unwrap().close().unwrap();
        let rows = [SolverPremise {
            name: "rule",
            source: PremiseSource::Imported,
            fact: &fact,
        }];
        for (a, b, supported) in [(1, 2, true), (2, 1, true), (2, 4, false)] {
            let alias = Eq(Set, Term::Global(a).into(), Term::Global(b).into());
            let outer = root.extend_hypothesis(root.scoped_term(&alias).unwrap());
            let ctx = outer.extend_hypothesis(outer.scoped_term(&guard).unwrap());
            let mut budget = BudgetTracker::new(SolverBudget::default());
            let mut rec = ProofReconstructor::new(&ctx, &rows, 0, 2048);
            let mut db = Local::new(&ctx, &mut budget).unwrap();
            let result = db.through_cases(&outer, &guard, &goal, &mut budget, &mut rec);
            assert_eq!(rec.rejection(), None);
            assert_eq!(result.is_some(), supported);
            if let Some(proof) = result {
                let checked = replay_derivation(
                    ctx.foundation(),
                    ctx.global_typing(),
                    std::slice::from_ref(&fact),
                    ctx.types(),
                    ctx.hypotheses(),
                    proof.derivation(),
                )
                .unwrap();
                assert_eq!(checked.term(), &goal);
            } else {
                assert!(rec.into_used_premises().is_empty());
            }
        }
    }
}
