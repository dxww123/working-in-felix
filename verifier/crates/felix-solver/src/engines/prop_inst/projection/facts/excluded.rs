//! A pointwise equation can witness that an image avoids a value.
//! Use only explicit characterizations of the source and target sets,
//! and a supplied equivalence identifying the excluded preimage.
use super::*;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Forall, Imp, Not};

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Forall(Set, body) = p.goal.term() else {
        return false;
    };
    let Imp(_, tail) = body.as_ref() else {
        return false;
    };
    let And(eq, membership) = tail.as_ref() else {
        return false;
    };
    let Eq(Set, l, _) = eq.as_ref() else {
        return false;
    };
    if !matches!(membership.as_ref(),App(f,_) if matches!(f.as_ref(),App(_,x) if x==l)) {
        return false;
    }
    p.premises.iter().take(MAX_RULES).any(|pr|{
        matches!(conclusion(pr.fact.term()).2,Eq(Prop,x,y) if matches!((x.as_ref(),y.as_ref()),(Eq(Set,..),Eq(Set,..))))
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = p.goal.term() else {
        return None;
    };
    let Imp(guard, tail) = body.as_ref() else {
        return None;
    };
    let And(eq, member) = tail.as_ref() else {
        return None;
    };
    let scope = p.ctx.extend_binder(Set);
    let hyp = scope.scoped_term(guard).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let mut local = Local::new(&child, budget)?;
    local.project_inputs(budget, rec)?;
    let equation = local.image_at(eq, budget, rec)?;
    let in_image = local.avoid(member, &equation, budget, rec)?;
    let both = rec.prove_and_intro(equation, in_image).ok()?;
    let imp = rec.prove_imp_intro(hyp, both).ok()?;
    rec.prove_forall_intro_in(p.ctx, Set, imp).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Project positive conjuncts once. In particular, a membership in
    /// a restricted input set may establish the required larger domain.
    fn project_inputs(
        &mut self,
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        let initial = self.pool.facts.len();
        for (i, pr) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(pr.fact.term());
            if n != steps || n > MAX_DEPTH {
                continue;
            }
            let Eq(Prop, from, to) = out else {
                continue;
            };
            let And(left, _) = to.as_ref() else {
                continue;
            };
            if !matches!(left.as_ref(), App(..)) {
                continue;
            }
            for id in 0..initial {
                let fact = &self.pool.facts[id].term;
                if !matches!(fact,App(f,_) if matches!(f.as_ref(),App(_,x) if **x==Bound(0))) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(from, fact, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let root = self
                    .pool
                    .insert(pr.fact.term().clone(), FactOrigin::Premise(i))?;
                let at = self.pool.insert(
                    instantiate_many(out, &args),
                    FactOrigin::ForallElim(root, args.clone()),
                )?;
                let both = self
                    .pool
                    .insert(instantiate_many(to, &args), FactOrigin::IffMp(at, id))?;
                self.pool
                    .insert(instantiate_many(left, &args), FactOrigin::AndLeft(both))?;
            }
        }
        Some(())
    }

    fn image_at(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, x, y) = goal else {
            return None;
        };
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, count, tail) = conclusion(p.fact.term());
            if n > MAX_DEPTH || count > 2 * MAX_DEPTH || !matches!(tail, And(..)) {
                continue;
            }
            let mut slots = vec![None; n];
            self.bind_from_equalities(p.fact.term(), &mut slots, budget)?;
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let run = || {
                let law = trial.use_premise_in(self.ctx, i).ok()?;
                let bundle = backchain::apply_with(
                    self.ctx,
                    law,
                    count,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.known(g, r),
                )?;
                for part in backchain::conjuncts(bundle.statement().term())? {
                    if !matches!(part, Forall(Set, ..)) {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let all = backchain::project(self.ctx, bundle.clone(), part, &mut trial)?;
                    let at = trial
                        .prove_forall_elim(all, self.ctx.scoped_term(&Bound(0)).ok()?)
                        .ok()?;
                    let Imp(g, _) = at.statement().term() else {
                        continue;
                    };
                    let Some(input) = self.known(g, &mut trial) else {
                        continue;
                    };
                    let result = trial.prove_imp_elim(at, input).ok()?;
                    for e in backchain::conjuncts(result.statement().term())? {
                        let Eq(Set, a, b) = e else {
                            continue;
                        };
                        if !self.compatible(x, a, MAX_DEPTH) || !self.compatible(y, b, MAX_DEPTH) {
                            continue;
                        }
                        let l = self.congruence(x, a, &mut trial)?;
                        let r = self.congruence(b, y, &mut trial)?;
                        let step = if e == result.statement().term() {
                            result.clone()
                        } else {
                            backchain::project(self.ctx, result.clone(), e, &mut trial)?
                        };
                        let first = trial.prove_trans_in(self.ctx, l, step).ok()?;
                        return trial.prove_trans_in(self.ctx, first, r).ok();
                    }
                }
                None
            };
            if let Some(pf) = run() {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }

    fn avoid(
        &mut self,
        goal: &Term<G>,
        image: &BuiltProof<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let unfold = self.characterization(goal, budget, rec)?;
        let Eq(Prop, actual, body) = unfold.statement().term() else {
            return None;
        };
        let And(inside, negated) = body.as_ref() else {
            return None;
        };
        let Not(excluded) = negated.as_ref() else {
            return None;
        };
        let positive = self.input(inside, budget, rec, 3)?;
        let one = self.characterization(excluded, budget, rec)?;
        let Eq(Prop, restricted, equal) = one.statement().term() else {
            return None;
        };
        if restricted != excluded {
            return None;
        }
        let Eq(Set, l, z) = equal.as_ref() else {
            return None;
        };
        let Eq(Set, a, b) = image.statement().term() else {
            return None;
        };
        if l != a {
            return None;
        }
        let target = Eq(Set, b.clone(), z.clone());
        let preimage = self.characterization(&target, budget, rec)?;
        let Eq(Prop, test, input) = preimage.statement().term() else {
            return None;
        };
        let Eq(Set, u, v) = test.as_ref() else {
            return None;
        };
        let not = self.known(&Not(input.clone()), rec)?;
        let before = self.congruence(u, b, rec)?;
        let after = self.congruence(z, v, rec)?;
        let inv = rec.prove_symm_in(self.ctx, image.clone()).ok()?;
        let first = rec.prove_trans_in(self.ctx, before, inv).ok()?;
        let hyp = self.ctx.scoped_term(excluded).ok()?;
        let child = self.ctx.extend_hypothesis(hyp.clone());
        let h = rec.use_hypothesis_in(&child, 0).ok()?;
        let eq = rec.prove_eq_mp(one.weaken_hypotheses(1), h).ok()?;
        let step = rec
            .prove_trans_in(&child, first.weaken_hypotheses(1), eq)
            .ok()?;
        let reached = rec
            .prove_trans_in(&child, step, after.weaken_hypotheses(1))
            .ok()?;
        let impossible = rec
            .prove_eq_mp(preimage.weaken_hypotheses(1), reached)
            .ok()?;
        let falsehood = rec
            .prove_not_elim_in(&child, impossible, not.weaken_hypotheses(1))
            .ok()?;
        let negative = rec.prove_not_intro_in(self.ctx, hyp, falsehood).ok()?;
        let both = rec.prove_and_intro(positive, negative).ok()?;
        let back = self.congruence(actual, goal, rec)?;
        let inverse = rec.prove_symm_in(self.ctx, unfold).ok()?;
        let proved = rec.prove_eq_mp(inverse, both).ok()?;
        rec.prove_eq_mp(back, proved).ok()
    }

    fn characterization(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        self.characterization_where(goal, budget, rec, |_| true)
    }

    pub(super) fn characterization_where(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        accepts: impl Fn(&Term<G>) -> bool,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, tail) = conclusion(p.fact.term());
            let Eq(Prop, l, r) = tail else {
                continue;
            };
            if !accepts(r) {
                continue;
            }
            if n > MAX_DEPTH
                || steps > 2 * MAX_DEPTH
                || std::mem::discriminant(l.as_ref()) != std::mem::discriminant(goal)
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !self.matches(l, goal, &mut slots, MAX_DEPTH) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_atoms(p.fact.term(), &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                rule,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| {
                    if let Some(pf) = self.known(g, r) {
                        return Some(pf);
                    }
                    let App(f, x) = g else {
                        return None;
                    };
                    let (alias, _, _) = self.equations.get(x)?.first()?.clone();
                    let via = Term::app(f.as_ref().clone(), alias);
                    let fact = self.known(&via, r)?;
                    let change = self.congruence(&via, g, r)?;
                    r.prove_eq_mp(change, fact).ok()
                },
            ) {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }
}
