//! A supplied equivalence may define an atomic predicate by a quantified
//! estimate. Match a second theorem against that estimate under its binders.
//! Rigid local names can abbreviate terms, but a local binder must never
//! become an argument of the outer theorem.
use super::*;
use CoreType::Prop;
use Term::{And, App, Eq, Exists, Forall, Imp};
mod projected;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if projected::relevant(p) {
        return true;
    }
    if !matches!(p.goal.term(), App(..)) || p.premises.len() > MAX_RULES {
        return false;
    }
    let head = p.goal.term().application_spine().0;
    p.premises.iter().any(|pr|{
        let (n,steps,out)=conclusion(pr.fact.term());
        n>0 && steps>n && matches!(out,Eq(Prop,left,right) if left.application_spine().0==head&&matches!(right.as_ref(),Forall(..)))
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if matches!(p.goal.term(), Eq(..)) {
        return projected::derive(p, budget, rec);
    }
    let mut db = Local::new(p.ctx, budget)?;
    for (index, law) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(law.fact.term());
        let Eq(Prop, left, right) = out else {
            continue;
        };
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || !matches!(right.as_ref(), Forall(..)) {
            continue;
        }
        if !budget.consume_work(steps) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(left, p.goal.term(), n, 0, &mut slots) {
            continue;
        }
        db.bind_from_equalities(law.fact.term(), &mut slots, budget)?;
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let run = || {
            let source = trial.use_premise_in(p.ctx, index).ok()?;
            let iff = backchain::apply_with(
                p.ctx,
                source,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| db.side_condition(g, budget, r),
            )?;
            let Eq(Prop, _, claim) = iff.statement().term() else {
                return None;
            };
            let proof = db.prove_quantified(claim, budget, &mut trial)?;
            let back = trial.prove_symm_in(p.ctx, iff).ok()?;
            trial.prove_eq_mp(back, proof).ok()
        };
        if let Some(pf) = run() {
            *rec = trial;
            return Some(pf);
        }
        db.discard_cache();
    }
    None
}

impl<G: Clone + Ord> Local<'_, G> {
    fn side_condition(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        let App(f, b) = goal else {
            return None;
        };
        if let Some(pf) = self.quantified(goal, rec) {
            return Some(pf);
        }
        let App(h, a) = f.as_ref() else {
            return None;
        };
        for (i, premise) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let Forall(_, body) = premise.fact.term() else {
                continue;
            };
            let reflexive = Term::app(
                Term::app(h.as_ref().clone(), Term::Bound(0)),
                Term::Bound(0),
            );
            if body.as_ref() != &reflexive {
                continue;
            }
            let eq = self
                .congruence(a, b, rec)
                .or_else(|| self.bridge_alias(a, b, rec))?;
            let law = rec.use_premise_in(self.ctx, i).ok()?;
            let instance = rec
                .prove_forall_elim(law, self.ctx.scoped_term(a).ok()?)
                .ok()?;
            let fun = rec.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
            let conversion = rec.prove_cong_app(fun, eq).ok()?;
            return rec.prove_eq_mp(conversion, instance).ok();
        }
        None
    }

    fn prove_quantified(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, source) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (types, mut t) = strip_foralls(source.fact.term());
            let n = types.len();
            if n > MAX_DEPTH {
                continue;
            }
            let mut steps = n;
            while let Imp(_, b) = t {
                t = b;
                steps += 1;
            }
            if steps > MAX_DEPTH * 2 || !matches!(t, Forall(..)) {
                continue;
            }
            let mut slots = vec![None; n];
            if !self.under(t, goal, &mut slots, 0, budget, MAX_DEPTH * 2) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_atoms(source.fact.term(), &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if !budget.consume_work(steps) {
                return None;
            }
            let mut trial = rec.clone();
            let law = trial.use_premise_in(self.ctx, i).ok()?;
            let Some(pf) = backchain::apply_with(
                self.ctx,
                law,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.side_condition(g, budget, r),
            ) else {
                self.discard_cache();
                continue;
            };
            let claim = pf.statement().clone();
            let child = self.ctx.extend_hypothesis(claim.clone());
            let Some(proof) = Local::new(&child, budget)?.known(goal, &mut trial) else {
                self.discard_cache();
                continue;
            };
            let use_it = trial.prove_imp_intro(claim, proof).ok()?;
            let result = trial.prove_imp_elim(use_it, pf).ok()?;
            *rec = trial;
            return Some(result);
        }
        None
    }

    pub(in super::super) fn under(
        &self,
        pattern: &Term<G>,
        goal: &Term<G>,
        slots: &mut [Option<Term<G>>],
        bound: usize,
        budget: &mut BudgetTracker,
        depth: usize,
    ) -> bool {
        if depth == 0 || !budget.consume_work(1) {
            return false;
        }
        if matches!(pattern, App(..) | Term::Bound(_) | Term::Global(_))
            && !contains_bound_below(pattern, bound)
            && !contains_bound_below(goal, bound)
        {
            let l = unshift_canonical(bound, 0, pattern);
            let r = unshift_canonical(bound, 0, goal);
            return self.matches(&l, &r, slots, MAX_DEPTH);
        }
        match (pattern, goal) {
            (Forall(a, p), Forall(b, q)) | (Exists(a, p), Exists(b, q)) => {
                a == b && self.under(p, q, slots, bound + 1, budget, depth - 1)
            }
            // A domain may name several functions' common input set.
            // Pin their identities in the conclusion before the guard.
            (Imp(p, q), Imp(x, y)) => {
                self.under(q, y, slots, bound, budget, depth - 1)
                    && self.under(p, x, slots, bound, budget, depth - 1)
            }
            (App(p, q), App(x, y)) | (And(p, q), And(x, y)) => {
                self.under(p, x, slots, bound, budget, depth - 1)
                    && self.under(q, y, slots, bound, budget, depth - 1)
            }
            _ => pattern == goal,
        }
    }
}
