//! Derive a local rule from a pointwise equivalence and a matching fact.
//! Keep the conclusion intact until every argument is fixed and every guard
//! is proved. This avoids guessing witnesses independently for each output.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};

impl<G: Clone + Ord> Local<'_, G> {
    pub(in super::super) fn embedded(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, h) in self.ctx.hypotheses().iter().enumerate() {
            let Term::Forall(_, body) = h.term() else {
                continue;
            };
            let Term::Eq(CoreType::Prop, left, right) = body.as_ref() else {
                continue;
            };
            for (trigger, outputs, reverse) in [(left, right, false), (right, left, true)] {
                if !matches!(
                    outputs.as_ref(),
                    Term::And(..) | Term::Forall(..) | Term::Exists(..)
                ) {
                    continue;
                }
                if matches!(goal, Term::App(..)) {
                    let mut args = [None];
                    if !budget.consume_work(1) {
                        return None;
                    }
                    if !match_pattern(trigger, goal, 1, 0, &mut args) {
                        continue;
                    }
                    let [Some(x)] = args else { continue };
                    let need = felix_core::instantiate_canonical(&x, outputs);
                    if let Some(input) = self.prove_input(&need, rec, MAX_DEPTH) {
                        let rule = rec.use_hypothesis_in(self.ctx, i).ok()?;
                        let mut eq = rec
                            .prove_forall_elim(rule, self.ctx.scoped_term(&x).ok()?)
                            .ok()?;
                        if !reverse {
                            eq = rec.prove_symm_in(self.ctx, eq).ok()?;
                        }
                        return rec.prove_eq_mp(eq, input).ok();
                    }
                    continue;
                }
                for (j, fact) in self.ctx.hypotheses().iter().enumerate() {
                    if std::mem::discriminant(trigger.as_ref())
                        != std::mem::discriminant(fact.term())
                    {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut slots = [None];
                    if !match_pattern(trigger, fact.term(), 1, 0, &mut slots) {
                        continue;
                    }
                    let [Some(x)] = slots else { continue };
                    let mut trial = rec.clone();
                    let source = trial.use_hypothesis_in(self.ctx, i).ok()?;
                    let mut eq = trial
                        .prove_forall_elim(source, self.ctx.scoped_term(&x).ok()?)
                        .ok()?;
                    if reverse {
                        eq = trial.prove_symm_in(self.ctx, eq).ok()?;
                    }
                    let arg = trial.use_hypothesis_in(self.ctx, j).ok()?;
                    let derived = trial.prove_eq_mp(eq, arg).ok()?;
                    let result = if matches!(goal, Term::Exists(..))
                        && matches!(derived.statement().term(), Term::Exists(..))
                    {
                        unpack::open(self.ctx, goal, derived, 0, budget, &mut trial)
                    } else {
                        self.use_rule(derived, goal, budget, &mut trial, MAX_DEPTH)
                    };
                    if let Some(pf) = result {
                        *rec = trial;
                        return Some(pf);
                    }
                    self.discard_cache();
                }
            }
        }
        None
    }

    pub(in super::super) fn use_rule(
        &mut self,
        rule: BuiltProof<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if matches!(goal, Term::Exists(..)) && matches!(rule.statement().term(), Term::Exists(..)) {
            // A projection may already be the complete required package,
            // expressed using rigid local names under its binders.
            if goal == rule.statement().term() {
                return Some(rule);
            }
            let mut current = rule;
            for (i, h) in self.ctx.hypotheses().iter().enumerate() {
                let Term::Eq(CoreType::Set, a, b) = h.term() else {
                    continue;
                };
                if !matches!(a.as_ref(), Term::Bound(_))
                    || !matches!(b.as_ref(), Term::Global(_) | Term::Intrinsic(_))
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let src = current.statement().term();
                let (next, changed) = replace_subterm(src, a, b, 0);
                if !changed {
                    continue;
                }
                let pred = build_leibniz_pred(src, a)?;
                let eq = rec.use_hypothesis_in(self.ctx, i).ok()?;
                current = rec
                    .prove_subst_eq_in(self.ctx, current, eq, &pred, &next)
                    .ok()?;
                if &next == goal {
                    return Some(current);
                }
            }
            return None;
        }
        if matches!(rule.statement().term(), Term::And(..)) {
            let left = rec.prove_and_left(rule.clone()).ok()?;
            if let Some(pf) = self.use_rule(left, goal, budget, rec, depth - 1) {
                return Some(pf);
            }
            let right = rec.prove_and_right(rule).ok()?;
            return self.use_rule(right, goal, budget, rec, depth - 1);
        }
        let (arity, steps, tail) = conclusion(rule.statement().term());
        if arity == 0 || steps > MAX_DEPTH || !matches!(tail, Term::And(..) | Term::Exists(..)) {
            return None;
        }
        let mut slots = vec![None; arity];
        if match_pattern(tail, goal, arity, 0, &mut slots) {
            if slots.iter().any(Option::is_none) {
                self.complete_inputs(rule.statement().term(), &mut slots, budget)?;
            }
            return self.derive(rule, steps, slots, rec);
        }
        // Expand at most one established alias in the entire goal. Restore
        // the original goal by Leibniz substitution, including under binders.
        for (name, alternatives) in &self.equations {
            if !matches!(name, Term::Bound(_) | Term::Global(_)) {
                continue;
            }
            for (value, id, flip) in alternatives {
                if !budget.consume_work(1) {
                    return None;
                }
                let (target, changed) = replace_subterm(goal, name, value, 0);
                slots.fill(None);
                if !changed || !match_pattern(tail, &target, arity, 0, &mut slots) {
                    continue;
                }
                let pred = build_leibniz_pred(goal, name)?;
                let mut eq = self.pool.materialize(*id, self.ctx, rec).ok()?;
                if !*flip {
                    eq = rec.prove_symm_in(self.ctx, eq).ok()?;
                }
                let pf = self.derive(rule, steps, slots, rec)?;
                return rec.prove_subst_eq_in(self.ctx, pf, eq, &pred, goal).ok();
            }
        }
        None
    }

    /// A quantified output can omit an input (for instance, the index of a
    /// family). Match projected guards against local facts, then require the
    /// entire instantiated antecedent before accepting any substitution.
    fn complete_inputs(
        &self,
        rule: &Term<G>,
        slots: &mut [Option<Term<G>>],
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        let mut body = rule;
        while let Term::Forall(_, b) = body {
            body = b;
        }
        let mut rest = body;
        while let Term::Imp(guard, b) = rest {
            rest = b;
            for atom in backchain::quantified::conjuncts(guard)? {
                if !matches!(atom, Term::App(..)) {
                    continue;
                }
                let head = atom.application_spine().0;
                for fact in &self.pool.facts {
                    if !matches!(fact.term, Term::App(..))
                        || fact.term.application_spine().0 != head
                    {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut next = slots.to_vec();
                    if !match_pattern(atom, &fact.term, slots.len(), 0, &mut next) {
                        continue;
                    }
                    let Some(args) = next.iter().cloned().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let applied = instantiate_many(body, &args);
                    let mut current = &applied;
                    while let Term::Imp(g, t) = current {
                        if !backchain::quantified::conjuncts(g)?
                            .into_iter()
                            .all(|a| self.pool.find(a).is_some())
                        {
                            break;
                        }
                        current = t;
                    }
                    if !matches!(current, Term::Imp(..)) {
                        slots.clone_from_slice(&next);
                        return Some(());
                    }
                }
            }
        }
        None
    }

    fn derive(
        &mut self,
        rule: BuiltProof<G>,
        steps: usize,
        slots: Vec<Option<Term<G>>>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
        backchain::apply_with(
            self.ctx,
            rule,
            steps,
            args.into_iter(),
            rec,
            |guard, rec| self.prove_input(guard, rec, MAX_DEPTH),
        )
    }

    fn prove_input(
        &mut self,
        t: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 {
            return None;
        }
        if let Term::And(a, b) = t {
            let left = self.prove_input(a, rec, depth - 1)?;
            let right = self.prove_input(b, rec, depth - 1)?;
            return rec.prove_and_intro(left, right).ok();
        }
        self.known(t, rec)
    }
}
