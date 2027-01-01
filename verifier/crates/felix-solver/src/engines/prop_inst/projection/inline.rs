//! Infer parameters of a theorem whose outputs have local names. Inline
//! acyclic definitions in the matching pattern, then instantiate the
//! original theorem and discharge its actual premises, including equalities.
use super::*;
use crate::engines::patterns::substitution::replace_subterm;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Imp};

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    matches!(problem.goal.term(), And(..) | Eq(Set, ..))
        && problem.premises.iter().any(|p| {
            let (_, mut t) = strip_foralls(p.fact.term());
            let mut names = false;
            while let Imp(g, b) = t {
                names |= matches!(g.as_ref(),Eq(Set,x,_) if matches!(x.as_ref(),Bound(_)));
                t = b;
            }
            names && matches!(t, And(..))
        })
}

fn parameters<G: Clone + Ord>(
    rule: &Term<G>,
    pattern: &Term<G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Term<G>>> {
    let (types, mut t) = strip_foralls(rule);
    if types.len() > MAX_DEPTH || !types.iter().all(|ty| matches!(ty, Set)) {
        return None;
    }
    let mut defs = Vec::new();
    while let Imp(g, b) = t {
        t = b;
        let Eq(Set, x, value) = g.as_ref() else {
            continue;
        };
        let Bound(i) = x.as_ref() else {
            continue;
        };
        if *i < types.len() && !contains_bound_below(value, i + 1) {
            defs.push((*i, g.as_ref(), value.as_ref()));
        }
    }
    defs.sort_by_key(|d| d.0);
    let mut expanded = pattern.clone();
    for (i, _, rhs) in &defs {
        if !budget.consume_work(1)
            || prop_term_size_bounded(&expanded, 512) > 512
            || prop_term_size_bounded(rhs, 256) > 256
        {
            return None;
        }
        expanded = replace_subterm(&expanded, &Bound(*i), rhs, 0).0;
    }
    let mut slots = vec![None; types.len()];
    if !match_pattern(&expanded, target, slots.len(), 0, &mut slots) {
        return None;
    }
    for (_, guard, _) in defs.into_iter().rev() {
        if let Some(next) = witness::defined(guard, &slots) {
            slots = next;
        }
    }
    // A universally quantified equation can bind an earlier argument to
    // an expression of later parameters once every free variable of the
    // expression is fixed. Refuse cyclic or partially determined inputs.
    if slots.iter().any(Option::is_none) {
        let (_, mut rest) = strip_foralls(rule);
        while let Imp(g, b) = rest {
            rest = b;
            let Eq(Set, x, y) = g.as_ref() else {
                continue;
            };
            let Bound(j) = x.as_ref() else {
                continue;
            };
            let i = slots.len().checked_sub(j + 1)?;
            if slots[i].is_some() {
                continue;
            }
            let vars = felix_core::canonical_free_indices_with(
                &mut || budget.consume_work(1).then_some(()).ok_or(()),
                y,
            )
            .ok()?;
            if vars
                .iter()
                .any(|k| *k >= slots.len() || slots[slots.len() - 1 - k].is_none())
            {
                continue;
            }
            let args: Vec<_> = slots
                .iter()
                .map(|s| s.clone().unwrap_or(Bound(0)))
                .collect();
            slots[i] = Some(instantiate_many(y, &args));
        }
    }
    slots.into_iter().collect()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn select(
        &mut self,
        target: &Term<G>,
        rewrite: bool,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let rule = p.fact.term();
            let (_, steps, body) = conclusion(rule);
            if steps > 2 * MAX_DEPTH {
                continue;
            }
            for part in backchain::quantified::conjuncts(body)? {
                let pattern = match (part, rewrite) {
                    (Eq(Set, l, _), true) => l.as_ref(),
                    (App(..), false) => part,
                    _ => continue,
                };
                if pattern.application_spine().0 != target.application_spine().0 {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let Some(args) = parameters(rule, pattern, target, budget) else {
                    continue;
                };
                let out = instantiate_many(part, &args);
                let mut trial = rec.clone();
                let src = trial.use_premise_in(self.ctx, i).ok()?;
                let Some(pf) = backchain::apply_with(
                    self.ctx,
                    src,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.guard(g, budget, r, 6),
                ) else {
                    self.discard_cache();
                    continue;
                };
                let result = if pf.statement().term() == &out {
                    pf
                } else {
                    backchain::project(self.ctx, pf, &out, &mut trial)?
                };
                *rec = trial;
                return Some(result);
            }
        }
        None
    }

    fn reduce_once(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.direct(t, rec) {
            return Some(pf);
        }
        let App(f, x) = t else {
            return None;
        };
        if let Some(pf) = self.select(t, true, budget, rec) {
            return Some(pf);
        }
        if let Some(arg) = self.direct(x, rec) {
            let fun = rec.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
            return rec.prove_cong_app(fun, arg).ok();
        }
        None
    }

    pub(super) fn inlined(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        let ctx = self.ctx;
        match goal {
            And(a, b) => {
                let left = self.inlined(a, budget, rec, depth - 1)?;
                let right = self.inlined(b, budget, rec, depth - 1)?;
                rec.prove_and_intro(left, right).ok()
            }
            Eq(Set, a, b) => {
                let mut current = a.as_ref().clone();
                let mut steps = None;
                for _ in 0..MAX_DEPTH {
                    let step = self.reduce_once(&current, budget, rec)?;
                    let Eq(_, _, mid) = step.statement().term() else {
                        return None;
                    };
                    if mid.as_ref() == &current {
                        return None;
                    }
                    current = mid.as_ref().clone();
                    steps = Some(if let Some(start) = steps {
                        rec.prove_trans_in(ctx, start, step).ok()?
                    } else {
                        step
                    });
                    if &current == b.as_ref() {
                        return steps;
                    }
                }
                None
            }
            App(f, t) => {
                if let Some(pf) = self.select(goal, false, budget, rec) {
                    return Some(pf);
                }
                let App(rel, arg) = f.as_ref() else {
                    return None;
                };
                let edge = self.reduce_once(arg, budget, rec)?;
                let Eq(_, _, value) = edge.statement().term() else {
                    return None;
                };
                let next = Term::app(
                    Term::app(rel.as_ref().clone(), value.as_ref().clone()),
                    t.as_ref().clone(),
                );
                let have = self.inlined(&next, budget, rec, depth - 1)?;
                let fun = rec.prove_refl(&ctx.scoped_term(rel).ok()?).ok()?;
                let back = rec.prove_symm_in(ctx, edge).ok()?;
                let partial = rec.prove_cong_app(fun, back).ok()?;
                let last = rec.prove_refl(&ctx.scoped_term(t).ok()?).ok()?;
                let eq = rec.prove_cong_app(partial, last).ok()?;
                rec.prove_eq_mp(eq, have).ok()
            }
            _ => None,
        }
    }
}
