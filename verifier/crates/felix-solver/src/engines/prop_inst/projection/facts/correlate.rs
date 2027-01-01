//! A conjunction may fix several output parameters simultaneously. Propagate
//! those constraints through defining equations before matching independent
//! typing premises. All equations and conditions remain proof obligations.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Imp};

enum Anchor {
    Name,
    Application,
}

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    matches!(p.goal.term(), And(..))
        && p.premises.iter().take(MAX_RULES).any(|rule| {
            let (n, s, t) = conclusion(rule.fact.term());
            n > 0 && s > n && s <= 2 * MAX_RULES && matches!(t, And(..))
        })
}
pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    for (i, rule) in p.premises.iter().take(MAX_RULES).enumerate() {
        let (types, mut result) = strip_foralls(rule.fact.term());
        if types.len() > MAX_RULES || types.iter().any(|t| t != &Set) {
            continue;
        }
        let mut guards = vec![];
        while let Imp(g, b) = result {
            guards.push(g.as_ref());
            if guards.len() > 2 * MAX_RULES {
                return None;
            }
            result = b;
        }
        if !matches!(result, And(..)) || !guards.iter().any(|t| matches!(t, Eq(Set, ..))) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; types.len()];
        let exact = match_pattern(result, p.goal.term(), slots.len(), 0, &mut slots);
        let mut db = Local::projected(ctx, budget)?;
        if !exact {
            slots.fill(None);
            if !db.match_output(result, p.goal.term(), &mut slots, budget, MAX_DEPTH) {
                continue;
            }
        }
        db.propagate(&guards, &mut slots, budget, Anchor::Name)?;
        if slots.iter().any(Option::is_none) {
            db.propagate(&guards, &mut slots, budget, Anchor::Application)?;
        }
        if slots.iter().any(Option::is_none) {
            db.bind_from_atoms(rule.fact.term(), &mut slots, budget)?;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let steps = args.len() + guards.len();
        if !budget.consume_work(steps) {
            return None;
        }
        if exact {
            db.contract_inputs(&args, budget, rec)?;
        }
        let mut trial = rec.clone();
        let theorem = trial.use_premise_in(ctx, i).ok()?;
        let proof =
            backchain::apply_with(ctx, theorem, steps, args.into_iter(), &mut trial, |g, r| {
                db.guard(g, budget, r, 6).or_else(|| {
                    if let Eq(Set, x, y) = g {
                        db.link(x, y, budget, r)
                    } else {
                        None
                    }
                })
            });
        if let Some(pf) = proof {
            if let Some(pf) = db.transport_outputs(pf, p.goal.term(), budget, &mut trial, MAX_DEPTH)
            {
                *rec = trial;
                return Some(pf);
            }
        }
    }
    None
}
impl<G: Clone + Ord> Local<'_, G> {
    fn transport_outputs(
        &mut self,
        proof: BuiltProof<G>,
        target: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if proof.statement().term() == target {
            return Some(proof);
        }
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let And(a, b) = target {
            let l = rec.prove_and_left(proof.clone()).ok()?;
            let r = rec.prove_and_right(proof).ok()?;
            let l = self.transport_outputs(l, a, budget, rec, depth - 1)?;
            let r = self.transport_outputs(r, b, budget, rec, depth - 1)?;
            return rec.prove_and_intro(l, r).ok();
        }
        let change =
            self.by_components(proof.statement().term(), target, budget, rec, MAX_DEPTH)?;
        rec.prove_eq_mp(change, proof).ok()
    }

    /// Match named definitions first. If output parameters are still
    /// missing, an equation like f(x) = pair(y,z) can identify x from
    /// already fixed y and z. Ignore ambiguous substitutions.
    fn propagate(
        &self,
        guards: &[&Term<G>],
        slots: &mut Vec<Option<Term<G>>>,
        budget: &mut BudgetTracker,
        anchor: Anchor,
    ) -> Option<()> {
        let n = slots.len();
        for _ in 0..n {
            let prior = slots.iter().filter(|v| v.is_none()).count();
            if prior == 0 {
                break;
            }
            for &g in guards.iter().rev() {
                let Eq(Set, x, y) = g else {
                    continue;
                };
                let current = match (&anchor, x.as_ref()) {
                    (Anchor::Name, Bound(j)) => slots[n.checked_sub(j + 1)?].as_ref(),
                    (Anchor::Application, App(..)) => None,
                    _ => continue,
                };
                let mut choice = None;
                for fact in &self.pool.facts {
                    let Eq(Set, key, val) = &fact.term else {
                        continue;
                    };
                    if current.is_some_and(|known| known != key.as_ref()) {
                        continue;
                    }
                    if matches!(anchor, Anchor::Application)
                        && x.application_spine().0 != key.application_spine().0
                    {
                        continue;
                    }
                    if (matches!(anchor, Anchor::Name) || matches!(y.as_ref(), App(..)))
                        && y.application_spine().0 != val.application_spine().0
                    {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut next = slots.clone();
                    if !self.matches(g, &fact.term, &mut next, MAX_DEPTH) {
                        continue;
                    }
                    if choice.as_ref().is_some_and(|prev| prev != &next) {
                        choice = None;
                        break;
                    }
                    choice = Some(next);
                }
                if let Some(next) = choice {
                    *slots = next;
                }
            }
            if slots.iter().filter(|v| v.is_none()).count() >= prior {
                break;
            }
        }
        Some(())
    }
}
