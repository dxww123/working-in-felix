//! When an operation in a rule's conclusion simplifies away, matching
//! the conclusion can miss the rule entirely. A quantified local premise
//! can still determine the operation and its operands. Match it as a whole,
//! keeping its bound variables rigid, then check the result by congruence.
use super::*;
use Term::{App, Forall};

#[cfg(test)]
mod tests;

// A local bound on the pointwise variable can be an alias for the
// rule's bound. Its consequent still fixes operands. The whole quantified
// hypothesis must be proved after instantiation, including that bound.
fn bind<G: Clone + Eq>(
    pattern: &Term<G>,
    fact: &Term<G>,
    fixed: &[Option<Term<G>>],
) -> Option<Vec<Option<Term<G>>>> {
    let mut slots = fixed.to_vec();
    if !match_pattern(pattern, fact, slots.len(), 0, &mut slots) {
        let (Forall(a, p), Forall(b, t)) = (pattern, fact) else {
            return None;
        };
        let (Term::Imp(_, x), Term::Imp(_, y)) = (p.as_ref(), t.as_ref()) else {
            return None;
        };
        slots.clone_from_slice(fixed);
        if a != b || !match_pattern(x, y, slots.len(), 1, &mut slots) {
            return None;
        }
    }
    (slots != fixed).then_some(slots)
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    rules: &[Schema<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !rules
        .iter()
        .any(|r| r.guards.iter().any(|g| matches!(g, Forall(..))))
        || problem.ctx.hypotheses().is_empty()
        || problem.ctx.hypotheses().len() > 128
        || problem.premises.len() > MAX_RULES
    {
        return None;
    }
    let (head, actual) = problem.goal.term().application_spine();
    for rule in rules {
        if !rule.guards.iter().any(|g| matches!(g, Forall(..)))
            || !rule
                .guards
                .iter()
                .any(|g| matches!(g, App(..)) && g.application_spine().0 == head)
        {
            continue;
        }
        let (_, patterns) = rule.output.application_spine();
        if patterns.len() != actual.len() || !patterns.iter().any(|p| matches!(p, App(..))) {
            continue;
        }
        let mut fixed = vec![None; rule.arity];
        // Copy the rigid positions before considering any local guard.
        // Delay computed positions until the argument contracts are known.
        if !patterns
            .iter()
            .zip(&actual)
            .all(|(p, a)| matches!(p, App(..)) || match_pattern(p, a, rule.arity, 0, &mut fixed))
        {
            continue;
        }
        for pattern in rule.guards.iter().filter(|g| matches!(g, Forall(..))) {
            for h in problem.ctx.hypotheses() {
                if !matches!(h.term(), Forall(..)) {
                    continue;
                }
                budget.consume_work(1).then_some(())?;
                let Some(mut slots) = bind(pattern, h.term(), &fixed) else {
                    continue;
                };
                if slots.iter().any(Option::is_none) {
                    backchain::quantified::bind_inputs(
                        problem.ctx,
                        problem.premises[rule.index].fact.term(),
                        &mut slots,
                        budget,
                    )?;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mark = rec.checkpoint();
                if let Some(pf) = instantiate(problem, rule, args, budget, rec) {
                    return Some(pf);
                }
                rec.rollback(mark);
            }
        }
    }
    None
}

fn instantiate<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    rule: &Schema<'_, G>,
    args: Vec<Term<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let steps = rule.arity + rule.guards.len();
    budget.consume_work(steps).then_some(())?;
    let mut local = Local::projected(p.ctx, budget)?;
    local.contract_inputs(&args, budget, rec)?;
    let output = instantiate_many(rule.output, &args);
    let target = p.goal.term();
    let transport = if &output == target {
        None
    } else {
        Some(local.by_components(&output, target, budget, rec, MAX_DEPTH)?)
    };
    let src = rec.use_premise_in(p.ctx, rule.index).ok()?;
    let pf = backchain::apply_with(p.ctx, src, steps, args.into_iter(), rec, |g, r| {
        local.known(g, r).or_else(|| match g {
            App(..) => local.apply(g, budget, r, false),
            _ => None,
        })
    })?;
    match transport {
        Some(eq) => rec.prove_eq_mp(eq, pf).ok(),
        None => Some(pf),
    }
}
