//! Instantiate pointwise agreement laws by joining their typing guards.
//! A guard may describe a constructed object whose type follows from the
//! types of its arguments. Project only these facts into the inner proof.
use super::*;
use backchain::quantified::AtomIndex;
use felix_core::shift_canonical;
use CoreType::Set;
use Term::*;
#[cfg(test)]
mod tests;

struct Rule<'a, G> {
    arity: usize,
    guards: Vec<&'a Term<G>>,
    output: &'a Term<G>,
}

fn parse<G>(mut term: &Term<G>) -> Option<Rule<'_, G>> {
    let mut arity = 0;
    while let Forall(Set, body) = term {
        arity += 1;
        if arity > 12 {
            return None;
        }
        term = body;
    }
    let mut guards = Vec::new();
    while let Imp(input, tail) = term {
        if guards.len() >= 8 {
            return None;
        }
        guards.push(input.as_ref());
        term = tail;
    }
    Some(Rule {
        arity,
        guards,
        output: term,
    })
}

fn agreement<G>(law: &Rule<'_, G>) -> bool {
    matches!(law.output, Eq(Set, a, b) if matches!(a.as_ref(),Bound(_)) && matches!(b.as_ref(),Bound(_)))
        && law.guards.len() >= 2
        && matches!(law.guards.last(),Some(Forall(Set,t)) if matches!(t.as_ref(),Imp(_,b) if matches!(b.as_ref(), Eq(Set,..))))
}

pub(super) fn attempt<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    if problem.premises.len() > 64 || ctx.hypotheses().len() > 96 {
        return None;
    }
    let (index, law) = problem.premises.iter().enumerate().find_map(|(i, p)| {
        let rule = parse(p.fact.term())?;
        agreement(&rule).then_some((i, rule))
    })?;
    let mut slice = budget.with_work_cap(1792.min(budget.remaining_work() / 8 * 7));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let result = prove_law(problem, index, law, &mut slice, &mut trial);
    let spent = budget.settle(before, &slice);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}

fn prove_law<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    index: usize,
    law: Rule<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let mut slots = vec![None; law.arity];
    if !match_pattern(law.output, problem.goal.term(), slots.len(), 0, &mut slots) {
        return None;
    }
    let mut facts = AtomIndex::new();
    for h in ctx.hypotheses() {
        if !budget.consume_work(1) {
            return None;
        }
        if let Some(parts) = backchain::quantified::conjuncts(h.term()) {
            for fact in parts.into_iter().filter(|p| matches!(p, App(..))) {
                facts.insert(fact, budget)?;
            }
        }
    }
    let mut proofs = Vec::new();
    let mut support = Vec::new();
    let (point, guards) = law.guards.split_last()?;
    for guard in guards {
        let pf = derive(ctx, guard, &mut slots, &facts, &mut support, budget, rec)?;
        proofs.push(pf);
    }
    let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
    let claim = instantiate_many(point, &args);
    proofs.push(pointwise(ctx, &claim, &support, budget, rec)?);
    let rule = rec.use_premise_in(ctx, index).ok()?;
    let mut proofs = proofs.into_iter();
    backchain::apply_with(
        ctx,
        rule,
        law.arity + law.guards.len(),
        args.into_iter(),
        rec,
        |_, _| proofs.next(),
    )
}

fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guard: &Term<G>,
    slots: &mut [Option<Term<G>>],
    facts: &AtomIndex<'_, G>,
    support: &mut Vec<Term<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(fact) = facts.matching(guard, slots, budget) {
        support.push(fact.clone());
        return backchain::prove(ctx, fact, budget, rec, 4);
    }
    let (head, args) = guard.application_spine();
    let Bound(ix) = *args.first()? else {
        return None;
    };
    let subject = slots
        .get(slots.len().checked_sub(ix + 1)?)?
        .as_ref()?
        .clone();
    // Only consider introductions for the same relation and constructed
    // subject. Never combine all ground terms in a Cartesian product.
    'rules: for (i, p) in rec.premises().iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        let Some(rule) = parse(p.fact.term()) else {
            continue;
        };
        let (op, out) = rule.output.application_spine();
        if head != op || args.len() != out.len() || !matches!(out[0], App(..)) {
            continue;
        }
        let mut local = vec![None; rule.arity];
        if !match_pattern(out[0], &subject, local.len(), 0, &mut local) {
            continue;
        }
        let mut inputs = Vec::new();
        for cond in &rule.guards {
            let Some(fact) = facts.matching(cond, &mut local, budget) else {
                continue 'rules;
            };
            inputs.push(fact);
        }
        let Some(values) = local.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let actual = instantiate_many(rule.output, &values);
        let mut candidate = slots.to_vec();
        if !match_pattern(guard, &actual, candidate.len(), 0, &mut candidate) {
            continue;
        }
        slots.clone_from_slice(&candidate);
        support.extend(inputs.into_iter().cloned());
        let src = rec.use_premise_in(ctx, i).ok()?;
        return backchain::apply(
            ctx,
            src,
            rule.arity + rule.guards.len(),
            values.into_iter(),
            budget,
            rec,
            4,
        );
    }
    None
}

/// Prove the observation in a small context, including only universal
/// equations whose domain is the guard currently being introduced.
fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    claim: &Term<G>,
    support: &[Term<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = claim else {
        return None;
    };
    let Imp(guard, eq) = body.as_ref() else {
        return None;
    };
    let binder = ctx.extend_binder(Set);
    let input = binder.scoped_term(guard).ok()?;
    let ext = binder.extend_hypothesis(input.clone());
    let mut projected = vec![rec.use_hypothesis_in(&ext, 0).ok()?];
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if matches!(h.term(),Forall(Set,inner) if matches!(inner.as_ref(),Imp(domain,output) if domain==guard && matches!(output.as_ref(),Eq(Set,..))))
        {
            projected.push(rec.use_hypothesis_in(&ext, i + 1).ok()?);
        }
    }
    if projected.len() == 1 || projected.len() + support.len() > 12 {
        return None;
    }
    for fact in support {
        projected.push(backchain::prove(
            &ext,
            &shift_canonical(1, 0, fact),
            budget,
            rec,
            4,
        )?);
    }
    let result = backchain::witnesses::residual(&ext, eq, projected, budget, rec)?;
    let imp = rec.prove_imp_intro(input, result).ok()?;
    rec.prove_forall_intro_in(ctx, Set, imp).ok()
}
