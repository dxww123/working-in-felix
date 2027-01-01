//! Recover a tuple of witnesses from rigid local facts. Prefer matches on
//! complete conjunctions and defining equations before looking at single
//! atoms. Ambiguous candidates do not fix a slot. Check every conjunct
//! again in the original context, including obligations under binders.
use super::*;
use CoreType::Set;
use Term::*;

pub(super) fn match_unique<G: Clone + Ord>(
    local: &Local<'_, G>,
    pattern: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    let mut chosen = None;
    for h in local.ctx.hypotheses() {
        if std::mem::discriminant(pattern) != std::mem::discriminant(h.term()) {
            continue;
        }
        if let App(..) = pattern {
            if pattern.application_spine().0 != h.term().application_spine().0 {
                continue;
            }
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut test = slots.to_vec();
        let matched = match pattern {
            Eq(..) | App(..) => local.matches(pattern, h.term(), &mut test, MAX_DEPTH),
            _ => match_pattern(pattern, h.term(), slots.len(), 0, &mut test),
        };
        if !matched {
            continue;
        }
        if chosen.as_ref().is_some_and(|old| old != &test) {
            return Some(());
        }
        chosen = Some(test);
    }
    if let Some(values) = chosen {
        slots.clone_from_slice(&values);
    }
    Some(())
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut body = problem.goal.term();
    let mut count = 0;
    while let Exists(Set, b) = body {
        count += 1;
        if count > MAX_DEPTH {
            return None;
        }
        body = b;
    }
    if !matches!(body, And(..)) || count < 2 {
        return None;
    }
    let atoms = backchain::quantified::conjuncts(body)?;
    if atoms.len() < count {
        return None;
    }
    let ctx = problem.ctx;
    let mut local = Local::new(ctx, budget)?;
    let mut slots = vec![None; count];
    let mut parts = vec![body];
    while let Some(term) = parts.pop() {
        if let And(a, b) = term {
            if !matches!(a.as_ref(), And(..)) {
                match_unique(&local, term, &mut slots, budget)?;
            }
            parts.extend([a.as_ref(), b.as_ref()]);
        }
    }
    for t in atoms.iter().rev().filter(|t| matches!(t, Eq(..))).chain(
        atoms
            .iter()
            .rev()
            .filter(|t| matches!(t, App(..) | Forall(..))),
    ) {
        if slots.iter().all(Option::is_some) {
            break;
        }
        match_unique(&local, t, &mut slots, budget)?;
    }
    let values = slots.into_iter().collect::<Option<Vec<_>>>()?;
    let mut inner = problem.goal.term().clone();
    let mut intro = Vec::new();
    let child = ctx.extend_binder(Set);
    for value in values {
        let Exists(Set, body) = &inner else {
            return None;
        };
        if !budget.consume_work(1) {
            return None;
        }
        intro.push((ctx.scoped_term(&value).ok()?, child.scoped_term(body).ok()?));
        inner = felix_core::instantiate_canonical(&value, body);
    }
    let mut proof = assemble(&mut local, &inner, budget, rec, MAX_DEPTH * 2)?;
    for (arg, body) in intro.into_iter().rev() {
        proof = rec.prove_exists_intro_in(ctx, arg, body, proof).ok()?;
    }
    Some(proof)
}

fn assemble<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let And(a, b) = goal {
        let left = assemble(local, a, budget, rec, depth - 1)?;
        let right = assemble(local, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if let Some(pf) = local.known(goal, rec) {
        return Some(pf);
    }
    if matches!(goal, Forall(..)) {
        return backchain::prove(local.ctx, goal, budget, rec, MAX_DEPTH);
    }
    None
}
