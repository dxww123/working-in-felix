//! An enclosing parameter may be existential in the goal but already
//! determined by a local condition. Infer it without referring to any of
//! the inner binders and prove the complete body after substitution.
use super::*;

pub(super) fn supply<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    body: &Term<G>,
    opened: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || opened == 0 {
        return None;
    }
    let guards = outer_conditions(body, budget)?;
    let patterns = guards.iter().collect::<Vec<_>>();
    let choices = inputs::candidates(local, &patterns, vec![None], budget)?;
    let ctx = local.ctx;
    for row in choices {
        let [Some(argument)] = row.as_slice() else {
            continue;
        };
        if !budget.consume_work(1) {
            return None;
        }
        let target = instantiate_canonical(argument, body);
        let mut trial = rec.clone();
        let Some(proof) = build(local, &target, opened, budget, &mut trial, depth) else {
            local.discard_cache();
            continue;
        };
        let witness = ctx.scoped_term(argument).ok()?;
        let conclusion = ctx.extend_binder(Set).scoped_term(body).ok()?;
        let result = trial
            .prove_exists_intro_in(ctx, witness, conclusion, proof)
            .ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}

fn outer_conditions<G: Clone + Ord>(
    mut term: &Term<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Term<G>>> {
    let mut inner = 0;
    while let Exists(Set, body) = term {
        inner += 1;
        if inner >= MAX_DEPTH {
            return None;
        }
        term = body;
    }
    let mut out = Vec::new();
    for part in backchain::quantified::conjuncts(term)? {
        if !budget.consume_work(1) {
            return None;
        }
        if matches!(part, App(..))
            && !contains_bound_below(part, inner)
            && contains_bound_below(part, inner + 1)
        {
            out.push(unshift_canonical(inner, 0, part));
        }
    }
    (!out.is_empty()).then_some(out)
}
