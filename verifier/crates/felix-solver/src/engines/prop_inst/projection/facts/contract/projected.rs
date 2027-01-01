//! A pointwise package can be used at an image of the input variable.
//! Infer the image by matching just the requested output, then prove the
//! missing domain property with the current point in scope.
use super::*;
use CoreType::Set;

pub(super) fn relevant<G>(p: &SolverProblem<'_, G>) -> bool {
    matches!(p.goal.term(), Eq(Set, ..))
        && p.premises.len() <= MAX_RULES
        && p.premises.iter().any(|pr| {
            let (n, steps, end) = conclusion(pr.fact.term());
            if n == 0 || steps <= n || !matches!(end, Eq(Set, ..)) {
                return false;
            }
            let mut tail = pr.fact.term();
            while let Forall(_, b) = tail {
                tail = b;
            }
            while let Imp(g, b) = tail {
                if matches!(g.as_ref(), Forall(..)) {
                    return true;
                }
                tail = b;
            }
            false
        })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::new(p.ctx, budget)?;
    for (i, law) in p.premises.iter().enumerate() {
        let (n, count, out) = conclusion(law.fact.term());
        if n > MAX_DEPTH || count > MAX_DEPTH * 2 || !matches!(out, Eq(Set, ..)) {
            continue;
        }
        if !budget.consume_work(count) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, p.goal.term(), n, 0, &mut slots) {
            continue;
        }
        let (_, mut body) = strip_foralls(law.fact.term());
        while let Imp(g, b) = body {
            body = b;
            if slots.iter().all(Option::is_some) {
                break;
            }
            if !matches!(g.as_ref(), App(..) | Eq(Set, ..)) {
                continue;
            }
            let mut candidate = None;
            for fact in &local.pool.facts {
                if std::mem::discriminant(g.as_ref()) != std::mem::discriminant(&fact.term) {
                    continue;
                }
                if matches!(g.as_ref(), App(..))
                    && g.application_spine().0 != fact.term.application_spine().0
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut test = slots.clone();
                if match_pattern(g, &fact.term, n, 0, &mut test) {
                    if candidate.as_ref().is_some_and(|old| old != &test) {
                        candidate = None;
                        break;
                    }
                    candidate = Some(test);
                }
            }
            if let Some(next) = candidate {
                slots = next;
            }
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let source = trial.use_premise_in(p.ctx, i).ok()?;
        if let Some(proof) = backchain::apply_with(
            p.ctx,
            source,
            count,
            args.into_iter(),
            &mut trial,
            |g, r| local.known(g, r).or_else(|| pointwise(p.ctx, g, budget, r)),
        ) {
            *rec = trial;
            return Some(proof);
        }
        local.discard_cache();
    }
    None
}

fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = goal else {
        return None;
    };
    let Imp(check, needed) = body.as_ref() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(check).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let mut local = Local::new(&child, budget)?;
    for id in 0..local.pool.facts.len() {
        let Forall(Set, body) = &local.pool.facts[id].term else {
            continue;
        };
        let Imp(_, bundle) = body.as_ref() else {
            continue;
        };
        if !matches!(bundle.as_ref(), And(..)) {
            continue;
        }
        let mut arg = None;
        for part in backchain::conjuncts(bundle)? {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slot = [None];
            if match_pattern(part, needed, 1, 0, &mut slot) {
                [arg] = slot;
                break;
            }
        }
        let Some(arg) = arg else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = local.pool.materialize(id, &child, &mut trial).ok()?;
        let at = trial
            .prove_forall_elim(rule, child.scoped_term(&arg).ok()?)
            .ok()?;
        let Imp(g, _) = at.statement().term() else {
            return None;
        };
        let Some(pf) = local
            .known(g, &mut trial)
            .or_else(|| local.apply_at(g, budget, &mut trial, false, 3))
        else {
            local.discard_cache();
            continue;
        };
        let all = trial.prove_imp_elim(at, pf).ok()?;
        let part = backchain::project(&child, all, needed, &mut trial)?;
        let imp = trial.prove_imp_intro(hyp, part).ok()?;
        let proof = trial.prove_forall_intro_in(ctx, Set, imp).ok()?;
        *rec = trial;
        return Some(proof);
    }
    None
}
