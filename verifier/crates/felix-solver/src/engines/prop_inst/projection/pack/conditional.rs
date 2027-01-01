//! A witness may come with a pointwise guarantee stated using other
//! expressions. Open the requested binder and its guards. Apply the
//! corresponding local guarantee at that variable and transport its
//! conclusion by proved equations, including conditional rewrites.
use super::*;
use felix_core::shift_canonical;

fn output<G>(t: &Term<G>) -> Option<&Term<G>> {
    let Forall(Set, b) = t else { return None };
    if !matches!(b.as_ref(), Imp(..)) {
        return None;
    }
    let (n, steps, end) = conclusion(b);
    if n != 0 || steps > MAX_DEPTH || !matches!(end, App(..)) {
        return None;
    }
    Some(end.application_spine().0)
}

fn supplies<G: Clone + Ord>(term: &Term<G>, head: &Term<G>) -> bool {
    if output(term) == Some(head) {
        return true;
    }
    let Forall(Set, body) = term else {
        return false;
    };
    let (n, steps, out) = conclusion(body);
    n == 0
        && steps <= MAX_DEPTH
        && matches!(out, And(..))
        && backchain::conjuncts(out).is_some_and(|parts| {
            parts
                .iter()
                .any(|t| matches!(t, App(..)) && t.application_spine().0 == head)
        })
}

pub(super) fn matching<G: Clone + Ord>(source: &Term<G>, goal: &Term<G>) -> bool {
    let (Exists(Set, a), Exists(Set, b)) = (source, goal) else {
        return false;
    };
    let Some(left) = backchain::conjuncts(a) else {
        return false;
    };
    let Some(right) = backchain::conjuncts(b) else {
        return false;
    };
    left.into_iter()
        .filter_map(output)
        .any(|h| right.iter().any(|g| output(g) == Some(h)))
}

pub(super) fn adapt<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = goal else { return None };
    let head = output(goal)?;
    let scope = ctx.extend_binder(Set);
    let mut local = Local::projected(&scope, budget)?;
    for h in ctx.hypotheses() {
        if !budget.consume_work(1) {
            return None;
        }
        let Some(parts) = backchain::conjuncts(h.term()) else {
            continue;
        };
        for part in parts {
            if !supplies(part, head) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut trial = rec.clone();
            let shifted = shift_canonical(1, 0, part);
            let Some(pf) = local.known(&shifted, &mut trial) else {
                local.discard_cache();
                continue;
            };
            let instance = trial
                .prove_forall_elim(pf, scope.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            if let Some(result) =
                under_guards(&scope, body, instance, budget, &mut trial, MAX_DEPTH)
            {
                let proof = trial.prove_forall_intro_in(ctx, Set, result).ok()?;
                *rec = trial;
                return Some(proof);
            }
            local.discard_cache();
        }
    }
    None
}

fn under_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    source: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Imp(condition, tail) = goal {
        let condition = ctx.scoped_term(condition).ok()?;
        let child = ctx.extend_hypothesis(condition.clone());
        let result = under_guards(
            &child,
            tail,
            source.weaken_hypotheses(1),
            budget,
            rec,
            depth - 1,
        )?;
        return rec.prove_imp_intro(condition, result).ok();
    }
    let mut local = Local::projected(ctx, budget)?;
    let mut pf = source;
    while let Imp(g, _) = pf.statement().term() {
        let input = local.input(g, budget, rec, MAX_DEPTH)?;
        pf = rec.prove_imp_elim(pf, input).ok()?;
    }
    if pf.statement().term() == goal {
        return Some(pf);
    }
    if matches!(pf.statement().term(), And(..)) {
        for part in backchain::conjuncts(pf.statement().term())? {
            if !budget.consume_work(1) {
                return None;
            }
            if local.compatible(part, goal, MAX_DEPTH) {
                let leaf = backchain::project(ctx, pf.clone(), part, rec)?;
                if part == goal {
                    return Some(leaf);
                }
                let eq = local.congruence(part, goal, rec)?;
                return rec.prove_eq_mp(eq, leaf).ok();
            }
        }
        return None;
    }
    let eq = local.equal(pf.statement().term(), goal, budget, rec, MAX_DEPTH)?;
    rec.prove_eq_mp(eq, pf).ok()
}
