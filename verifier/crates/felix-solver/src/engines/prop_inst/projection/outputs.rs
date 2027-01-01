//! Match an atomic goal with one output of a guarded theorem, specializing
//! its parameters modulo visible aliases. Materialize only the matching
//! conjunction and project the selected atom after all guards are proved.
use super::*;
mod nested;

pub(super) fn relevant<G>(t: &Term<G>) -> bool {
    let (n, steps, end) = conclusion(t);
    n > 0 && n <= MAX_DEPTH && steps > n && steps <= 2 * MAX_DEPTH && extract_conj(end).is_some()
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::new(problem.ctx, budget)?;
    let goal = problem.goal.term();
    let mut deferred = Vec::new();
    for (i, p) in problem
        .premises
        .iter()
        .enumerate()
        .filter(|(_, p)| relevant(p.fact.term()))
        .take(MAX_RULES)
    {
        let (n, steps, body) = conclusion(p.fact.term());
        let mut stack = vec![body];
        while let Some(t) = stack.pop() {
            if !budget.consume_work(1) {
                return None;
            }
            if let Some((_, a, b)) = extract_conj(t) {
                stack.extend([b, a]);
                continue;
            }
            if matches!(t, Term::Forall(..)) {
                if deferred.len() < MAX_DEPTH && nested::relevant(t, goal) {
                    deferred.push((i, t));
                }
                continue;
            }
            if !matches!(t, Term::App(..)) {
                continue;
            }
            let mut slots = vec![None; n];
            if !local.matches(t, goal, &mut slots, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let instance = instantiate_many(t, &args);
            if !local.compatible(&instance, goal, MAX_DEPTH) {
                continue;
            }
            let mut trial = rec.clone();
            let theorem = trial.use_premise_in(problem.ctx, i).ok()?;
            let Some(conjunction) = backchain::apply_with(
                problem.ctx,
                theorem,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| local.known(g, r),
            ) else {
                local.discard_cache();
                continue;
            };
            let mut proof = backchain::project(problem.ctx, conjunction, &instance, &mut trial)?;
            if &instance != goal {
                let conversion = local.congruence(&instance, goal, &mut trial)?;
                proof = trial.prove_eq_mp(conversion, proof).ok()?;
            }
            *rec = trial;
            return Some(proof);
        }
    }
    if deferred.is_empty() {
        return None;
    }
    // Share one small allowance across all deferred matches. Keep ordinary
    // projection and the remaining natural deduction alternatives viable.
    let cap = (budget.remaining_work() / 2).min(192);
    let mut slice = budget.with_work_cap(cap);
    let mut result = None;
    for (i, t) in deferred {
        if slice.remaining_work() == 0 {
            break;
        }
        let mark = rec.checkpoint();
        result = nested::derive(&mut local, i, t, goal, &mut slice, rec);
        if result.is_some() {
            break;
        }
        local.discard_cache();
        rec.rollback(mark);
        if rec.rejection().is_some() {
            break;
        }
    }
    budget.settle(cap, &slice);
    result
}

/// Specialize a tuple of equations by matching one component. Arguments
/// exposed in equality guards are resolved before the remaining domain.
pub(super) fn from_equation<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let rule = p.fact.term();
        if !relevant(rule) {
            continue;
        }
        let (n, steps, body) = conclusion(rule);
        let Some(outputs) = backchain::quantified::conjuncts(body) else {
            continue;
        };
        for part in outputs {
            if !matches!(part, Term::Eq(CoreType::Set, ..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(part, goal, n, 0, &mut slots) {
                continue;
            }
            local.bind_from_equalities(rule, &mut slots, budget)?;
            if slots.iter().any(Option::is_none)
                && local.bind_from_atoms(rule, &mut slots, budget).is_none()
            {
                continue;
            }
            let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
            let mut trial = rec.clone();
            let src = trial.use_premise_in(ctx, i).ok()?;
            if let Some(pf) =
                backchain::apply_with(ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                    local.guard(g, budget, r, 4)
                })
            {
                if let Some(pf) = backchain::project(ctx, pf, goal, &mut trial) {
                    *rec = trial;
                    return Some(pf);
                }
            }
            local.discard_cache();
        }
    }
    None
}
