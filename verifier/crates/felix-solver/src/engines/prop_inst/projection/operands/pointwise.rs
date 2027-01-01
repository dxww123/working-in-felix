//! Reuse a quantified contract when the only differences in its outputs
//! are justified by conditional, pointwise equations. A variable introduced
//! by a contract may occur in the equation. Open the binders before using
//! such a rule and retain the original witness under existential binders.
use super::*;
mod guards;

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if guards::nested(p.goal.term())
        && p.premises
            .iter()
            .take(MAX_RULES)
            .any(|premise| guards::nested(conclusion(premise.fact.term()).2))
    {
        return true;
    }
    p.premises.iter().take(MAX_RULES).any(|premise| {
        let (n, steps, tail) = conclusion(premise.fact.term());
        n > 0 && steps > n && matches!(tail, Term::Exists(..))
    }) && p.ctx.hypotheses().iter().any(|h| {
        let (n, steps, tail) = conclusion(h.term());
        n > 0 && steps > n && matches!(tail, Term::Eq(CoreType::Set, ..))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, premise) in problem.premises.iter().enumerate().take(MAX_RULES) {
        let (n, steps, tail) = conclusion(premise.fact.term());
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || !matches!(tail, Term::Exists(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(tail, problem.goal.term(), n, 0, &mut slots) {
            if !guards::nested(tail) || !guards::nested(problem.goal.term()) {
                continue;
            }
            slots.fill(None);
            if guards::bind(ctx, premise.fact.term(), &mut slots, budget).is_none() {
                continue;
            }
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let theorem = trial.use_premise_in(ctx, i).ok()?;
        let result =
            backchain::apply_with(ctx, theorem, steps, args.into_iter(), &mut trial, |g, r| {
                local
                    .known(g, r)
                    .or_else(|| from_contract(ctx, g, budget, r))
            });
        let result = result.and_then(|out| {
            adapt(
                ctx,
                out,
                problem.goal.term(),
                budget,
                &mut trial,
                MAX_DEPTH * 2,
            )
        });
        if result.is_some() {
            *rec = trial;
            return result;
        }
        local.discard_cache();
    }
    None
}

fn from_contract<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !matches!(goal, Term::Forall(..)) {
        return None;
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !matches!(h.term(), Term::Forall(..)) {
            continue;
        }
        let mut trial = rec.clone();
        let source = trial.use_hypothesis_in(ctx, i).ok()?;
        if let Some(pf) = adapt(ctx, source, goal, budget, &mut trial, MAX_DEPTH * 2) {
            *rec = trial;
            return Some(pf);
        }
    }
    None
}

pub(super) fn adapt<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let from = source.statement().term();
    if from == goal {
        return Some(source);
    }
    if matches!(from, Term::And(..)) {
        if backchain::contains_conjunct(from, goal, MAX_DEPTH) {
            return backchain::project(ctx, source, goal, rec);
        }
        if let Term::And(a, b) = goal {
            if backchain::contains_conjunct(from, a, MAX_DEPTH)
                && backchain::contains_conjunct(from, b, MAX_DEPTH)
            {
                let l = backchain::project(ctx, source.clone(), a, rec)?;
                let r = backchain::project(ctx, source, b, rec)?;
                return rec.prove_and_intro(l, r).ok();
            }
        }
    }
    match (from, goal) {
        (Term::Forall(a, _), Term::Forall(b, body)) if a == b => {
            // Reintroduce the source as a temporary assumption so that
            // extending the type context shifts all its free names.
            let statement = source.statement().clone();
            let base = ctx.extend_hypothesis(statement.clone());
            let child = base.extend_binder(b.clone());
            let theorem = rec.use_hypothesis_in(&child, 0).ok()?;
            let arg = child.scoped_term(&Term::Bound(0)).ok()?;
            let fact = rec.prove_forall_elim(theorem, arg).ok()?;
            let proof = adapt(&child, fact, body, budget, rec, depth - 1)?;
            let generalized = rec.prove_forall_intro_in(&base, b.clone(), proof).ok()?;
            let conversion = rec.prove_imp_intro(statement, generalized).ok()?;
            rec.prove_imp_elim(conversion, source).ok()
        }
        (Term::Imp(a, _), Term::Imp(b, body)) => {
            let hyp = ctx.scoped_term(b).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let input = rec.use_hypothesis_in(&child, 0).ok()?;
            let input = if a == b {
                input
            } else {
                let mut local = Local::projected(&child, budget)?;
                let transport = local.congruence(b, a, rec)?;
                rec.prove_eq_mp(transport, input).ok()?
            };
            let fact = rec
                .prove_imp_elim(source.weaken_hypotheses(1), input)
                .ok()?;
            let proof = adapt(&child, fact, body, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, proof).ok()
        }
        (Term::And(..), Term::And(a, b)) => {
            let l = rec.prove_and_left(source.clone()).ok()?;
            let r = rec.prove_and_right(source).ok()?;
            let left = adapt(ctx, l, a, budget, rec, depth - 1)?;
            let right = adapt(ctx, r, b, budget, rec, depth - 1)?;
            rec.prove_and_intro(left, right).ok()
        }
        (Term::Exists(a, old), Term::Exists(b, new)) if a == b => {
            let scope = ctx.extend_binder(a.clone());
            let hyp = scope.scoped_term(old).ok()?;
            let child = scope.extend_hypothesis(hyp.clone());
            let fact = rec.use_hypothesis_in(&child, 0).ok()?;
            let proof = adapt(&child, fact, new, budget, rec, depth - 1)?;
            let arg = child.scoped_term(&Term::Bound(0)).ok()?;
            let body = child
                .extend_binder(b.clone())
                .scoped_term(&felix_core::shift_canonical(1, 1, new))
                .ok()?;
            let intro = rec.prove_exists_intro_in(&child, arg, body, proof).ok()?;
            let implication = rec.prove_imp_intro(hyp, intro).ok()?;
            rec.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, implication)
                .ok()
        }
        (Term::Exists(a, old), _) => {
            // A stronger source may supply another witness. Eliminate it
            // locally, shifting the target so it cannot depend on the name.
            let scope = ctx.extend_binder(a.clone());
            let hyp = scope.scoped_term(old).ok()?;
            let child = scope.extend_hypothesis(hyp.clone());
            let fact = rec.use_hypothesis_in(&child, 0).ok()?;
            let target = felix_core::shift_canonical(1, 0, goal);
            let pf = adapt(&child, fact, &target, budget, rec, depth - 1)?;
            let branch = rec.prove_imp_intro(hyp, pf).ok()?;
            rec.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, branch)
                .ok()
        }
        (Term::App(..), Term::App(..)) => {
            let eq = congruent(ctx, from, goal, budget, rec, MAX_DEPTH)?;
            rec.prove_eq_mp(eq, source).ok()
        }
        _ => None,
    }
}

fn congruent<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    from: &Term<G>,
    to: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if from == to {
        return rec.prove_refl(&ctx.scoped_term(from).ok()?).ok();
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let (n, steps, t) = conclusion(h.term());
        let Term::Eq(CoreType::Set, l, r) = t else {
            continue;
        };
        if n == 0 || n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        for (a, b, flip) in [(l, r, false), (r, l, true)] {
            let mut slots = vec![None; n];
            if !match_pattern(a, from, n, 0, &mut slots) || !match_pattern(b, to, n, 0, &mut slots)
            {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                fill(ctx, h.term(), &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let theorem = trial.use_hypothesis_in(ctx, i).ok()?;
            let Some(mut pf) = backchain::apply(
                ctx,
                theorem,
                steps,
                args.into_iter(),
                budget,
                &mut trial,
                MAX_DEPTH,
            ) else {
                continue;
            };
            if flip {
                pf = trial.prove_symm_in(ctx, pf).ok()?;
            }
            *rec = trial;
            return Some(pf);
        }
    }
    let (Term::App(f, x), Term::App(g, y)) = (from, to) else {
        return None;
    };
    let fp = congruent(ctx, f, g, budget, rec, depth - 1)?;
    let xp = congruent(ctx, x, y, budget, rec, depth - 1)?;
    rec.prove_cong_app(fp, xp).ok()
}

/// Complete arguments absent from the two sides of the equation by
/// matching input conjuncts. Every selected input is then proved again.
fn fill<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut rule: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    while let Term::Forall(_, b) = rule {
        rule = b;
    }
    while let Term::Imp(guard, b) = rule {
        rule = b;
        let mut parts = vec![guard.as_ref()];
        while let Some(part) = parts.pop() {
            if let Some((_, l, r)) = extract_conj(part) {
                parts.extend([l, r]);
                continue;
            }
            for h in ctx.hypotheses() {
                let mut candidates = vec![h.term()];
                while let Some(t) = candidates.pop() {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    if let Some((_, l, r)) = extract_conj(t) {
                        candidates.extend([l, r]);
                        continue;
                    }
                    let mut temp = slots.to_vec();
                    if match_pattern(part, t, slots.len(), 0, &mut temp) {
                        slots.clone_from_slice(&temp);
                        if slots.iter().all(Option::is_some) {
                            return Some(());
                        }
                    }
                }
            }
        }
    }
    Some(())
}
