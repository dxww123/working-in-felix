//! Validate the candidate substitution and reconstruct the requested
//! projections with explicit instances and application congruences.
use super::*;

pub(super) fn guard<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    g: &Term<G>,
    facts: &[&Term<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    if !budget.consume_work(1) {
        return None;
    }
    if let Some(p) = local.known(g, rec) {
        return Some(p);
    }
    match g {
        Term::Forall(..) => {
            let (m, _, _) = conclusion(g);
            for &fact in facts {
                if !matches!(fact, Term::Forall(..)) || conclusion(fact).0 != m {
                    continue;
                }
                let mut trial = rec.clone();
                let source = local.known(fact, &mut trial)?;
                if let Some(pf) =
                    pointwise::adapt(ctx, source, g, budget, &mut trial, 2 * MAX_DEPTH)
                {
                    *rec = trial;
                    return Some(pf);
                }
                local.discard_cache();
            }
            build(ctx, g, budget, rec, MAX_DEPTH)
        }
        Term::Eq(CoreType::Set, a, b) => {
            if local.compatible(a, b, MAX_DEPTH) {
                return local.congruence(a, b, rec);
            }
            if let Some(step) = local.direct(a, rec) {
                let Term::Eq(_, _, v) = step.statement().term() else {
                    return None;
                };
                let rest = convert(local, v, b, budget, rec, MAX_DEPTH)
                    .or_else(|| local.by_components(v, b, budget, rec, MAX_DEPTH))
                    .or_else(|| local.equal(v, b, budget, rec, MAX_DEPTH))?;
                return rec.prove_trans_in(ctx, step, rest).ok();
            }
            local.equal(a, b, budget, rec, MAX_DEPTH)
        }
        _ => local
            .guard(g, budget, rec, 4)
            .or_else(|| backchain::prove(ctx, g, budget, rec, MAX_DEPTH)),
    }
}

pub(super) fn project<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    source: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Term::And(a, b) = goal {
        let l = project(local, source.clone(), a, budget, rec, depth - 1)?;
        let r = project(local, source, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(l, r).ok();
    }
    let ctx = local.ctx;
    for t in conjuncts(source.statement().term())?.into_iter().rev() {
        let (n, steps, tail) = conclusion(t);
        if n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
            continue;
        }
        let Some(slots) = bind_output(local, tail, goal, &[], n, budget) else {
            continue;
        };
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let sub = if source.statement().term() == t {
            source.clone()
        } else {
            backchain::project(ctx, source.clone(), t, rec)?
        };
        let proof = backchain::apply_with(ctx, sub, steps, args.into_iter(), rec, |g, r| {
            local.guard(g, budget, r, 4)
        })?;
        if proof.statement().term() == goal {
            return Some(proof);
        }
        if matches!(goal, Term::Eq(CoreType::Prop, ..) | Term::Exists(..)) {
            let intro = proof.statement().clone();
            let child = ctx.extend_hypothesis(intro.clone());
            let projected = Local::new(&child, budget)?.quantified(goal, rec)?;
            let implication = rec.prove_imp_intro(intro, projected).ok()?;
            return rec.prove_imp_elim(implication, proof).ok();
        }
        if let (Term::Eq(CoreType::Set, a, b), Term::Eq(CoreType::Set, x, y)) =
            (proof.statement().term(), goal)
        {
            let first = convert(local, x, a, budget, rec, MAX_DEPTH)?;
            let last = convert(local, b, y, budget, rec, MAX_DEPTH)?;
            let first = rec.prove_trans_in(ctx, first, proof).ok()?;
            return rec.prove_trans_in(ctx, first, last).ok();
        }
        let actual = proof.statement().term();
        let step = if local.compatible(actual, goal, MAX_DEPTH) {
            local.congruence(actual, goal, rec)?
        } else {
            let inverse = local.by_components(goal, actual, budget, rec, MAX_DEPTH)?;
            rec.prove_symm_in(ctx, inverse).ok()?
        };
        return rec.prove_eq_mp(step, proof).ok();
    }
    None
}

fn convert<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    x: &Term<G>,
    y: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if local.compatible(x, y, MAX_DEPTH) {
        return local.congruence(x, y, rec);
    }
    for (i, h) in local.ctx.hypotheses().iter().enumerate() {
        let (n, steps, t) = conclusion(h.term());
        let Term::Eq(CoreType::Set, l, r) = t else {
            continue;
        };
        if n == 0 || n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(l, x, n, 0, &mut slots) || !match_pattern(r, y, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = trial.use_hypothesis_in(local.ctx, i).ok()?;
        if let Some(pf) = backchain::apply_with(
            local.ctx,
            rule,
            steps,
            args.into_iter(),
            &mut trial,
            |g, r| local.input(g, budget, r, 3),
        ) {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    let (Term::App(f, a), Term::App(g, b)) = (x, y) else {
        return None;
    };
    let fun = convert(local, f, g, budget, rec, depth - 1)?;
    let arg = convert(local, a, b, budget, rec, depth - 1)?;
    rec.prove_cong_app(fun, arg).ok()
}
