//! Additional properties of an opened witness can follow from an
//! equivalence, or from an equation for a named operation. Every candidate
//! is applied to the exact fact that supplied its missing arguments.
use super::*;

pub(super) fn classify<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    let facts = backchain::quantified::conjuncts(ctx.hypotheses().first()?.term())?;
    for (i, law) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let (n, steps, tail) = conclusion(law.fact.term());
        let Eq(Prop, input, outputs) = tail else {
            continue;
        };
        if steps != n || n > MAX_DEPTH || !matches!(outputs.as_ref(), And(..)) {
            continue;
        }
        for part in backchain::quantified::conjuncts(outputs)? {
            if !matches!(part, App(..)) || part.application_spine().0 != goal.application_spine().0
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(part, goal, n, 0, &mut slots) {
                continue;
            }
            for &fact in &facts {
                if !matches!(fact, App(..))
                    || input.application_spine().0 != fact.application_spine().0
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut row = slots.clone();
                if !match_pattern(input, fact, n, 0, &mut row) {
                    continue;
                }
                let Some(args) = row.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let source = local.known(fact, rec)?;
                let theorem = rec.use_premise_in(ctx, i).ok()?;
                let equiv =
                    backchain::apply_with(ctx, theorem, n, args.into_iter(), rec, |_, _| None)?;
                let result = rec.prove_eq_mp(equiv, source).ok()?;
                return backchain::project(ctx, result, goal, rec);
            }
        }
    }
    None
}

pub(super) fn equation<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    let Eq(Set, left, right) = goal else {
        return None;
    };
    for fact in backchain::quantified::conjuncts(ctx.hypotheses().first()?.term())? {
        let Eq(Set, x, y) = fact else {
            continue;
        };
        if !local.compatible(left, x, MAX_DEPTH) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut trial = rec.clone();
        let Some(bridge) = compare(local, right, y, budget, &mut trial, MAX_DEPTH) else {
            local.discard_cache();
            continue;
        };
        let before = local.congruence(left, x, &mut trial)?;
        let given = local.known(fact, &mut trial)?;
        let first = trial.prove_trans_in(ctx, before, given).ok()?;
        let after = trial.prove_symm_in(ctx, bridge).ok()?;
        let result = trial.prove_trans_in(ctx, first, after).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}

fn compare<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    from: &Term<G>,
    to: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if local.compatible(from, to, depth) {
        return local.congruence(from, to, rec);
    }
    if let (App(f, x), App(g, y)) = (from, to) {
        let head = compare(local, f, g, budget, rec, depth - 1)?;
        let arg = compare(local, x, y, budget, rec, depth - 1)?;
        return rec.prove_cong_app(head, arg).ok();
    }
    let alias = local.direct(from, rec)?;
    let Eq(Set, _, raw) = alias.statement().term() else {
        return None;
    };
    let step = component(local, raw, to, budget, rec)?;
    rec.prove_trans_in(local.ctx, alias, step).ok()
}

/// The right side of a projected equation can use intermediate definitions.
/// Instantiate earlier parameters before constructing those abbreviations.
fn component<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    from: &Term<G>,
    to: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (index, law) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let (types, mut out) = strip_foralls(law.fact.term());
        let n = types.len();
        if n > MAX_DEPTH || types.iter().any(|ty| *ty != Set) {
            continue;
        }
        let mut guards = Vec::new();
        while let Imp(a, b) = out {
            if guards.len() >= MAX_DEPTH {
                return None;
            }
            guards.push(a.as_ref());
            out = b;
        }
        if !matches!(out, And(..)) {
            continue;
        }
        for part in backchain::quantified::conjuncts(out)? {
            let Eq(Set, x, y) = part else {
                continue;
            };
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(x, from, n, 0, &mut slots) || !match_pattern(y, to, n, 0, &mut slots)
            {
                continue;
            }
            for &guard in &guards {
                if let Some(next) = witness::defined(guard, &slots) {
                    slots = next;
                }
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if !budget.consume_work(n + guards.len()) {
                return None;
            }
            let mut trial = rec.clone();
            let theorem = trial.use_premise_in(ctx, index).ok()?;
            let Some(outputs) = backchain::apply_with(
                ctx,
                theorem,
                n + guards.len(),
                args.into_iter(),
                &mut trial,
                |g, r| local.guard(g, budget, r, MAX_DEPTH),
            ) else {
                local.discard_cache();
                continue;
            };
            let need = Eq(Set, from.clone().into(), to.clone().into());
            let result = backchain::project(ctx, outputs, &need, &mut trial)?;
            *rec = trial;
            return Some(result);
        }
    }
    None
}
