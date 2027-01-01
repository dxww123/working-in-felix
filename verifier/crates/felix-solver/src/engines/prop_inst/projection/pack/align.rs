//! Align two different orders of conjunction and existential introduction.
//! Eliminate all available witnesses first, then introduce them, in order,
//! where the requested formula needs them.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
use felix_core::{instantiate_canonical, shift_canonical};
mod prefix;

pub(super) fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    source: BuiltProof<G>,
    opened: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if opened >= MAX_DEPTH || !budget.consume_work(1) {
        return None;
    }
    let Exists(Set, body) = source.statement().term() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let witness = scope.scoped_term(body).ok()?;
    let child = scope.extend_hypothesis(witness.clone());
    let target = shift_canonical(1, 0, goal);
    let out = if let Some(next) = backchain::quantified::conjuncts(body)
        .unwrap_or_default()
        .into_iter()
        .find(|t| matches!(t, Exists(Set, ..)))
    {
        let mut pf = rec.use_hypothesis_in(&child, 0).ok()?;
        if next != body.as_ref() {
            pf = backchain::project(&child, pf, next, rec)?;
        }
        open(&child, &target, pf, opened + 1, budget, rec)?
    } else {
        prove(&child, &target, opened + 1, budget, rec)?
    };
    let implication = rec.prove_imp_intro(witness, out).ok()?;
    rec.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, implication)
        .ok()
}

pub(super) fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    opened: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    folded(ctx, goal, budget, rec, |target, budget, rec| {
        let mut local = Local::new(ctx, budget)?;
        build(&mut local, target, opened, budget, rec, 2 * MAX_DEPTH)
    })
}

pub(super) fn folded<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'a, G>,
    prove: impl FnOnce(
        &Term<G>,
        &mut BudgetTracker,
        &mut ProofReconstructor<'a, G>,
    ) -> Option<BuiltProof<G>>,
) -> Option<BuiltProof<G>> {
    if prop_term_size_bounded(goal, 2048) > 2048 {
        return None;
    }
    let mut folded = goal.clone();
    let mut steps = Vec::new();
    for _ in 0..MAX_DEPTH {
        let mut changed = false;
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let Eq(Set, l, r) = h.term() else {
                continue;
            };
            let (name, value, flip) = match (l.as_ref(), r.as_ref()) {
                (Bound(_), App(..)) => (l, r, false),
                (App(..), Bound(_)) => (r, l, true),
                _ => continue,
            };
            if !budget.consume_work(1) {
                return None;
            }
            let (next, found) = replace_subterm(&folded, value, name, 0);
            if !found {
                continue;
            }
            let predicate = build_leibniz_pred(&folded, value)?;
            let mut eq = rec.use_hypothesis_in(ctx, i).ok()?;
            if flip {
                eq = rec.prove_symm_in(ctx, eq).ok()?;
            }
            steps.push((eq, predicate, folded));
            folded = next;
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let mut proof = prove(&folded, budget, rec)?;
    for (eq, predicate, original) in steps.into_iter().rev() {
        proof = rec
            .prove_subst_eq_in(ctx, proof, eq, &predicate, &original)
            .ok()?;
    }
    Some(proof)
}

fn build<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    opened: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let ctx = local.ctx;
    if let And(a, b) = goal {
        let left = build(local, a, opened, budget, rec, depth - 1)?;
        let right = build(local, b, opened, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if let Exists(Set, body) = goal {
        // Try order-preserving projections, allowing the theorem to
        // provide intermediate witnesses that are absent from the goal.
        // Do not expose proof slots from an unsuccessful selection.
        // A projection needs distinct slots. Extra leading witnesses
        // must instead be justified by their own local conditions.
        let mut needed = 0;
        let mut rest = body.as_ref();
        while let Exists(Set, child) = rest {
            needed += 1;
            if needed >= opened {
                return prefix::supply(local, body, opened, budget, rec, depth - 1);
            }
            rest = child;
        }
        let hint = projection_hint(ctx, rest, needed, opened, budget);
        let others = (needed..opened).rev().filter(|i| Some(*i) != hint);
        for index in hint.into_iter().chain(others) {
            if !budget.consume_work(1) {
                return None;
            }
            let argument = Bound(index);
            let target = instantiate_canonical(&argument, body);
            let mut trial = rec.clone();
            let inner = if index == 0 && matches!(target, App(..)) {
                local
                    .known(&target, &mut trial)
                    .or_else(|| named(ctx, &target, budget, &mut trial, false))
            } else {
                build(local, &target, index, budget, &mut trial, depth - 1)
            };
            let Some(inner) = inner else {
                local.discard_cache();
                continue;
            };
            let body = ctx.extend_binder(Set).scoped_term(body).ok()?;
            let result = trial
                .prove_exists_intro_in(ctx, ctx.scoped_term(&argument).ok()?, body, inner)
                .ok()?;
            *rec = trial;
            return Some(result);
        }
        return None;
    }
    if let Some(pf) = local.known(goal, rec) {
        return Some(pf);
    }
    if matches!(goal, Eq(Set, ..)) {
        return consequences::equation(local, goal, budget, rec);
    }
    if let Forall(Set, b) = goal {
        if let Imp(guard, result) = b.as_ref() {
            if matches!(result.as_ref(), Exists(Set, ..)) {
                return pointwise(ctx, guard, result, budget, rec);
            }
        }
        return conditional::adapt(ctx, goal, budget, rec)
            .or_else(|| use_universal(ctx, goal, budget, rec));
    }
    if let App(..) = goal {
        if let Some(proof) = consequences::classify(local, goal, budget, rec) {
            return Some(proof);
        }
        let (head, args) = goal.application_spine();
        for h in ctx.hypotheses() {
            let Some(parts) = backchain::quantified::conjuncts(h.term()) else {
                continue;
            };
            for part in parts {
                let (other, inputs) = part.application_spine();
                if head != other || args.first() != inputs.first() {
                    continue;
                }
                let Some(eq) = guarded::transport(local, goal, part, rec, budget, MAX_DEPTH) else {
                    continue;
                };
                let inverse = rec.prove_symm_in(ctx, eq).ok()?;
                let fact = local.known(part, rec)?;
                return rec.prove_eq_mp(inverse, fact).ok();
            }
        }
    }
    monotonicity::derive(local, goal, budget, rec)
        .or_else(|| operands::relation(local, goal, budget, rec))
}

/// A conjunct can identify a witness before we try the combinations of
/// discarded witnesses. Only use a unique match as an ordering hint. The
/// ordinary introduction path still proves every conjunct and can try
/// every other order-preserving choice if this one fails.
fn projection_hint<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &Term<G>,
    needed: usize,
    opened: usize,
    budget: &mut BudgetTracker,
) -> Option<usize> {
    let count = needed + 1;
    if count >= opened || !matches!(target, And(..)) {
        return None;
    }
    let facts = backchain::quantified::conjuncts(ctx.hypotheses().first()?.term())?;
    // Reserve work for the remaining binders and for reconstruction.
    let mut fuel = budget.remaining_work() / opened;
    'parts: for pattern in backchain::quantified::conjuncts(target)? {
        let mut unique = None;
        for &fact in &facts {
            fuel = fuel.checked_sub(1)?;
            if !budget.consume_work(1) {
                return None;
            }
            if std::mem::discriminant(pattern) != std::mem::discriminant(fact) {
                continue;
            }
            let mut slots = vec![None; count];
            if !match_pattern(pattern, fact, count, 0, &mut slots) {
                continue;
            }
            let Some(Bound(i)) = slots[0] else {
                continue;
            };
            if !(needed..opened).contains(&i) {
                continue;
            }
            if unique.is_some_and(|old| old != i) {
                continue 'parts;
            }
            unique = Some(i);
        }
        if unique.is_some() {
            return unique;
        }
    }
    None
}

pub(super) fn use_universal<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    // A witness can provide a universally quantified elimination law as
    // one of several conjuncts. Make it available to ordinary backchaining.
    for (i, h) in ctx.hypotheses().iter().take(MAX_DEPTH).enumerate() {
        if !matches!(h.term(), And(..)) {
            continue;
        }
        let Some(parts) = backchain::quantified::conjuncts(h.term()) else {
            continue;
        };
        for part in parts {
            if !matches!(part, Forall(..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut trial = rec.clone();
            let Some(proof) = adapt_input(ctx, i, part, goal, budget, &mut trial)
                .or_else(|| pointwise_eq::align(ctx, i, part, goal, budget, &mut trial))
            else {
                continue;
            };
            *rec = trial;
            return Some(proof);
        }
    }
    backchain::prove(ctx, goal, budget, rec, MAX_DEPTH)
}

fn adapt_input<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    i: usize,
    part: &Term<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (Forall(Set, from), Forall(Set, to)) = (part, goal) else {
        return None;
    };
    let (Imp(a, p), Imp(b, q)) = (from.as_ref(), to.as_ref()) else {
        return None;
    };
    if p != q {
        return None;
    }
    let scope = ctx.extend_binder(Set);
    let input = scope.scoped_term(b).ok()?;
    let child = scope.extend_hypothesis(input.clone());
    let root = rec.use_hypothesis_in(&child, i + 1).ok()?;
    let projected = backchain::project(&child, root, &shift_canonical(1, 0, part), rec)?;
    let rule = rec
        .prove_forall_elim(projected, child.scoped_term(&Bound(0)).ok()?)
        .ok()?;
    let premise = rec.use_hypothesis_in(&child, 0).ok()?;
    let adapted = adapt(&child, premise, a, budget, rec, MAX_DEPTH)?;
    let result = rec.prove_imp_elim(rule, adapted).ok()?;
    let arrow = rec.prove_imp_intro(input, result).ok()?;
    rec.prove_forall_intro_in(ctx, Set, arrow).ok()
}

fn adapt<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    input: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if input.statement().term() == goal {
        return Some(input);
    }
    if let (And(..), And(x, y)) = (input.statement().term(), goal) {
        let left = rec.prove_and_left(input.clone()).ok()?;
        let right = rec.prove_and_right(input).ok()?;
        let a = adapt(ctx, left, x, budget, rec, depth - 1)?;
        let b = adapt(ctx, right, y, budget, rec, depth - 1)?;
        return rec.prove_and_intro(a, b).ok();
    }
    let statement = input.statement().clone();
    let child = ctx.extend_hypothesis(statement.clone());
    let pf = backchain::prove(&child, goal, budget, rec, MAX_DEPTH)?;
    let intro = rec.prove_imp_intro(statement, pf).ok()?;
    rec.prove_imp_elim(intro, input).ok()
}

fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guard: &Term<G>,
    result: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let scope = ctx.extend_binder(Set);
    let condition = scope.scoped_term(guard).ok()?;
    let child = scope.extend_hypothesis(condition.clone());
    let mut local = Local::new(&child, budget)?;
    for h in child
        .hypotheses()
        .iter()
        .flat_map(|h| backchain::quantified::conjuncts(h.term()).unwrap_or_default())
    {
        let Forall(Set, b) = h else {
            continue;
        };
        let Imp(_, target) = b.as_ref() else {
            continue;
        };
        if !matches!(target.as_ref(), Exists(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut trial = rec.clone();
        let rule = local.known(h, &mut trial)?;
        let at = trial
            .prove_forall_elim(rule, child.scoped_term(&Bound(0)).ok()?)
            .ok()?;
        let Imp(pre, _) = at.statement().term() else {
            continue;
        };
        let Some(input) = local.known(pre, &mut trial) else {
            continue;
        };
        let fact = trial.prove_imp_elim(at, input).ok()?;
        let Some(pf) = open(&child, result, fact, 0, budget, &mut trial) else {
            local.discard_cache();
            continue;
        };
        let intro = trial.prove_imp_intro(condition, pf).ok()?;
        let proof = trial.prove_forall_intro_in(ctx, Set, intro).ok()?;
        *rec = trial;
        return Some(proof);
    }
    None
}
