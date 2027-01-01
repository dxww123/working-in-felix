//! Connect a theorem to a quantified premise of another theorem when
//! corresponding conjunctions are grouped or ordered differently. Matching
//! never moves an operand across a binder or across an implication.
use super::*;
use backchain::conjuncts;
use Term::{And, Bound, Exists, Forall, Imp};

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !matches!(p.goal.term(), Exists(..)) || p.premises.len() > MAX_RULES {
        return false;
    }
    p.premises.iter().any(|premise| {
        let mut t = premise.fact.term();
        let mut quantified = false;
        for _ in 0..MAX_DEPTH * 2 {
            match t {
                Forall(_, b) => t = b,
                Imp(g, b) => {
                    quantified |= matches!(g.as_ref(), Forall(..));
                    t = b;
                }
                Exists(..) => return quantified,
                _ => return false,
            }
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
    for (i, rule) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(rule.fact.term());
        if !matches!(out, Exists(..)) || n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        if !budget.consume_work(steps) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, p.goal.term(), n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let main = trial.use_premise_in(p.ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(p.ctx, main, steps, args.into_iter(), &mut trial, |g, r| {
                local
                    .known(g, r)
                    .or_else(|| from_rule(&mut local, g, budget, r))
            })
        {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    None
}

fn from_rule<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !matches!(goal, Forall(..)) {
        return None;
    }
    for (i, premise) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let mut t = premise.fact.term();
        let mut n = 0;
        let mut guarded = false;
        for steps in 0..MAX_DEPTH * 2 {
            if !budget.consume_work(1) {
                return None;
            }
            match t {
                Forall(_, body) => {
                    if guarded {
                        let mut slots = vec![None; n];
                        if corresponds(t, goal, &mut slots, 0, budget, MAX_DEPTH * 2) {
                            if let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() {
                                let mut trial = rec.clone();
                                let rule = trial.use_premise_in(local.ctx, i).ok()?;
                                if let Some(source) = backchain::apply_with(
                                    local.ctx,
                                    rule,
                                    steps,
                                    args.into_iter(),
                                    &mut trial,
                                    |g, r| local.known(g, r),
                                ) {
                                    if let Some(pf) = align(
                                        local.ctx,
                                        source,
                                        goal,
                                        budget,
                                        &mut trial,
                                        MAX_DEPTH * 2,
                                    ) {
                                        *rec = trial;
                                        return Some(pf);
                                    }
                                }
                                local.discard_cache();
                            }
                        }
                    }
                    n += 1;
                    t = body;
                }
                Imp(_, body) => {
                    guarded = true;
                    t = body;
                }
                _ => break,
            }
        }
    }
    None
}

fn corresponds<G: Clone + Ord>(
    a: &Term<G>,
    b: &Term<G>,
    slots: &mut [Option<Term<G>>],
    bound: usize,
    budget: &mut BudgetTracker,
    depth: usize,
) -> bool {
    if depth == 0 || !budget.consume_work(1) {
        return false;
    }
    match (a, b) {
        (Forall(x, p), Forall(y, q)) | (Exists(x, p), Exists(y, q)) => {
            x == y && corresponds(p, q, slots, bound + 1, budget, depth - 1)
        }
        (Imp(p, q), Imp(x, y)) => {
            corresponds(p, x, slots, bound, budget, depth - 1)
                && corresponds(q, y, slots, bound, budget, depth - 1)
        }
        (And(..), And(..)) => {
            let (Some(inputs), Some(mut outputs)) = (conjuncts(a), conjuncts(b)) else {
                return false;
            };
            if inputs.len() != outputs.len() {
                return false;
            }
            for p in inputs {
                let Some(index) = outputs.iter().position(|q| {
                    let mut next = slots.to_vec();
                    if !corresponds(p, q, &mut next, bound, budget, depth - 1) {
                        return false;
                    }
                    slots.clone_from_slice(&next);
                    true
                }) else {
                    return false;
                };
                outputs.remove(index);
            }
            true
        }
        _ => match_pattern(a, b, slots.len(), bound, slots),
    }
}

fn align<G: Clone + Ord>(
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
    let current = source.statement().clone();
    if current.term() == goal {
        return Some(source);
    }
    match (current.term(), goal) {
        (And(..), And(x, y)) => {
            let l = align(ctx, source.clone(), x, budget, rec, depth - 1)?;
            let r = align(ctx, source, y, budget, rec, depth - 1)?;
            rec.prove_and_intro(l, r).ok()
        }
        (And(..), _) => {
            let parts = conjuncts(current.term())?;
            let part = parts.into_iter().find(|part| {
                *part == goal || corresponds(part, goal, &mut [], 0, budget, depth - 1)
            })?;
            let pf = backchain::project(ctx, source, part, rec)?;
            align(ctx, pf, goal, budget, rec, depth - 1)
        }
        (Forall(ty, _), Forall(t, body)) if ty == t => {
            let with = ctx.extend_hypothesis(current.clone());
            let child = with.extend_binder(ty.clone());
            let fact = rec.use_hypothesis_in(&child, 0).ok()?;
            let at = rec
                .prove_forall_elim(fact, child.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let inner = align(&child, at, body, budget, rec, depth - 1)?;
            let all = rec.prove_forall_intro_in(&with, ty.clone(), inner).ok()?;
            let use_it = rec.prove_imp_intro(current, all).ok()?;
            rec.prove_imp_elim(use_it, source).ok()
        }
        (Imp(pre, _), Imp(input, result)) => {
            let hyp = ctx.scoped_term(input).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let fact = rec.use_hypothesis_in(&child, 0).ok()?;
            let g = align(&child, fact, pre, budget, rec, depth - 1)?;
            let out = rec.prove_imp_elim(source.weaken_hypotheses(1), g).ok()?;
            let pf = align(&child, out, result, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, pf).ok()
        }
        (Exists(ty, original), Exists(t, body)) if ty == t => {
            let scope = ctx.extend_binder(ty.clone());
            let witness = scope.scoped_term(original).ok()?;
            let child = scope.extend_hypothesis(witness.clone());
            let fact = rec.use_hypothesis_in(&child, 0).ok()?;
            let inner = align(&child, fact, body, budget, rec, depth - 1)?;
            let term = child.scoped_term(&Bound(0)).ok()?;
            let target = child
                .extend_binder(t.clone())
                .scoped_term(&felix_core::shift_canonical(1, 1, body))
                .ok()?;
            let have = rec
                .prove_exists_intro_in(&child, term, target, inner)
                .ok()?;
            let arrow = rec.prove_imp_intro(witness, have).ok()?;
            rec.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, arrow)
                .ok()
        }
        _ => None,
    }
}
