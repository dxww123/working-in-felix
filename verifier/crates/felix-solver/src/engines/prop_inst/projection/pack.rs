//! Pack pointwise witnesses into predicates and nested conjunctions. Every
//! definition and guard is applied explicitly. Local names may abbreviate
//! expressions under binders, through capture-avoiding Leibniz substitution.
use super::*;
use CoreType::{Prop, Set};
use Term::*;
mod align;
pub(super) mod bidirectional;
mod characterize;
mod conditional;
mod consequences;
pub(super) mod inputs;
mod monotonicity;
pub(super) mod pointwise_eq;
pub(super) mod resolve;

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    if problem.premises.len() > MAX_RULES || problem.ctx.hypotheses().len() > 96 {
        return false;
    }
    match problem.goal.term(){
        App(..)=>problem.premises.iter().any(|p|{
            let (_,_,t)=conclusion(p.fact.term());
            matches!(t,Eq(Prop,l,r) if l.application_spine().0==problem.goal.term().application_spine().0 && matches!(r.as_ref(),And(..)) && contains_bundle(r))
        }),
        Exists(Set,_)=>problem.premises.iter().any(|p|contains_bundle(conclusion(p.fact.term()).2)),
        _=>false
    }
}
fn contains_bundle<G>(t: &Term<G>) -> bool {
    let mut pending = vec![t];
    // Count conjunction nodes separately from the depth of a proof.
    // Even a shallow conjunction can contain many independent leaves.
    for _ in 0..MAX_DEPTH * MAX_DEPTH {
        let Some(p) = pending.pop() else {
            break;
        };
        match p {
            And(a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            Forall(_, b) | Imp(_, b) => pending.push(b),
            Exists(..) => return true,
            _ => {}
        }
    }
    // A truncated scan cannot establish absence of nested witnesses.
    // In particular, named(false) must never re-enter pointwise packing.
    !pending.is_empty()
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let goal = problem.goal.term();
    if matches!(goal, App(..)) {
        return named(ctx, goal, budget, rec, true);
    }
    if let Some(pf) = characterize::derive(problem, budget, rec) {
        return Some(pf);
    }
    for (i, p) in problem.premises.iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        let (types, mut body) = strip_foralls(p.fact.term());
        if types.len() > budget.remaining_work().min(2 * MAX_RULES)
            || types.iter().any(|t| t != &Set)
        {
            continue;
        }
        let mut guards = Vec::new();
        while let Imp(g, b) = body {
            guards.push(g.as_ref());
            body = b;
        }
        if guards.len() > 2 * MAX_RULES {
            continue;
        }
        let mut pointwise = false;
        if let Forall(Set, b) = body {
            if let Imp(_, r) = b.as_ref() {
                body = r;
                pointwise = true;
            }
        }
        if !contains_bundle(body) {
            continue;
        }
        if pointwise
            || types.len() + guards.len() > MAX_DEPTH
            || matches!(body, And(..))
            || inputs::projects(body, goal)
            || inputs::projects(goal, body)
            || conditional::matching(body, goal)
        {
            if let Some(pf) = inputs::apply(problem, i, &guards, types.len(), budget, rec) {
                return Some(pf);
            }
        }
        let candidates = witness::instances(ctx, &guards, vec![None; types.len()], budget);
        for values in candidates {
            let steps = types.len() + guards.len();
            if !budget.consume_work(steps) {
                return None;
            }
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(ctx, i).ok()?;
            let Some(source) =
                backchain::apply_with(ctx, rule, steps, values.into_iter(), &mut trial, |g, r| {
                    if matches!(g,Eq(Set,a,b) if a==b) {
                        let Eq(_, a, _) = g else {
                            return None;
                        };
                        return r.prove_refl(&ctx.scoped_term(a).ok()?).ok();
                    }
                    backchain::prove(ctx, g, budget, r, MAX_DEPTH)
                })
            else {
                continue;
            };
            let proof = if pointwise {
                specialize(ctx, goal, source, budget, &mut trial)
            } else if matches!(goal,Exists(_,body) if matches!(body.as_ref(),App(..))) {
                expose(ctx, goal, source, budget, &mut trial)
            } else {
                align::open(ctx, goal, source, 0, budget, &mut trial)
            };
            if proof.is_some() {
                *rec = trial;
                return proof;
            }
        }
    }
    None
}

fn specialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    source: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, b) = source.statement().term() else {
        return None;
    };
    let Imp(guard, _) = b.as_ref() else {
        return None;
    };
    let mut local = Local::new(ctx, budget)?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Some(parts) = backchain::quantified::conjuncts(h.term()) else {
            continue;
        };
        for part in parts {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = [None];
            if !match_pattern(guard, part, 1, 0, &mut slots) {
                slots.fill(None);
                if !local.matches(guard, part, &mut slots, MAX_DEPTH) {
                    continue;
                }
            }
            let [Some(x)] = slots else {
                continue;
            };
            let mut trial = rec.clone();
            let at = trial
                .prove_forall_elim(source.clone(), ctx.scoped_term(&x).ok()?)
                .ok()?;
            let mut input = trial.use_hypothesis_in(ctx, i).ok()?;
            if input.statement().term() != part {
                input = backchain::project(ctx, input, part, &mut trial)?;
            }
            let Imp(expected, _) = at.statement().term() else {
                continue;
            };
            if part != expected.as_ref() {
                if !local.compatible(part, expected, MAX_DEPTH) {
                    continue;
                }
                let eq = local.congruence(part, expected, &mut trial)?;
                input = trial.prove_eq_mp(eq, input).ok()?;
            }
            let fact = trial.prove_imp_elim(at, input).ok()?;
            if let Some(pf) = align::open(ctx, goal, fact, 0, budget, &mut trial) {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
    }
    None
}

fn named<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    pointwise: bool,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().enumerate() {
        let (n, steps, tail) = conclusion(p.fact.term());
        let Eq(Prop, l, r) = tail else {
            continue;
        };
        if n > MAX_RULES
            || steps > 2 * MAX_RULES
            || !matches!(r.as_ref(), And(..))
            || (!pointwise && contains_bundle(r))
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(l, goal, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = trial.use_premise_in(ctx, i).ok()?;
        let Some(eq) = backchain::apply(
            ctx,
            rule,
            steps,
            args.into_iter(),
            budget,
            &mut trial,
            MAX_DEPTH,
        ) else {
            continue;
        };
        let Eq(_, _, statement) = eq.statement().term() else {
            continue;
        };
        let Some(result) = align::prove(ctx, statement, 0, budget, &mut trial) else {
            continue;
        };
        let inverse = trial.prove_symm_in(ctx, eq).ok()?;
        let proof = trial.prove_eq_mp(inverse, result).ok()?;
        *rec = trial;
        return Some(proof);
    }
    None
}

fn expose<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    source: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    // Open a local predicate by its defining equivalence. Its defining
    // conjunction remains a derived premise throughout witness elimination.
    for (i, p) in rec.premises().iter().enumerate() {
        let (n, steps, tail) = conclusion(p.fact.term());
        if n != steps || n > MAX_RULES {
            continue;
        }
        let Eq(Prop, l, r) = tail else {
            continue;
        };
        if !matches!(r.as_ref(), And(..)) {
            continue;
        }
        for (j, h) in ctx.hypotheses().iter().enumerate() {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(l, h.term(), n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(ctx, i).ok()?;
            let eq = backchain::apply(ctx, rule, steps, args.into_iter(), budget, &mut trial, 1)?;
            let atom = trial.use_hypothesis_in(ctx, j).ok()?;
            let facts = trial.prove_eq_mp(eq, atom).ok()?;
            let pending = facts.statement().clone();
            let child = ctx.extend_hypothesis(pending.clone());
            let Some(pf) = align::open(
                &child,
                goal,
                source.clone().weaken_hypotheses(1),
                0,
                budget,
                &mut trial,
            ) else {
                continue;
            };
            let intro = trial.prove_imp_intro(pending, pf).ok()?;
            let proof = trial.prove_imp_elim(intro, facts).ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    align::open(ctx, goal, source, 0, budget, rec)
}
