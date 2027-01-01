//! A guarded case theorem may use an expanded form of one alternative.
//! Fold it back under a disjunction using only the provided equivalence.
use super::*;
use CanonicalTerm::*;

fn schema<G>(mut t: &CanonicalTerm<G>) -> Option<(usize, &CanonicalTerm<G>)> {
    let mut n = 0;
    while let Forall(CoreType::Set, b) = t {
        n += 1;
        if n > 8 {
            return None;
        }
        t = b;
    }
    Some((n, t))
}

fn bind<G: Clone + Ord>(
    pattern: &CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
    n: usize,
) -> Option<Vec<CanonicalTerm<G>>> {
    let mut slots = vec![None; n];
    match_pattern(pattern, goal, n, 0, &mut slots).then_some(())?;
    slots.into_iter().collect()
}

struct Expansion<G> {
    index: usize,
    on_left: bool,
    args: Vec<CanonicalTerm<G>>,
    target: CanonicalTerm<G>,
}

const PREFIX: usize = 64;
const MAX_EXPANSIONS: usize = 8;

pub(super) fn prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    // Try the original prefix before spending anything on later definitions.
    // Each batch shares the same expansion cap and scans the case rules once.
    let early = expansions(problem, budget, 0..PREFIX, MAX_EXPANSIONS)?;
    if !early.is_empty() {
        if let Some(pf) = case_rule(problem, &early, budget, rec) {
            return Some(pf);
        }
    }
    let room = MAX_EXPANSIONS - early.len();
    if room == 0 || problem.premises.len() <= PREFIX {
        return None;
    }
    // One work unit per block of eight. Keep half for matching and replay.
    let end = PREFIX.saturating_add((budget.remaining_work() / 2).saturating_mul(8));
    let late = expansions(problem, budget, PREFIX..end, room)?;
    if late.is_empty() {
        return None;
    }
    case_rule(problem, &late, budget, rec)
}

fn expansions<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    range: std::ops::Range<usize>,
    room: usize,
) -> Option<Vec<Expansion<G>>> {
    let Or(a, b) = problem.goal.term() else {
        return None;
    };
    let mut expansions = Vec::new();
    for (i, p) in problem
        .premises
        .iter()
        .enumerate()
        .take(range.end)
        .skip(range.start)
    {
        if i >= PREFIX && expansions.len() == room {
            break;
        }
        if i % 8 == 0 && !budget.consume_work(1) {
            return None;
        }
        let Some((n, Eq(CoreType::Prop, left, right))) = schema(p.fact.term()) else {
            continue;
        };
        if !matches!(right.as_ref(), Or(..)) || !matches!(left.as_ref(), App(..)) {
            continue;
        }
        for (on_left, goal) in [(true, a), (false, b)] {
            let Some(args) = bind(left, goal, n) else {
                continue;
            };
            if expansions.len() >= room || !budget.consume_work(1) {
                break;
            }
            let expanded = super::super::instantiate_many(right, &args);
            let target = if on_left {
                Or(expanded.into(), b.clone())
            } else {
                Or(a.clone(), expanded.into())
            };
            expansions.push(Expansion {
                index: i,
                on_left,
                args,
                target,
            });
        }
    }
    Some(expansions)
}

fn local<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    t: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Some(i) = ctx.hypotheses().iter().position(|h| h.term() == t) {
        return rec.use_hypothesis_in(ctx, i).ok();
    }
    if matches!(t, App(..)) {
        if let Some(i) = ctx
            .hypotheses()
            .iter()
            .position(|h| contains_conjunct(h.term(), t, MAX_DEPTH))
        {
            let source = rec.use_hypothesis_in(ctx, i).ok()?;
            return project(ctx, source, t, rec);
        }
        return super::super::projection::local_atom(ctx, t, budget, rec);
    }
    let And(a, b) = t else {
        return None;
    };
    let left = local(ctx, a, budget, rec, depth - 1)?;
    let right = local(ctx, b, budget, rec, depth - 1)?;
    rec.prove_and_intro(left, right).ok()
}

fn case_rule<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    expansions: &[Expansion<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    // A bounded scan only examines the outer constructors. Charge each
    // block, plus every structural match and every guard actually tried.
    for (i, p) in problem.premises.iter().enumerate() {
        if i % 32 == 0 && !budget.consume_work(1) {
            return None;
        }
        let Some((n, mut tail)) = schema(p.fact.term()) else {
            continue;
        };
        let mut steps = n;
        while let Imp(_, b) = tail {
            if steps == 16 {
                break;
            }
            steps += 1;
            tail = b;
        }
        let Or(a, b) = tail else {
            continue;
        };
        for item in expansions {
            let Or(x, y) = &item.target else {
                continue;
            };
            if std::mem::discriminant(a.as_ref()) != std::mem::discriminant(x.as_ref())
                || std::mem::discriminant(b.as_ref()) != std::mem::discriminant(y.as_ref())
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let Some(args) = bind(tail, &item.target, n) else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(problem.ctx, i).ok()?;
            if let Some(proof) = apply_with(
                problem.ctx,
                rule,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| local(problem.ctx, g, budget, r, 8),
            ) {
                let pf = trial.use_premise_in(problem.ctx, item.index).ok()?;
                let def = apply(
                    problem.ctx,
                    pf,
                    item.args.len(),
                    item.args.iter().cloned(),
                    budget,
                    &mut trial,
                    1,
                )?;
                let result = fold(problem.ctx, proof, def, item.on_left, &mut trial)?;
                *rec = trial;
                return Some(result);
            }
        }
    }
    None
}

fn fold<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    cases: BuiltProof<G>,
    definition: BuiltProof<G>,
    left: bool,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Or(a, b) = cases.statement().term() else {
        return None;
    };
    let Eq(_, short, _) = definition.statement().term() else {
        return None;
    };
    let short = ctx.scoped_term(short).ok()?;
    let reversed = rec.prove_symm_in(ctx, definition).ok()?;
    let mut branch = |on_left: bool, t: &CanonicalTerm<G>| {
        let premise = ctx.scoped_term(t).ok()?;
        let child = ctx.extend_hypothesis(premise.clone());
        let mut pf = rec.use_hypothesis_in(&child, 0).ok()?;
        let other = if on_left == left {
            pf = rec.prove_eq_mp(reversed.clone(), pf).ok()?;
            ctx.scoped_term(if on_left { b } else { a }).ok()?
        } else {
            short.clone()
        };
        let sum = if on_left {
            rec.prove_or_left_in(&child, pf, other)
        } else {
            rec.prove_or_right_in(&child, other, pf)
        }
        .ok()?;
        rec.prove_imp_intro(premise, sum).ok()
    };
    let l = branch(true, a)?;
    let r = branch(false, b)?;
    rec.prove_or_elim_in(ctx, cases, l, r).ok()
}
