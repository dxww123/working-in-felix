//! Instantiate a conditional contract whose result is a conjunction.
//! First match the entire output, then recover missing arguments from
//! equations determining those outputs. Guards are still proved one by one.
use super::*;
use CanonicalTerm::*;
use CoreType::Set;

const MAX_PARAMETERS: usize = 48;
const PREFIX: usize = 48;
const MAX_CONTRACTS: usize = 48;

struct Contract<'a, G> {
    arity: usize,
    guards: Vec<&'a CanonicalTerm<G>>,
    result: &'a CanonicalTerm<G>,
}

fn parse<G>(mut t: &CanonicalTerm<G>) -> Option<Contract<'_, G>> {
    let mut n = 0;
    while let Forall(Set, b) = t {
        n += 1;
        if n > MAX_PARAMETERS {
            return None;
        }
        t = b;
    }
    let mut guards = Vec::new();
    while let Imp(g, b) = t {
        if guards.len() == MAX_PARAMETERS {
            return None;
        }
        guards.push(g.as_ref());
        t = b;
    }
    (n + guards.len() > MAX_SPINE && matches!(t, And(..))).then_some(Contract {
        arity: n,
        guards,
        result: t,
    })
}

pub(super) fn first<G>(problem: &SolverProblem<'_, G>, probe: &mut BudgetTracker) -> Option<usize> {
    if !matches!(problem.goal.term(), Forall(Set, b)
        if matches!(b.as_ref(), Imp(_, out) if matches!(out.as_ref(), And(..))))
    {
        return None;
    }
    for (i, p) in problem.premises.iter().enumerate() {
        if i >= PREFIX && (i - PREFIX).is_multiple_of(8) && !probe.consume_work(1) {
            break;
        }
        if parse(p.fact.term()).is_some() {
            return Some(i);
        }
    }
    None
}

pub(super) fn apply<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    first: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, b) = problem.goal.term() else {
        return None;
    };
    let Imp(assumption, goal) = b.as_ref() else {
        return None;
    };
    let scope = problem.ctx.extend_binder(Set);
    let condition = scope.scoped_term(assumption).ok()?;
    let ctx = scope.extend_hypothesis(condition.clone());
    let mut index = quantified::AtomIndex::new();
    for h in ctx.hypotheses() {
        if let Some(atoms) = quantified::conjuncts(h.term()) {
            for t in atoms {
                if matches!(t, App(..) | Eq(Set, ..)) {
                    index.insert(t, budget)?;
                }
            }
        }
    }
    // Preserve the original per-premise cost in the prefix. Later misses
    // before the first contract were already charged during discovery.
    if !budget.consume_work(first.min(PREFIX)) {
        return None;
    }
    // Bound the additional tail independently of the number of imports.
    let limit = PREFIX.saturating_sub(first) + budget.remaining_work() / 2;
    let mut candidates = 0;
    for (i, p) in problem.premises.iter().enumerate().skip(first).take(limit) {
        if candidates == MAX_CONTRACTS {
            break;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let Some(Contract {
            arity: n,
            guards,
            result,
        }) = parse(p.fact.term())
        else {
            continue;
        };
        candidates += 1;
        let mut slots = vec![None; n];
        if !match_pattern(result, goal, n, 0, &mut slots) {
            continue;
        }
        for g in guards.iter().rev() {
            if slots.iter().all(Option::is_some) {
                break;
            }
            if matches!(g, App(..) | Eq(Set, ..)) {
                index.matching(g, &mut slots, budget);
            }
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = trial.use_premise_in(&ctx, i).ok()?;
        let Some(pf) = super::apply(
            &ctx,
            rule,
            n + guards.len(),
            args.into_iter(),
            budget,
            &mut trial,
            8,
        ) else {
            continue;
        };
        let discharged = trial.prove_imp_intro(condition, pf).ok()?;
        let proof = trial
            .prove_forall_intro_in(problem.ctx, Set, discharged)
            .ok()?;
        *rec = trial;
        return Some(proof);
    }
    None
}
