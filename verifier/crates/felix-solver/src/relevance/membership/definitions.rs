//! Project premises of a named predicate onto the local evidence for its
//! defining conjuncts. A matching pointwise domain selects candidates only.
//! The complete quantified contracts are proved again in the focused search.
use super::*;
use crate::engines::prop_inst::{instantiate_many, match_pattern};

fn unfold<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    goal: &Term<G>,
    limit: &mut BudgetTracker,
) -> Option<Term<G>> {
    for p in problem.premises {
        if !limit.consume_work(1) {
            return None;
        }
        let mut n = 0;
        let mut tail = p.fact.term();
        while let Forall(Set, body) = tail {
            n += 1;
            tail = body;
        }
        if n > 12 {
            continue;
        }
        let Eq(Prop, l, r) = tail else {
            continue;
        };
        if !matches!(l.application_spine().0, Global(_)) {
            continue;
        }
        let mut slots = vec![None; n];
        if !match_pattern(l, goal, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        return Some(instantiate_many(r, &args));
    }
    None
}

fn domain<G>(term: &Term<G>) -> Option<&Term<G>> {
    let Forall(Set, b) = term else {
        return None;
    };
    let Imp(input, _) = b.as_ref() else {
        return None;
    };
    Some(input.as_ref())
}

pub(super) fn select<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    limit: &mut BudgetTracker,
) -> Option<links::Slice> {
    let App(head, argument) = problem.goal.term() else {
        return None;
    };
    if !matches!(head.as_ref(), Global(_)) || !matches!(argument.as_ref(), App(..)) {
        return None;
    }
    let hyps = problem.ctx.hypotheses();
    let (index, name) = hyps.iter().enumerate().find_map(|(i, h)| match h.term() {
        Eq(Set, l, r) if matches!(l.as_ref(), Bound(_)) && r == argument => Some((i, l.as_ref())),
        _ => None,
    })?;
    let mut predicate = Term::app(head.as_ref().clone(), name.clone());
    for _ in 0..4 {
        predicate = unfold(problem, &predicate, limit)?;
        if !matches!(predicate, App(..)) {
            break;
        }
    }
    if !matches!(predicate, And(..)) {
        return None;
    }
    let mut keep = Vars::from([index]);
    let mut leaves = vec![&predicate];
    let mut pointwise = false;
    while let Some(t) = leaves.pop() {
        if !limit.consume_work(1) || keep.len() > 16 {
            return None;
        }
        if let And(a, b) = t {
            leaves.extend([a.as_ref(), b.as_ref()]);
            continue;
        }
        let mut matched = false;
        for (i, h) in hyps.iter().enumerate() {
            if !limit.consume_work(1) {
                return None;
            }
            if h.term() == t {
                keep.insert(i);
                matched = true;
                break;
            }
            if let Some(input) = domain(t) {
                if domain(h.term()) == Some(input) {
                    keep.insert(i);
                    pointwise = true;
                    matched = true;
                }
            }
        }
        if !matched {
            return None;
        }
    }
    (pointwise && keep.len() < hyps.len()).then(|| links::Slice {
        indices: keep.into_iter().collect(),
        primitive: true,
        cap: 32768,
    })
}
