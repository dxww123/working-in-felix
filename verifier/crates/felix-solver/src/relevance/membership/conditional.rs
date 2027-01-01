//! A relation may follow from a conditional theorem with an existential
//! hypothesis. Point the prover at the inputs of the theorem and the
//! local facts supporting its witness, retaining all original guards.
use super::*;
use crate::engines::prop_inst::{instantiate_many, match_pattern};

fn match_fact<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    pattern: &Term<G>,
    slots: &mut [Option<Term<G>>],
    scan: &mut BudgetTracker,
) -> Option<usize> {
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !scan.consume_work(1) {
            return None;
        }
        if std::mem::discriminant(pattern) != std::mem::discriminant(h.term()) {
            continue;
        }
        let mut temp = slots.to_vec();
        if match_pattern(pattern, h.term(), slots.len(), 0, &mut temp) {
            slots.clone_from_slice(&temp);
            return Some(i);
        }
    }
    None
}

pub(super) fn select<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    scan: &mut BudgetTracker,
) -> Option<links::Slice> {
    let goal = problem.goal.term();
    let (head, args) = goal.application_spine();
    if !matches!(head, Global(_)) || !args.iter().any(|t| matches!(t, App(..))) {
        return None;
    }
    for prem in problem.premises {
        if !matches!(prem.source, PremiseSource::Imported) {
            continue;
        }
        let mut t = prem.fact.term();
        let mut n = 0;
        while let Forall(Set, b) = t {
            n += 1;
            t = b;
        }
        if !(1..=12).contains(&n) {
            continue;
        }
        let mut guards = Vec::new();
        while let Imp(g, b) = t {
            guards.push(g.as_ref());
            t = b;
        }
        let Some(Exists(Set, body)) = guards.pop() else {
            continue;
        };
        if guards.len() > 16 || t.application_spine().0 != head {
            continue;
        }
        let mut known = Vars::new();
        let mut slots = vec![None; n];
        if !match_pattern(t, goal, n, 0, &mut slots) {
            continue;
        }
        for value in slots.iter_mut().flatten() {
            if !matches!(value, App(..)) {
                continue;
            }
            for (k, h) in problem.ctx.hypotheses().iter().enumerate() {
                if !scan.consume_work(1) {
                    return None;
                }
                let Eq(Set, a, b) = h.term() else {
                    continue;
                };
                if b.as_ref() == value && matches!(a.as_ref(), Bound(_)) {
                    known.insert(k);
                    *value = a.as_ref().clone();
                    break;
                }
            }
        }
        for g in guards.iter().rev() {
            known.insert(match_fact(problem.ctx, g, &mut slots, scan)?);
        }
        let values = slots.into_iter().collect::<Option<Vec<_>>>()?;
        let ex = instantiate_many(&Term::exists(Set, body.as_ref().clone()), &values);
        let Exists(_, part) = &ex else {
            continue;
        };
        let And(a, b) = part.as_ref() else {
            continue;
        };
        let mut witness = [None];
        for condition in [b, a] {
            known.insert(match_fact(problem.ctx, condition, &mut witness, scan)?);
        }
        if known.len() < problem.ctx.hypotheses().len() {
            return Some(links::Slice {
                indices: known.into_iter().collect(),
                primitive: false,
                cap: 8192,
            });
        }
    }
    None
}
