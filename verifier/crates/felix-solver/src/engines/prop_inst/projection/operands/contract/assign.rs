//! Infer omitted parameters from quantified inputs and definitions.
//! Candidates are hints only. Application verifies each guard separately.
use super::*;

pub(super) fn complete<G: Clone + Ord>(
    local: &Local<'_, G>,
    rule: &Schema<'_, G>,
    facts: &[&Term<G>],
    mut slots: Vec<Option<Term<G>>>,
    budget: &mut BudgetTracker,
    rec: &ProofReconstructor<'_, G>,
) -> Option<Vec<Term<G>>> {
    let guards = rule.guards.as_slice();
    let pointwise = matches!(
        rule.outputs.as_slice(),
        [Term::Forall(..) | Term::Exists(..)]
    );
    // An existential package can hide a shared parameter of several
    // quantified guards. Constrain it from rigid atomic joins before
    // choosing among otherwise indistinguishable quantified inputs.
    if matches!(rule.outputs.as_slice(), [Term::Exists(..)]) {
        for &guard in guards {
            if !matches!(guard, Term::App(..)) {
                continue;
            }
            let (_, args) = guard.application_spine();
            let mut bound = false;
            let mut missing = false;
            for arg in args {
                if let Term::Bound(i) = arg {
                    if *i < slots.len() {
                        if slots[slots.len() - 1 - i].is_some() {
                            bound = true;
                        } else {
                            missing = true;
                        }
                    }
                }
            }
            if bound && missing {
                tuple::match_unique(local, guard, &mut slots, budget)?;
            }
        }
    }
    // Several quantified hypotheses can have the same shape. When an
    // atomic result names their arguments through equations, propagate
    // those constraints first instead of choosing by hypothesis order.
    let mut bound = 0;
    if matches!(rule.outputs.as_slice(), [Term::App(..)]) && slots.iter().any(Option::is_none) {
        slots = definitions(local, guards, facts, slots, budget, rec)?;
        bound = slots.iter().flatten().count();
        if bound == slots.len() {
            return slots.into_iter().collect();
        }
    }
    for &guard in guards {
        let (n, _, pattern) = conclusion(guard);
        if n == 0 || n > MAX_DEPTH {
            continue;
        }
        'part: for part in conjuncts(pattern)?.into_iter().rev() {
            for &fact in facts.iter().filter(|f| matches!(f, Term::Forall(..))) {
                let (m, _, output) = conclusion(fact);
                if n != m {
                    continue;
                }
                for t in conjuncts(output)?.into_iter().rev() {
                    if std::mem::discriminant(part) != std::mem::discriminant(t) {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut tmp = slots.clone();
                    if match_pattern(part, t, slots.len(), n, &mut tmp) {
                        if !inputs(local, guard, fact, &mut tmp, budget) {
                            continue;
                        }
                    } else if pointwise
                        && matches!(part, Term::App(..))
                        && part.application_spine().0 == t.application_spine().0
                    {
                        // A different domain rules out this candidate before
                        // expanding the (potentially large) application.
                        tmp.clone_from_slice(&slots);
                        if !inputs(local, guard, fact, &mut tmp, budget)
                            || !input_matches(local, part, t, n, &mut tmp, MAX_DEPTH, budget)
                        {
                            continue;
                        }
                    } else {
                        continue;
                    }
                    slots = tmp;
                    if slots.iter().all(Option::is_some) {
                        return slots.into_iter().collect();
                    }
                    if pointwise {
                        continue 'part;
                    }
                }
            }
        }
    }
    if slots.iter().flatten().count() > bound {
        slots = definitions(local, guards, facts, slots, budget, rec)?;
    }
    if slots.iter().any(Option::is_none) {
        for &guard in guards {
            if !matches!(guard, Term::App(..)) {
                continue;
            }
            for &t in facts {
                if !matches!(t, Term::App(..))
                    || guard.application_spine().0 != t.application_spine().0
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut candidate = slots.clone();
                if local.matches(guard, t, &mut candidate, MAX_DEPTH) {
                    if candidate.iter().all(Option::is_some) {
                        return candidate.into_iter().collect();
                    }
                    // One guard may bind only part of the omitted
                    // arguments. Accept a partial assignment only on a
                    // strict join with an already bound parameter.
                    let mut alone = vec![None; slots.len()];
                    if match_pattern(guard, t, slots.len(), 0, &mut alone)
                        && alone.iter().zip(&slots).any(|(a, b)| a.is_some() && a == b)
                        && candidate.iter().flatten().count() > slots.iter().flatten().count()
                    {
                        slots = candidate;
                        break;
                    }
                }
            }
        }
    }
    slots.into_iter().collect()
}

fn definitions<G: Clone + Ord>(
    local: &Local<'_, G>,
    guards: &[&Term<G>],
    facts: &[&Term<G>],
    mut slots: Vec<Option<Term<G>>>,
    budget: &mut BudgetTracker,
    rec: &ProofReconstructor<'_, G>,
) -> Option<Vec<Option<Term<G>>>> {
    // A freshly introduced name is frequently defined in terms of the
    // previous names. Work backwards, stopping at a fixed point.
    for _ in 0..slots.len() {
        let start = slots.iter().flatten().count();
        for &guard in guards.iter().rev() {
            let Term::Eq(CoreType::Set, x, y) = guard else {
                continue;
            };
            let Term::Bound(i) = x.as_ref() else {
                continue;
            };
            let Some(Some(value)) = slots.get(slots.len().checked_sub(i + 1)?) else {
                continue;
            };
            if !budget.consume_work(1) {
                return None;
            }
            let mut candidates = vec![value.clone()];
            for fact in facts {
                if let Term::Eq(CoreType::Set, a, b) = fact {
                    if a.as_ref() == value {
                        candidates.push(b.as_ref().clone());
                    }
                }
            }
            for j in 0..candidates.len() {
                if let Some(v) = unfold(&candidates[j], rec, budget) {
                    candidates.push(v);
                }
            }
            for term in candidates {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut tmp = slots.clone();
                if local.matches(y, &term, &mut tmp, MAX_DEPTH) {
                    slots = tmp;
                    break;
                }
                // The last argument may itself be a derived application.
                // Keep an already determined prefix, but still require a
                // proof of the complete equation when applying the rule.
                if let (Term::App(f, _), Term::App(g, _)) = (y.as_ref(), &term) {
                    let mut prefix = slots.clone();
                    if local.matches(f, g, &mut prefix, MAX_DEPTH)
                        && prefix.iter().all(Option::is_some)
                    {
                        slots = prefix;
                        break;
                    }
                }
            }
        }
        let bound = slots.iter().flatten().count();
        if bound == start || bound == slots.len() {
            break;
        }
    }
    Some(slots)
}

fn inputs<G: Clone + Ord>(
    local: &Local<'_, G>,
    mut pattern: &Term<G>,
    mut actual: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> bool {
    let mut depth = 0;
    loop {
        match (pattern, actual) {
            (Term::Forall(a, p), Term::Forall(b, t)) if a == b => {
                depth += 1;
                pattern = p;
                actual = t;
            }
            (Term::Imp(a, p), Term::Imp(b, t)) => {
                let mut exact = slots.to_vec();
                if match_pattern(a, b, slots.len(), depth, &mut exact) {
                    slots.clone_from_slice(&exact);
                } else if !input_matches(local, a, b, depth, slots, MAX_DEPTH, budget) {
                    return false;
                }
                pattern = p;
                actual = t;
            }
            (Term::Forall(..) | Term::Imp(..), _) => return false,
            _ => return true,
        }
    }
}

/// Under a quantified guard an argument may be a local name for the
/// required expression. Move only binder-independent terms to the ambient
/// context. The application still proves the guard after instantiation.
fn input_matches<G: Clone + Ord>(
    local: &Local<'_, G>,
    pat: &Term<G>,
    actual: &Term<G>,
    bound: usize,
    slots: &mut [Option<Term<G>>],
    depth: usize,
    budget: &mut BudgetTracker,
) -> bool {
    if depth == 0 || !budget.consume_work(1) {
        return false;
    }
    if !contains_bound_below(pat, bound) && !contains_bound_below(actual, bound) {
        return local.match_output(
            &unshift_canonical(bound, 0, pat),
            &unshift_canonical(bound, 0, actual),
            slots,
            budget,
            depth,
        );
    }
    if let (Term::App(f, x), Term::App(g, y)) = (pat, actual) {
        return input_matches(local, f, g, bound, slots, depth - 1, budget)
            && input_matches(local, x, y, bound, slots, depth - 1, budget);
    }
    match_pattern(pat, actual, slots.len(), bound, slots)
}

fn unfold<G: Clone + Ord>(
    value: &Term<G>,
    rec: &ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Option<Term<G>> {
    if !matches!(value, Term::App(..)) {
        return None;
    }
    for p in rec.premises().iter().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        let Term::Eq(CoreType::Set, l, r) = t else {
            continue;
        };
        if n != steps || n > MAX_DEPTH || !matches!(l.as_ref(), Term::App(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut tmp = vec![None; n];
        if match_pattern(l, value, n, 0, &mut tmp) {
            let args = tmp.into_iter().collect::<Option<Vec<_>>>()?;
            return Some(instantiate_many(r, &args));
        }
    }
    None
}
