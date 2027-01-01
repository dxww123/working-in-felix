//! Connect two arguments of a relation through a common constructor.
//! A pointwise description can expose that constructor on one side, and
//! an alias on the other can give the input in terms of its components.
//! Keep the original quantified facts. No instance is taken on trust.
use super::*;
use crate::engines::prop_inst::match_pattern;
use felix_core::instantiate_canonical;

fn focused(indices: Vars, primitive: bool) -> links::Slice {
    links::Slice {
        indices: indices.into_iter().collect(),
        primitive,
        cap: 8192,
    }
}

/// Compare an application against a pointwise description of the other
/// side. A single differing argument can expose a side condition between
/// the remaining operand and a parameter of its definition.
pub(super) fn rewrite<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    scan: &mut BudgetTracker,
) -> Option<links::Slice> {
    let Eq(Set, l, r) = goal else {
        return None;
    };
    let hyps = ctx.hypotheses();
    for (app, defined) in [(l, r), (r, l)] {
        let (head, args) = app.application_spine();
        if args.len() < 2 || !matches!(defined.as_ref(), App(..)) {
            continue;
        }
        for (i, h) in hyps.iter().enumerate() {
            if !scan.consume_work(1) {
                return None;
            }
            let Some((arg, guard)) = description(h.term(), defined, head) else {
                continue;
            };
            let Forall(_, b) = h.term() else {
                continue;
            };
            let Imp(_, body) = b.as_ref() else {
                continue;
            };
            let Eq(_, _, rhs) = body.as_ref() else {
                continue;
            };
            let expanded = instantiate_canonical(&arg, rhs);
            let (_, other) = expanded.application_spine();
            if args.len() != other.len() {
                continue;
            }
            let mut different = args.iter().copied().zip(other).filter(|(a, b)| a != b);
            let Some((name, parameter)) = different.next() else {
                continue;
            };
            if different.next().is_some() || !matches!(name, Bound(_)) {
                continue;
            }
            let mut indices = Vars::from([i]);
            let mut operands = Vec::new();
            for (k, local) in hyps.iter().enumerate() {
                if !scan.consume_work(1) {
                    return None;
                }
                if local.term() == &guard {
                    indices.insert(k);
                }
                let Eq(Set, x, value) = local.term() else {
                    continue;
                };
                let (_, inputs) = value.application_spine();
                if x.as_ref() == name && inputs.contains(&parameter) {
                    indices.insert(k);
                    operands = inputs;
                }
            }
            if operands.is_empty() || indices.len() < 3 {
                continue;
            }
            for (k, local) in hyps.iter().enumerate() {
                if !scan.consume_work(1) {
                    return None;
                }
                let (_, terms) = local.term().application_spine();
                if terms.iter().any(|x| operands.contains(x))
                    && terms.iter().any(|x| args.contains(x))
                {
                    indices.insert(k);
                }
            }
            if (4..=12).contains(&indices.len()) {
                return Some(focused(indices, false));
            }
        }
    }
    None
}

/// A negative separation predicate and a local positive law can only
/// overlap outside that law's guard. Select the law plus the equation
/// connecting its domain to the comprehension's domain.
pub(super) fn separation<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    scan: &mut BudgetTracker,
) -> Option<links::Slice> {
    let (_, args) = goal.application_spine();
    let [set, other] = args.as_slice() else {
        return None;
    };
    let (Intrinsic(Tag::Sep), values) = set.application_spine() else {
        return None;
    };
    let [domain, Lam(Set, predicate)] = values.as_slice() else {
        return None;
    };
    let Not(excluded) = predicate.as_ref() else {
        return None;
    };
    let shifted = felix_core::shift_canonical(1, 0, other);
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !scan.consume_work(1) {
            return None;
        }
        let Forall(Set, b) = h.term() else {
            continue;
        };
        let Imp(guard, claim) = b.as_ref() else {
            continue;
        };
        if claim != excluded {
            continue;
        }
        let App(_, restriction) = guard.as_ref() else {
            continue;
        };
        let (_, items) = restriction.application_spine();
        if !items.contains(&&shifted) {
            continue;
        }
        let mut indices = Vars::from([i]);
        for (k, local) in ctx.hypotheses().iter().enumerate() {
            if !scan.consume_work(1) {
                return None;
            }
            let Eq(Set, a, b) = local.term() else {
                continue;
            };
            for (x, y) in [(a, b), (b, a)] {
                if y.as_ref() == *domain && items.contains(&&felix_core::shift_canonical(1, 0, x)) {
                    indices.insert(k);
                }
            }
        }
        return Some(focused(indices, true));
    }
    None
}

fn description<G: Clone + Ord>(
    root: &Term<G>,
    left: &Term<G>,
    head: &Term<G>,
) -> Option<(Term<G>, Term<G>)> {
    let Forall(Set, b) = root else {
        return None;
    };
    let Imp(guard, body) = b.as_ref() else {
        return None;
    };
    let Eq(Set, pattern, out) = body.as_ref() else {
        return None;
    };
    let mut slots = [None];
    if out.application_spine().0 != head || !match_pattern(pattern, left, 1, 0, &mut slots) {
        return None;
    }
    let argument = slots[0].take()?;
    Some((argument.clone(), instantiate_canonical(&argument, guard)))
}

pub(super) fn select<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    globals: &BTreeSet<G>,
    scan: &mut BudgetTracker,
) -> Option<Vec<usize>> {
    let App(relation, right) = problem.goal.term() else {
        return None;
    };
    let App(_, left) = relation.as_ref() else {
        return None;
    };
    if !matches!(left.as_ref(), App(..)) || !visible(globals, right) {
        return None;
    }
    let (head, inputs) = right.application_spine();
    let &subject = inputs.first()?;
    if !matches!(subject, Bound(_)) {
        return None;
    }
    let hyps = problem.ctx.hypotheses();
    let mut point = None;
    let mut alias = None;
    for (i, h) in hyps.iter().enumerate() {
        if !scan.consume_work(1) {
            return None;
        }
        if point.is_none() {
            if let Some((arg, guard)) = description(h.term(), left, head) {
                point = Some((i, arg, guard));
            }
        }
        if alias.is_none() {
            if let Eq(Set, a, b) = h.term() {
                if a.as_ref() == subject && matches!(b.as_ref(), App(..)) && visible(globals, b) {
                    alias = Some((i, b.as_ref()));
                }
            }
        }
        if alias.is_some() && point.is_some() {
            break;
        }
    }
    let (i, arg, guard) = point?;
    let (j, value) = alias?;
    let (_, mut inputs) = value.application_spine();
    inputs.push(subject);
    let mut indices = Vars::from([i, j]);
    let mut guarded = false;
    for (k, h) in hyps.iter().enumerate() {
        if !scan.consume_work(1) || indices.len() > 16 {
            return None;
        }
        let mut t = h.term();
        if t == &guard {
            indices.insert(k);
            guarded = true;
            continue;
        }
        let instance;
        if let Forall(Set, b) = t {
            let Imp(condition, result) = b.as_ref() else {
                continue;
            };
            if !matches!(result.as_ref(), App(..))
                || !visible(globals, result)
                || instantiate_canonical(&arg, condition) != guard
            {
                continue;
            }
            instance = instantiate_canonical(&arg, result);
            t = &instance;
        }
        if !matches!(t, App(..)) || !visible(globals, t) {
            continue;
        }
        let (_, args) = t.application_spine();
        if args.iter().any(|a| {
            inputs.contains(a)
                || (a.application_spine().0 == head
                    && a.application_spine().1.iter().any(|x| inputs.contains(x)))
        }) {
            indices.insert(k);
        }
    }
    (guarded && indices.len() < hyps.len()).then(|| indices.into_iter().collect())
}
