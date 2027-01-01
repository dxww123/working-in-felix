//! Search a bounded set of term rewrites. Record the concrete redex and
//! reconstruct each equality, its direction and all side conditions.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
use CanonicalTerm::{self as T, App, Eq};
use CoreType::Set;

const FRONTIER: usize = 32;
const SIZE: usize = 192;

#[derive(Clone)]
struct Pattern<'a, G> {
    from: &'a T<G>,
    to: &'a T<G>,
    n: usize,
    contracts: bool,
    permutes: bool,
    local: Option<usize>,
}
struct Change<G> {
    before: T<G>,
    after: T<G>,
    local: Option<usize>,
}
struct State<G> {
    value: T<G>,
    parent: Option<(usize, Change<G>)>,
}

fn rules<'a, G: Clone + Ord>(p: &'a SolverProblem<'_, G>) -> Option<Vec<Pattern<'a, G>>> {
    let mut rules = Vec::new();
    for premise in p.premises.iter().take(24) {
        let mut t = premise.fact.term();
        let mut n = 0;
        while let T::Forall(_, b) | T::Imp(_, b) = t {
            n += usize::from(matches!(t, T::Forall(..)));
            t = b;
        }
        let Eq(Set, a, b) = t else {
            continue;
        };
        if n == 0 || n > 16 {
            continue;
        }
        let left = prop_term_size_bounded(a, SIZE);
        let right = prop_term_size_bounded(b, SIZE);
        if left >= SIZE || right >= SIZE {
            continue;
        }
        if left == right && (a == b || a.application_spine().0 != b.application_spine().0) {
            continue;
        }
        let permutes = left == right && orientation(a, b).is_none();
        for (from, to, x, y) in [(a, b, left, right), (b, a, right, left)] {
            if x >= y && matches!(from.as_ref(), App(..)) {
                rules.push(Pattern {
                    from: from.as_ref(),
                    to: to.as_ref(),
                    n,
                    contracts: x > y,
                    permutes,
                    local: None,
                });
            }
        }
    }
    if !rules.iter().any(|r| r.contracts) || !rules.iter().any(|r| !r.contracts) {
        return None;
    }
    // Keep the stated direction for local equations. This allows
    // expansion without introducing a cycle of folding and unfolding.
    for (i, h) in p.ctx.hypotheses().iter().enumerate().take(FRONTIER) {
        let Eq(Set, from, to) = h.term() else {
            continue;
        };
        if !matches!(from.as_ref(), App(..))
            || from == to
            || prop_term_size_bounded(to, SIZE) >= SIZE
        {
            continue;
        }
        rules.push(Pattern {
            from,
            to,
            n: 0,
            contracts: false,
            permutes: false,
            local: Some(i),
        });
    }
    Some(rules)
}

pub(super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Eq(Set, start, target) = p.goal.term() else {
        return None;
    };
    let size = prop_term_size_bounded(start, SIZE);
    if size >= SIZE || size <= prop_term_size_bounded(target, SIZE) {
        return None;
    }
    let rules = rules(p)?;
    let mut search = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let initial = search.remaining_work();
    // Plain reassociation has a much smaller frontier than arbitrary
    // permutations. Charge both attempts to the same caller budget.
    let direct: Vec<_> = rules
        .iter()
        .filter(|r| !r.permutes && r.local.is_none())
        .cloned()
        .collect();
    let mut trial = rec.clone();
    let mut result = None;
    if direct.len() < rules.len() && direct.iter().any(|r| !r.contracts) {
        let mut brief = search.with_work_cap(search.remaining_work() / 2);
        let before = brief.remaining_work();
        result = find(start, target, &direct, &mut brief)
            .and_then(|path| reconstruct(p.ctx, path, &mut brief, &mut trial));
        search.settle(before, &brief);
    }
    if result.is_none() {
        trial = rec.clone();
        result = find(start, target, &rules, &mut search)
            .and_then(|path| reconstruct(p.ctx, path, &mut search, &mut trial));
    }
    let spent = budget.settle(initial, &search);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}
impl<G: Clone + Ord> Pattern<'_, G> {
    fn applies_to(&self, term: &T<G>, concrete: bool) -> bool {
        if concrete {
            self.local.is_some() && self.from == term
        } else {
            self.local.is_none() && term.application_spine().0 == self.from.application_spine().0
        }
    }

    fn change(&self, term: &T<G>) -> Option<Change<G>> {
        let after = if self.local.is_some() {
            self.to.clone()
        } else {
            let mut slots = vec![None; self.n];
            if !match_pattern(self.from, term, self.n, 0, &mut slots) {
                return None;
            }
            let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
            // Reassociate before permuting a composite operand. Individual
            // operands can have type proofs when no closure rule is supplied.
            if self.permutes
                && args.iter().any(|arg| {
                    matches!(arg, App(..))
                        && match_pattern(self.from, arg, self.n, 0, &mut vec![None; self.n])
                })
            {
                return None;
            }
            let after = instantiate_many(self.to, &args);
            if prop_term_size_bounded(&after, SIZE) > prop_term_size_bounded(term, SIZE) {
                return None;
            }
            after
        };
        Some(Change {
            before: term.clone(),
            after,
            local: self.local,
        })
    }
}

fn find<G: Clone + Ord>(
    start: &T<G>,
    target: &T<G>,
    rules: &[Pattern<'_, G>],
    budget: &mut BudgetTracker,
) -> Option<Vec<State<G>>> {
    let mut todo = vec![State {
        value: start.clone(),
        parent: None,
    }];
    let mut seen = std::collections::BTreeSet::from([start.clone()]);
    let mut queue = std::collections::VecDeque::from([0usize]);
    let has_concrete = rules.iter().any(|r| r.local.is_some());
    'search: while let Some(index) = queue.pop_front() {
        let value = todo[index].value.clone();
        // First use an exact local equation if one is available. Applying
        // a permutation beneath a matching term would obscure that equation.
        for concrete in [true, false] {
            if concrete && !has_concrete {
                continue;
            }
            let mut stack = vec![&value];
            while let Some(term) = stack.pop() {
                let App(f, x) = term else {
                    continue;
                };
                stack.extend([f.as_ref(), x.as_ref()]);
                for rule in rules.iter().filter(|r| r.applies_to(term, concrete)) {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let Some(change) = rule.change(term) else {
                        continue;
                    };
                    let (next, _) = replace_subterm(&value, term, &change.after, 0);
                    if (concrete && prop_term_size_bounded(&next, SIZE) >= SIZE)
                        || !seen.insert(next.clone())
                    {
                        continue;
                    }
                    let done = &next == target;
                    // A premature inverse step can create a neutral element
                    // with no available type proof. Prefer a contraction only
                    // when it exposes the final reduction at the root.
                    if concrete || (rule.contracts && final_step(&next, target, rules)) {
                        queue.push_front(todo.len());
                    } else {
                        queue.push_back(todo.len());
                    }
                    todo.push(State {
                        value: next,
                        parent: Some((index, change)),
                    });
                    if done {
                        return Some(todo);
                    }
                    if todo.len() >= FRONTIER {
                        return None;
                    }
                    if concrete {
                        continue 'search;
                    }
                }
            }
        }
    }
    None
}
fn final_step<G: Clone + Ord>(term: &T<G>, target: &T<G>, rules: &[Pattern<'_, G>]) -> bool {
    rules.iter().filter(|r| r.contracts).any(|r| {
        let mut slots = vec![None; r.n];
        match_pattern(r.from, term, r.n, 0, &mut slots)
            && match_pattern(r.to, target, r.n, 0, &mut slots)
    })
}
fn reconstruct<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    path: Vec<State<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let last = path.last()?;
    let mut current = last;
    let mut have = rec.prove_refl(&ctx.scoped_term(&last.value).ok()?).ok()?;
    while let Some((parent, change)) = &current.parent {
        let step = if let Some(i) = change.local {
            rec.use_hypothesis_in(ctx, i).ok()?
        } else {
            equation::step_with(
                ctx,
                rec,
                budget,
                &change.before,
                Some(&change.after),
                |g, limit, r| {
                    projection::known_instance(ctx, g, limit, r)
                        .or_else(|| via_alias(ctx, g, limit, r))
                },
            )?
        };
        let back = rec.prove_symm_in(ctx, step).ok()?;
        current = &path[*parent];
        let lhs = build_leibniz_pred(&current.value, &change.before)?;
        let rhs = felix_core::shift_canonical(1, 0, &last.value);
        let pred = Eq(Set, lhs.into(), rhs.into());
        let goal = Eq(Set, current.value.clone().into(), last.value.clone().into());
        have = rec.prove_subst_eq_in(ctx, have, back, &pred, &goal).ok()?;
    }
    Some(have)
}
fn via_alias<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guard: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(Set, name, value) = h.term() else {
            continue;
        };
        if !matches!(name.as_ref(), T::Bound(_)) || !matches!(value.as_ref(), App(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let (expanded, changed) = replace_subterm(guard, name, value, 0);
        if !changed {
            continue;
        }
        let mut trial = rec.clone();
        let Some(pf) = projection::known_instance(ctx, &expanded, budget, &mut trial) else {
            continue;
        };
        let eq = trial.use_hypothesis_in(ctx, i).ok()?;
        let rev = trial.prove_symm_in(ctx, eq).ok()?;
        let pred = build_leibniz_pred(guard, name)?;
        let result = trial.prove_subst_eq_in(ctx, pf, rev, &pred, guard).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}
