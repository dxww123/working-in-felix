//! Finite instantiation around an explicitly witnessed unary cycle.
//! Separate the local cycle from the goal orbit, so their term sets are
//! never multiplied. Congruence closure requests proofs only for equations
//! on its explanation path. Failed guards invalidate that attempt.
use super::*;
use CanonicalTerm as Term;

const MAX_ARITY: usize = 3;
const MAX_DOMAIN: usize = 5;
const MAX_INSTANCES: usize = 160;

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Term::Eq(CoreType::Set, l, r) = problem.goal.term() else {
        return None;
    };
    if !matches!(
        (l.as_ref(), r.as_ref()),
        (Term::App(..), Term::Global(_) | Term::Intrinsic(_))
            | (Term::Global(_) | Term::Intrinsic(_), Term::App(..))
    ) {
        return None;
    }
    let (op, p, q) = cycle(problem.ctx)?;
    let orbit = goal_terms(problem.goal.term(), op)?;
    let mut slice = budget.with_work_cap((budget.remaining_work() / 8 * 7).min(1792));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let result = solve(
        problem,
        op,
        &[p.clone(), q.clone()],
        &orbit,
        &mut slice,
        &mut trial,
    );
    let spent = budget.settle(before, &slice);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}

fn cycle<G: Clone + Ord>(ctx: &ProofContext<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let mut seen = BTreeSet::new();
    for h in ctx.hypotheses().iter().take(MAX_POOL_FACTS) {
        let Term::Eq(CoreType::Set, l, r) = h.term() else {
            continue;
        };
        for (f, b) in [(l, r), (r, l)] {
            let Term::App(op, a) = f.as_ref() else {
                continue;
            };
            if !matches!(op.as_ref(), Term::Global(_)) {
                continue;
            }
            if seen.contains(&(op, b, a)) {
                return Some((op, a, b));
            }
            seen.insert((op, a, b));
        }
    }
    None
}

fn goal_terms<G: Clone + Ord>(goal: &Term<G>, op: &Term<G>) -> Option<Vec<Term<G>>> {
    let mut out = Vec::new();
    let mut stack = vec![goal];
    let mut visits = 0;
    while let Some(t) = stack.pop() {
        visits += 1;
        if visits > MAX_POOL_FACTS {
            return None;
        }
        if let Term::App(f, x) = t {
            if f.as_ref() == op && !out.contains(x.as_ref()) {
                out.push(x.as_ref().clone());
            }
            stack.extend([x.as_ref(), f.as_ref()]);
        } else if let Term::Eq(_, a, b) = t {
            stack.extend([b.as_ref(), a.as_ref()]);
        }
    }
    let mut t = out.first()?.clone();
    while out.len() < MAX_DOMAIN {
        t = Term::app(op.clone(), t);
        if !out.contains(&t) {
            out.push(t.clone());
        }
    }
    (out.len() <= MAX_DOMAIN).then_some(out)
}

struct Instance<G> {
    index: usize,
    steps: usize,
    args: Vec<Term<G>>,
}

fn instantiate<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    op: &Term<G>,
    domains: [&[Term<G>]; 2],
    budget: &mut BudgetTracker,
) -> Option<Vec<(Term<G>, Instance<G>)>> {
    let mut out = Vec::new();
    let mut credit = 0;
    for (index, p) in problem.premises.iter().enumerate() {
        budget.prepay(1, &mut credit).then_some(())?;
        let mut t = p.fact.term();
        let mut n = 0;
        while let Term::Forall(CoreType::Set, body) = t {
            n += 1;
            if n > MAX_ARITY {
                break;
            }
            t = body;
        }
        if !(1..=MAX_ARITY).contains(&n) {
            continue;
        }
        let mut steps = n;
        while let Term::Imp(_, body) = t {
            budget.prepay(1, &mut credit).then_some(())?;
            steps += 1;
            t = body;
        }
        if !matches!(t, Term::Eq(CoreType::Set, ..)) || !uses(t, op, budget, &mut credit)? {
            continue;
        }
        for domain in domains {
            for mut id in 0..domain.len().pow(n as u32) {
                if !budget.consume_work(1) || out.len() == MAX_INSTANCES {
                    return None;
                }
                let mut args = Vec::with_capacity(n);
                for _ in 0..n {
                    args.push(domain[id % domain.len()].clone());
                    id /= domain.len();
                }
                out.push((instantiate_many(t, &args), Instance { index, steps, args }));
            }
        }
    }
    Some(out)
}

/// Only descend through equations and applications. The search is
/// context-free, but a shared operand may have exponentially many paths.
fn uses<G: Eq>(
    term: &Term<G>,
    op: &Term<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<bool> {
    let mut stack = vec![term];
    let mut seen = std::collections::HashSet::new();
    while let Some(t) = stack.pop() {
        budget.prepay(1, credit).then_some(())?;
        if !seen.insert(std::ptr::from_ref(t)) {
            continue;
        }
        if t == op {
            return Some(true);
        }
        if let Term::Eq(_, a, b) | Term::App(a, b) = t {
            stack.extend([a.as_ref(), b.as_ref()]);
        }
    }
    Some(false)
}

fn solve<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    op: &Term<G>,
    cycle: &[Term<G>],
    orbit: &[Term<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (terms, instances): (Vec<_>, Vec<_>) = instantiate(problem, op, [cycle, orbit], budget)?
        .into_iter()
        .unzip();
    if terms.is_empty() {
        return None;
    }
    let guard_cap = budget.remaining_work() / 4;
    let cc_cap = budget.remaining_work() - guard_cap;
    let mut guards = budget.with_work_cap(guard_cap);
    let mut cc = budget.with_work_cap(cc_cap);
    let mut prove = |id: usize, ctx: &ProofContext<G>, rec: &mut ProofReconstructor<'_, G>| {
        let inst = &instances[id];
        let rule = rec.use_premise_in(ctx, inst.index)?;
        backchain::apply(
            ctx,
            rule,
            inst.steps,
            inst.args.iter().cloned(),
            &mut guards,
            rec,
            8,
        )
        .ok_or(ReconstructError::CoreCheck)
    };
    let result = congruence::solve_with_lazy_extras(
        problem.ctx,
        problem.goal,
        &[],
        &terms,
        &mut prove,
        &mut cc,
        rec,
    );
    budget.settle(guard_cap, &guards);
    budget.settle(cc_cap, &cc);
    match result {
        EngineResult::Proved { proof, .. } => Some(proof),
        _ => None,
    }
}

#[test]
fn orbit_operator_filter_is_bounded_and_does_not_open_binders() {
    let op = Term::Global(0u32);
    let mut term = Term::Global(1);
    for _ in 0..64 {
        let child = Arc::new(term);
        term = Term::App(
            Term::App(Term::Global(2).into(), child.clone()).into(),
            child,
        );
    }
    let mut budget = BudgetTracker::new(crate::SolverBudget {
        max_work: 10,
        ..Default::default()
    });
    let mut credit = 0;
    assert_eq!(uses(&term, &op, &mut budget, &mut credit), Some(false));
    assert_eq!(budget.remaining_work(), 1);
    let hidden = Term::lam(CoreType::Set, Term::app(op.clone(), Term::Bound(0)));
    assert_eq!(uses(&hidden, &op, &mut budget, &mut credit), Some(false));
    assert_eq!(uses(&op, &op, &mut budget, &mut credit), Some(true));
    assert_eq!(uses(&term, &op, &mut budget, &mut credit), None);
    assert_eq!(budget.remaining_work(), 0);
}
