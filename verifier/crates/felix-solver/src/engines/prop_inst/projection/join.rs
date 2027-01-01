//! Compose two Horn clauses when a parameter in an input is absent from
//! the conclusion. Match their shared argument against the goal first,
//! then use the producer's actual output to fill the open slot. This avoids
//! enumerating arbitrary terms or subsets of the local context.
use super::*;
use crate::engines::set_builders;
mod pointwise;

struct Schema<'a, G> {
    index: usize,
    arity: usize,
    guards: Vec<&'a Term<G>>,
    output: &'a Term<G>,
}

impl<'a, G: Clone> Schema<'a, G> {
    fn parse(index: usize, mut t: &'a Term<G>) -> Option<Self> {
        let mut arity = 0;
        while let Term::Forall(CoreType::Set, b) = t {
            arity += 1;
            if arity > MAX_DEPTH {
                return None;
            }
            t = b;
        }
        let mut guards = Vec::new();
        while let Term::Imp(a, b) = t {
            if guards.len() >= MAX_DEPTH {
                return None;
            }
            guards.push(a.as_ref());
            t = b;
        }
        if arity == 0 || !matches!(t, Term::App(..)) {
            return None;
        }
        Some(Self {
            index,
            arity,
            guards,
            output: t,
        })
    }
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let goal = problem.goal.term();
    let (head, args) = goal.application_spine();
    let mut scan = RuleScan::new(problem.premises, budget);
    let mut rules = Vec::new();
    while let Some(rule) = scan.find(budget, |i, term| {
        Schema::parse(i, term).filter(|r| r.output.application_spine().0 == head)
    }) {
        rules.push(rule);
    }
    // Check applicability on the same bounded list used for the join.
    if rules.len() < 2
        || !rules.iter().any(|rule| {
            if !rule.guards.iter().any(|g| g.application_spine().0 == head) {
                return false;
            }
            let mut slots = vec![None; rule.arity];
            match_pattern(rule.output, goal, rule.arity, 0, &mut slots)
                && slots.iter().filter(|s| s.is_none()).count() == 1
        })
    {
        return pointwise::derive(problem, &rules, budget, rec);
    }
    let mut local = Local::new(problem.ctx, budget)?;
    for target in &rules {
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; target.arity];
        if !match_pattern(target.output, goal, target.arity, 0, &mut slots)
            || slots.iter().filter(|s| s.is_none()).count() != 1
        {
            continue;
        }
        for source in &rules {
            if target.index == source.index {
                continue;
            }
            for (pattern, arg) in source.output.application_spine().1.into_iter().zip(&args) {
                if !matches!(pattern, Term::App(..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut vars = vec![None; source.arity];
                if !local.matches(pattern, arg, &mut vars, MAX_DEPTH) {
                    continue;
                }
                let Some(xs) = vars.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let intermediate = instantiate_many(source.output, &xs);
                for guard in &target.guards {
                    let mut bindings = slots.clone();
                    if !complete(&local, guard, &intermediate, &mut bindings, MAX_DEPTH) {
                        continue;
                    }
                    let Some(ys) = bindings.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let mut trial = rec.clone();
                    let apply = || {
                        let p = trial.use_premise_in(problem.ctx, source.index).ok()?;
                        let proved = backchain::apply_with(
                            problem.ctx,
                            p,
                            source.arity + source.guards.len(),
                            xs.clone().into_iter(),
                            &mut trial,
                            |g, r| local.known(g, r),
                        )?;
                        let q = trial.use_premise_in(problem.ctx, target.index).ok()?;
                        backchain::apply_with(
                            problem.ctx,
                            q,
                            target.arity + target.guards.len(),
                            ys.into_iter(),
                            &mut trial,
                            |g, r| {
                                if local.compatible(&intermediate, g, MAX_DEPTH) {
                                    if g == &intermediate {
                                        return Some(proved.clone());
                                    }
                                    let eq = local.congruence(&intermediate, g, r)?;
                                    return r.prove_eq_mp(eq, proved.clone()).ok();
                                }
                                if let Some(pf) = local.known(g, r) {
                                    return Some(pf);
                                }
                                let mut trial = r.clone();
                                if let Some(pf) = finite::from_characterization(
                                    problem.ctx,
                                    g,
                                    budget,
                                    &mut trial,
                                ) {
                                    *r = trial;
                                    return Some(pf);
                                }
                                let input = problem.ctx.scoped_term(g).ok()?;
                                let inner = SolverProblem {
                                    goal: &input,
                                    ..*problem
                                };
                                match set_builders::run(&inner, budget, r) {
                                    EngineResult::Proved { proof, .. } => Some(proof),
                                    _ => None,
                                }
                            },
                        )
                    };
                    if let Some(pf) = apply() {
                        *rec = trial;
                        return Some(pf);
                    }
                    local.discard_cache();
                }
            }
        }
    }
    None
}

fn complete<G: Clone + Ord>(
    local: &Local<'_, G>,
    pattern: &Term<G>,
    actual: &Term<G>,
    slots: &mut [Option<Term<G>>],
    depth: usize,
) -> bool {
    if depth == 0 {
        return false;
    }
    match (pattern, actual) {
        (Term::Bound(i), _) if *i < slots.len() => {
            let k = slots.len() - 1 - *i;
            if let Some(x) = &slots[k] {
                return local.compatible(x, actual, MAX_DEPTH);
            }
            slots[k] = Some(actual.clone());
            true
        }
        (Term::App(f, x), Term::App(g, y)) => {
            complete(local, f, g, slots, depth - 1) && complete(local, x, y, slots, depth - 1)
        }
        _ => pattern == actual,
    }
}
