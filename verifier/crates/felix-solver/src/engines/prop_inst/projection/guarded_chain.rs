//! A directed chain of local comparisons can specialize a guarded rule
//! R(x,y), S(y,z) -> S(x,z). Only rules supplied by the problem authorize
//! composition. Every comparison, equality transport and side condition
//! is reconstructed under the same context as the goal.
use super::*;

const MAX_LINKS: usize = 6;

fn binary<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let Term::App(left, y) = t else { return None };
    let Term::App(head, x) = left.as_ref() else {
        return None;
    };
    matches!(head.as_ref(), Term::Global(_)).then_some((head, x, y))
}

struct Rule<'a, G> {
    index: usize,
    steps: usize,
    left: &'a Term<G>,
    right: &'a Term<G>,
}

impl<'a, G: Eq> Rule<'a, G> {
    fn parse(index: usize, mut t: &'a Term<G>) -> Option<Self> {
        for _ in 0..3 {
            let Term::Forall(CoreType::Set, body) = t else {
                return None;
            };
            t = body;
        }
        let (mut p, mut q) = (None, None);
        let mut steps = 3;
        while let Term::Imp(condition, rest) = t {
            if steps >= MAX_DEPTH {
                return None;
            }
            steps += 1;
            p = q;
            q = Some(condition.as_ref());
            t = rest;
        }
        use Term::Bound;
        let (left, Bound(2), Bound(1)) = binary(p?)? else {
            return None;
        };
        let (right, Bound(1), Bound(0)) = binary(q?)? else {
            return None;
        };
        let (out, Bound(2), Bound(0)) = binary(t)? else {
            return None;
        };
        (out == right).then_some(Self {
            index,
            steps,
            left,
            right,
        })
    }
}

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let goal = problem.goal.term();
    let first = match goal {
        Term::And(a, _) => a.as_ref(),
        _ => goal,
    };
    let (head, _, _) = binary(first)?;
    let law = problem
        .premises
        .iter()
        .take(MAX_RULES)
        .enumerate()
        .filter_map(|(i, p)| Rule::parse(i, p.fact.term()))
        .find(|law| law.right == head)?;
    attempt(budget, rec, work, |budget, rec| {
        let mut local = Local::projected(problem.ctx, budget)?;
        if let Term::And(a, b) = goal {
            let l = law.derive(&mut local, a, budget, rec, MAX_LINKS)?;
            let r = law.derive(&mut local, b, budget, rec, MAX_LINKS)?;
            rec.prove_and_intro(l, r).ok()
        } else {
            law.derive(&mut local, goal, budget, rec, MAX_LINKS)
        }
    })
}

impl<G: Clone + Ord> Rule<'_, G> {
    fn derive(
        &self,
        local: &mut Local<'_, G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = local.known(goal, rec) {
            return Some(pf);
        }
        let (head, x, z) = binary(goal)?;
        if self.right != head {
            return None;
        }
        let ctx = local.ctx;
        for hyp in ctx.hypotheses() {
            if !budget.consume_work(1) {
                return None;
            }
            let Some(parts) = backchain::conjuncts(hyp.term()) else {
                continue;
            };
            for part in parts {
                let Some((rel, start, y)) = binary(part) else {
                    continue;
                };
                if rel != self.left || start != x || y == x || y == z {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let right = Term::app(Term::app(head.clone(), y.clone()), z.clone());
                let mut trial = rec.clone();
                let Some(link) = self.derive(local, &right, budget, &mut trial, depth - 1) else {
                    local.discard_cache();
                    continue;
                };
                let rule = trial.use_premise_in(ctx, self.index).ok()?;
                let args = [x.clone(), y.clone(), z.clone()];
                let proof = backchain::apply_with(
                    ctx,
                    rule,
                    self.steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| {
                        if g == &right {
                            return Some(link.clone());
                        }
                        local.input(g, budget, r, MAX_DEPTH)
                    },
                );
                if let Some(pf) = proof {
                    *rec = trial;
                    return Some(pf);
                }
                local.discard_cache();
            }
        }
        None
    }
}
