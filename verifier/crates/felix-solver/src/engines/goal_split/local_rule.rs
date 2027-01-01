//! Specialize a local Horn rule before clausifying its conclusion. Matching
//! the goal often leaves the source object undetermined. Match an atomic
//! conjunct of the guard against a local fact to recover that object. Even
//! the matched guard must subsequently be proved in the original context.

use super::*;
use crate::engines::prop_inst::{backchain, match_pattern};
use CanonicalTerm as Term;

const MAX_ARITY: usize = 8;
const MAX_CANDIDATES: usize = 8;
const MAX_ATOMS: usize = 64;

fn conjuncts<G: Clone>(t: &Term<G>, out: &mut Vec<Term<G>>) {
    let mut stack = vec![t];
    while let Some(next) = stack.pop() {
        if stack.len() + out.len() >= MAX_ATOMS {
            break;
        }
        if let Some((_, a, b)) = extract_conj(next) {
            stack.push(b);
            stack.push(a);
        } else {
            out.push(next.clone());
        }
    }
}

struct Instance<G> {
    rule: Term<G>,
    args: Vec<Term<G>>,
}

fn candidates<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
) -> Vec<Instance<G>> {
    let mut terms = Vec::new();
    for h in ctx.hypotheses().iter().take(MAX_ATOMS) {
        conjuncts(h.term(), &mut terms);
    }
    let mut out = Vec::new();
    for rule in &terms {
        let mut t = rule;
        let mut arity = 0;
        while let Term::Forall(_, body) = t {
            arity += 1;
            t = body;
        }
        let Term::Imp(guard, conclusion) = t else {
            continue;
        };
        if arity == 0 || arity > MAX_ARITY || extract_conj(guard).is_none() {
            continue;
        }
        let mut slots = vec![None; arity];
        if !match_pattern(conclusion, goal, arity, 0, &mut slots)
            || slots.iter().all(Option::is_some)
        {
            continue;
        }
        let mut guards = Vec::new();
        conjuncts(guard, &mut guards);
        let mut seen = BTreeSet::new();
        for pattern in guards.iter().filter(|p| matches!(p, Term::App(..))) {
            for known in terms.iter().filter(|p| matches!(p, Term::App(..))) {
                if !budget.consume_work(1) {
                    return out;
                }
                let mut bindings = slots.clone();
                if !match_pattern(pattern, known, arity, 0, &mut bindings) {
                    continue;
                }
                let Some(args) = bindings.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                if seen.insert(args.clone()) {
                    out.push(Instance {
                        rule: rule.clone(),
                        args,
                    });
                    if out.len() >= MAX_CANDIDATES {
                        return out;
                    }
                }
            }
        }
    }
    out
}

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn solve_atom(
        &self,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        if !budget.is_tier2()
            || self.depth >= TIER2_SPLIT_DEPTH - 1
            || budget.remaining_work() < 1024
        {
            return self.unfold_predicate(budget, rec);
        }
        let cap = (budget.remaining_work() / 3).min(16384);
        let mut slice = budget.with_work_cap(cap);
        let mut generated = 0;
        for instance in candidates(&self.work_ctx, self.work_goal.term(), &mut slice) {
            let mut trial = rec.clone();
            if let Some(proof) = self.apply_local(instance, &mut slice, &mut trial, &mut generated)
            {
                let used = budget.settle(cap, &slice);
                *rec = trial;
                return EngineResult::Proved {
                    proof,
                    work_used: used,
                    clauses_generated: generated,
                };
            }
        }
        let used = budget.settle(cap, &slice);
        if let Some(reason) = budget.rejection().or_else(|| rec.rejection()) {
            return EngineResult::Incomplete {
                reason,
                work_used: used,
                clauses_generated: generated,
            };
        }
        self.unfold_predicate(budget, rec)
            .with_prior(used, generated)
    }

    fn apply_local(
        &self,
        instance: Instance<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        generated: &mut usize,
    ) -> Option<BuiltProof<G>> {
        let ctx = &self.work_ctx;
        let mut rule = backchain::prove(ctx, &instance.rule, budget, rec, 8)?;
        for arg in instance.args {
            rule = rec
                .prove_forall_elim(rule, ctx.scoped_term(&arg).ok()?)
                .ok()?;
        }
        let Term::Imp(guard, goal) = rule.statement().term() else {
            return None;
        };
        if goal.as_ref() != self.work_goal.term() {
            return None;
        }
        let premise = self.prove_guard(guard, budget, rec, generated, MAX_ARITY)?;
        rec.prove_imp_elim(rule, premise).ok()
    }

    fn prove_guard(
        &self,
        guard: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        generated: &mut usize,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        let ctx = &self.work_ctx;
        if let Some((classic, a, b)) = extract_conj(guard) {
            let left = self.prove_guard(a, budget, rec, generated, depth - 1)?;
            let right = self.prove_guard(b, budget, rec, generated, depth - 1)?;
            return if classic {
                rec.prove_classical_and_intro_in(ctx, left, right).ok()
            } else {
                rec.prove_and_intro(left, right).ok()
            };
        }
        let mut trial = rec.clone();
        if let Some(proof) = backchain::prove(ctx, guard, budget, &mut trial, 6) {
            *rec = trial;
            return Some(proof);
        }
        // Allow one structural unfolding. Guard search cannot itself enter
        // this tactic because it starts one level short of the tier-2 limit.
        let goal = ctx.scoped_term(guard).ok()?;
        let before = budget.remaining_work();
        let outcome = budget.run_capped(before, |child| {
            solve_decomposed(
                ctx,
                &goal,
                self.root_problem,
                TIER2_SPLIT_DEPTH - 1,
                self.goal_unfolds,
                &self.unpacked_ex_hyps,
                &self.unfolded_hyps,
                child,
                rec,
            )
        });
        let (proof, used, clauses) = match outcome {
            EngineResult::Proved {
                proof,
                work_used,
                clauses_generated,
            } => (Some(proof), work_used, clauses_generated),
            EngineResult::Incomplete {
                work_used,
                clauses_generated,
                ..
            } => (None, work_used, clauses_generated),
        };
        *generated = generated.saturating_add(clauses);
        (used <= before).then_some(proof)?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SolverBudget, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;
    #[test]
    fn local_rule_requires_every_guard_after_joining_on_one_witness() {
        use CoreType::{Prop, Set};
        use Term::{And, Bound, Global};
        type T = Term<u32>;
        let ty = GlobalTyping::from_lookup(|x: &u32| match x {
            0 | 1 => Some(CoreType::arrow(Set, Prop)),
            2 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
            _ => Some(Set),
        });
        let base = ProofContext::root(checked_foundation().unwrap(), ty).extend_binder(Set);
        let edge = |x, y| T::app(T::app(Global(2), x), y);
        let p = |x| T::app(Global(0), x);
        let q = |x| T::app(Global(1), x);
        let rule = T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    And(p(Bound(1)).into(), edge(Bound(1), Bound(0)).into()),
                    q(Bound(0)),
                ),
            ),
        );
        let bundled = And(rule.into(), p(Global(4)).into());
        let fact = base.scoped_term(&bundled).unwrap();
        let base = base.extend_hypothesis(fact);
        let target = base.scoped_term(&q(Bound(0))).unwrap();
        let run = |ctx: &ProofContext<u32>| {
            let problem = SolverProblem {
                ctx,
                goal: &target,
                premises: &[],
                import_base: 0,
                task_mode: SolverTaskMode::Theorem,
            };
            let branch = Branch {
                root_problem: &problem,
                root_ctx_addr: std::ptr::from_ref(ctx) as usize,
                depth: 1,
                goal_unfolds: 0,
                max_goal_unfolds: 4,
                work_ctx: ctx.clone(),
                work_goal: target.clone(),
                unpacked_ex_hyps: BTreeSet::new(),
                unfolded_hyps: BTreeSet::new(),
                skip_direct: false,
                skip_front: false,
            };
            let rec = ProofReconstructor::new(ctx, &[], 0, 256);
            let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
            let before = budget.remaining_work();
            let mut generated = 0;
            let proof = candidates(ctx, target.term(), &mut budget)
                .into_iter()
                .find_map(|instance| {
                    branch.apply_local(instance, &mut budget, &mut rec.clone(), &mut generated)
                });
            assert!(budget.remaining_work() < before);
            proof.map(|proof| {
                replay_derivation(
                    ctx.foundation(),
                    ctx.global_typing(),
                    &[],
                    ctx.types(),
                    ctx.hypotheses(),
                    proof.derivation(),
                )
                .unwrap()
            })
        };
        let unrelated =
            base.extend_hypothesis(base.scoped_term(&edge(Global(5), Bound(0))).unwrap());
        assert!(run(&unrelated).is_none());
        let complete =
            base.extend_hypothesis(base.scoped_term(&edge(Global(4), Bound(0))).unwrap());
        assert_eq!(run(&complete).unwrap(), target);
    }
}
