//! Goal-directed specialization of guarded universal statements.
//!
//! Match the entire residual conclusion *before* introducing more goal binders.
//! This keeps higher-order subformulas intact and avoids guessing arguments that
//! are determined by the conclusion. Only variables of the rule can be bound.

use super::{
    match_pattern, BudgetTracker, BuiltProof, CanonicalTerm, ProofContext, ProofReconstructor,
    SolverProblem,
};
use crate::engines::patterns::extract_conj;
use felix_core::CoreType;

mod contract;
mod fold;
pub(super) mod quantified;
pub(in crate::engines) use quantified::conjuncts;
#[cfg(test)]
mod regressions;
pub(super) mod witnesses;

const MAX_DEPTH: usize = 12;
const MAX_SPINE: usize = 32;
const MAX_WORK: usize = 128;

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work_used: &mut usize,
) -> Option<BuiltProof<G>> {
    if !matches!(
        problem.goal.term(),
        CanonicalTerm::Forall(..)
            | CanonicalTerm::Imp(..)
            | CanonicalTerm::App(..)
            | CanonicalTerm::Or(..)
    ) {
        return None;
    }
    // Charge extended discovery to the selected slice, even on a miss.
    // Reserve at least half of the ordinary pass for backward chaining.
    let available = budget.remaining_work();
    let ordinary_cap = MAX_WORK.min(available / 4);
    let probe_cap = ordinary_cap / 2;
    let mut probe = budget.with_work_cap(probe_cap);
    let first_contract = contract::first(problem, &mut probe);
    let cap = if first_contract.is_some() {
        1024.min(available / 2)
    } else if matches!(problem.goal.term(), CanonicalTerm::Or(..)) && problem.premises.len() > 256 {
        384.min(available / 4)
    } else {
        ordinary_cap
    };
    let mut slice = budget.with_work_cap(cap);
    let before = slice.remaining_work();
    slice.settle(probe_cap, &probe);
    let proof = if matches!(problem.goal.term(), CanonicalTerm::Or(..)) {
        fold::prove(problem, &mut slice, rec)
    } else if matches!(problem.goal.term(), CanonicalTerm::App(..)) {
        quantified::applied(problem, &mut slice, rec)
    } else {
        let mut trial = rec.clone();
        let specialized = first_contract
            .and_then(|first| contract::apply(problem, first, &mut slice, &mut trial));
        let result = specialized.or_else(|| {
            prove_scoped(
                problem.ctx,
                problem.goal.term(),
                &mut slice,
                &mut trial,
                MAX_DEPTH,
                !problem.premises.is_empty(),
            )
        });
        if result.is_some() {
            *rec = trial;
        }
        result
    };
    let used = budget.settle(before, &slice);
    *work_used += used;
    proof
}

pub(in crate::engines) fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    prove_scoped(ctx, goal, budget, rec, depth, true)
}

fn prove_scoped<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
    use_premises: bool,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Some(ix) = ctx.hypotheses().iter().position(|h| h.term() == goal) {
        return rec.use_hypothesis_in(ctx, ix).ok();
    }
    if use_premises {
        if let Some(ix) = rec.premises().iter().position(|p| p.fact.term() == goal) {
            return rec.use_premise_in(ctx, ix).ok();
        }
        if let Some(ix) = rec
            .premises()
            .iter()
            .position(|p| contains_conjunct(p.fact.term(), goal, MAX_DEPTH))
        {
            let proof = rec.use_premise_in(ctx, ix).ok()?;
            return project(ctx, proof, goal, rec);
        }
    }
    if let Some((classical, a, b)) = extract_conj(goal) {
        let left = prove_scoped(ctx, a, budget, rec, depth - 1, use_premises)?;
        let right = prove_scoped(ctx, b, budget, rec, depth - 1, use_premises)?;
        return if !classical {
            rec.prove_and_intro(left, right).ok()
        } else {
            rec.prove_classical_and_intro_in(ctx, left, right).ok()
        };
    }
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if contains_conjunct(h.term(), goal, MAX_DEPTH) {
            let pf = rec.use_hypothesis_in(ctx, ix).ok()?;
            return project(ctx, pf, goal, rec);
        }
    }

    let prem_slice = if use_premises { rec.premises() } else { &[] };
    let rules = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(ix, h)| (true, ix, h.term()))
        .chain(
            prem_slice
                .iter()
                .enumerate()
                .map(|(ix, p)| (false, ix, p.fact.term())),
        );
    for (local, ix, rule) in rules {
        if !matches!(rule, Forall(..) | Imp(..)) {
            continue;
        }
        let mut tail = rule;
        let mut types = Vec::new();
        for steps in 1..=MAX_SPINE {
            match tail {
                Forall(ty, body) => {
                    types.push(ty);
                    tail = body;
                }
                Imp(_, body) => tail = body,
                _ => break,
            }
            // A rule may return a conjunction of elimination laws. Match
            // one output, then project it only after proving all inputs.
            let project_output =
                matches!(goal, Forall(..) | Exists(..)) && extract_conj(tail).is_some();
            if !project_output && std::mem::discriminant(tail) != std::mem::discriminant(goal) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; types.len()];
            if project_output {
                let Some(parts) = quantified::conjuncts(tail) else {
                    continue;
                };
                if !parts.into_iter().any(|t| {
                    slots.fill(None);
                    budget.consume_work(1) && match_pattern(t, goal, types.len(), 0, &mut slots)
                }) {
                    continue;
                }
            } else if !match_pattern(tail, goal, types.len(), 0, &mut slots)
                && !quantified::match_exists(tail, goal, &mut slots, budget)
            {
                // For an equational conclusion, one side may already determine
                // all arguments. Leave discrepancies on the other side to CC.
                let (Eq(_, l, r), Eq(_, a, b)) = (tail, goal) else {
                    continue;
                };
                if ![(l, a), (r, b)].iter().any(|(p, t)| {
                    slots.fill(None);
                    matches!(p.as_ref(), App(..))
                        && match_pattern(p, t, types.len(), 0, &mut slots)
                        && slots.iter().all(Option::is_some)
                }) {
                    continue;
                }
            }
            if matches!(goal, Exists(..)) && slots.iter().filter(|s| s.is_none()).count() > 1 {
                quantified::bind_inputs(ctx, rule, &mut slots, budget)?;
            }
            let substitutions = complete_slots(ctx, slots, &types);
            for args in substitutions {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut trial = rec.clone();
                let source = if local {
                    trial.use_hypothesis_in(ctx, ix)
                } else {
                    trial.use_premise_in(ctx, ix)
                };
                if let Ok(source) = source {
                    if let Some(pf) = apply_with(
                        ctx,
                        source,
                        steps,
                        args.into_iter(),
                        &mut trial,
                        |a, r| prove_scoped(ctx, a, budget, r, depth - 1, use_premises),
                    ) {
                        if pf.statement().term() == goal {
                            *rec = trial;
                            return Some(pf);
                        }
                        let result = if project_output {
                            project(ctx, pf, goal, &mut trial)
                        } else if matches!(goal, Exists(..)) {
                            quantified::regroup(ctx, pf, goal, budget, &mut trial, MAX_SPINE)
                        } else {
                            close_equality(ctx, goal, pf, budget, &mut trial)
                        };
                        if let Some(proof) = result {
                            *rec = trial;
                            return Some(proof);
                        }
                    }
                }
            }
        }
    }
    match goal {
        Forall(ty, body) => {
            let ext = ctx.extend_binder(ty.clone());
            let pf = prove_scoped(&ext, body, budget, rec, depth - 1, use_premises)?;
            rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
        }
        Imp(a, b) => {
            let a = ctx.scoped_term(a).ok()?;
            let ext = ctx.extend_hypothesis(a.clone());
            let pf = prove_scoped(&ext, b, budget, rec, depth - 1, use_premises)?;
            rec.prove_imp_intro(a, pf).ok()
        }
        _ => None,
    }
}

fn close_equality<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    rule: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let statement = rule.statement().clone();
    let ext = ctx.extend_hypothesis(statement.clone());
    let goal = ext.scoped_term(goal).ok()?;
    let super::EngineResult::Proved { proof, .. } =
        super::congruence::solve_local_hyps_only(&ext, &goal, ext.hypotheses().len(), budget, rec)
    else {
        return None;
    };
    let imp = rec.prove_imp_intro(statement, proof).ok()?;
    rec.prove_imp_elim(imp, rule).ok()
}

/// A guard can mention a domain variable absent from the conclusion. Try
/// witnessed ground values for a single such variable, without taking a
/// Cartesian product across several unresolved types.
fn complete_slots<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    slots: Vec<Option<CanonicalTerm<G>>>,
    types: &[&CoreType],
) -> Vec<Vec<CanonicalTerm<G>>> {
    let Some(index) = slots.iter().position(Option::is_none) else {
        return vec![slots.into_iter().flatten().collect()];
    };
    if slots[index + 1..].iter().any(Option::is_none) {
        return Vec::new();
    }
    // A single unconstrained set argument may be fixed by a local guard.
    // Enumerate only the most recent rigid variables, never products of slots.
    if types.iter().all(|ty| matches!(ty, CoreType::Set)) {
        return ctx
            .types()
            .iter()
            .enumerate()
            .filter(|(_, ty)| matches!(ty, CoreType::Set))
            .take(8)
            .map(|(i, _)| {
                let mut args = slots.clone();
                args[index] = Some(CanonicalTerm::Bound(i));
                args.into_iter().flatten().collect()
            })
            .collect();
    }
    if !types.iter().any(|ty| matches!(ty, CoreType::Arrow(..))) {
        return Vec::new();
    }
    let mut terms = std::collections::BTreeMap::new();
    let roots: Vec<_> = ctx.hypotheses().iter().rev().map(|h| h.term()).collect();
    super::collect_ground_terms(ctx, &roots, &mut terms, &mut 0);
    terms
        .remove(types[index])
        .into_iter()
        .flatten()
        .take(16)
        .map(|value| {
            let mut args = slots.clone();
            args[index] = Some(value);
            args.into_iter().flatten().collect()
        })
        .collect()
}

pub(super) fn contains_conjunct<G: Eq>(
    term: &CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
    depth: usize,
) -> bool {
    depth > 0
        && extract_conj(term).is_some_and(|(_, a, b)| {
            a == goal
                || b == goal
                || contains_conjunct(a, goal, depth - 1)
                || contains_conjunct(b, goal, depth - 1)
        })
}

pub(in crate::engines) fn project<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut pf: BuiltProof<G>,
    goal: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for _ in 0..MAX_DEPTH {
        let (classical, a, b) = extract_conj(pf.statement().term())?;
        let left = a == goal || contains_conjunct(a, goal, MAX_DEPTH);
        pf = match (classical, left) {
            (false, true) => rec.prove_and_left(pf).ok()?,
            (false, false) => rec.prove_and_right(pf).ok()?,
            (true, true) => rec
                .prove_classical_and_left_in(ctx, ctx.scoped_term(a).ok()?, b, pf.clone())
                .ok()?,
            (true, false) => rec
                .prove_classical_and_right_in(ctx, a, ctx.scoped_term(b).ok()?, pf.clone())
                .ok()?,
        };
        if pf.statement().term() == goal {
            return Some(pf);
        }
    }
    None
}

pub(super) fn apply<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    proof: BuiltProof<G>,
    steps: usize,
    args: impl Iterator<Item = CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    apply_with(ctx, proof, steps, args, rec, |a, rec| {
        prove(ctx, a, budget, rec, depth)
    })
}

pub(in crate::engines) fn apply_with<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut proof: BuiltProof<G>,
    steps: usize,
    mut args: impl Iterator<Item = CanonicalTerm<G>>,
    rec: &mut ProofReconstructor<'a, G>,
    mut guard: impl FnMut(&CanonicalTerm<G>, &mut ProofReconstructor<'a, G>) -> Option<BuiltProof<G>>,
) -> Option<BuiltProof<G>> {
    for _ in 0..steps {
        proof = match proof.statement().term() {
            CanonicalTerm::Forall(ty, _) => {
                let arg = ctx.scoped_term(&args.next()?).ok()?;
                if arg.core_type() != ty {
                    return None;
                }
                rec.prove_forall_elim(proof, arg).ok()?
            }
            CanonicalTerm::Imp(a, _) => {
                let guard = guard(a, rec)?;
                if guard.statement().term() != a.as_ref() {
                    return None;
                }
                rec.prove_imp_elim(proof, guard).ok()?
            }
            _ => return None,
        };
    }
    Some(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SolverBudget, SolverTaskMode};
    use felix_core::{checked_foundation, CoreType, GlobalTyping, ScopedCheckedCore};
    use felix_kernel::replay_derivation;

    #[test]
    fn interleaved_guards_keep_ambient_variables_rigid() {
        use CanonicalTerm::{Bound, Global};
        use CoreType::{Prop, Set};
        type T = CanonicalTerm<u32>;
        let gt = GlobalTyping::from_lookup(|id| match id {
            0 | 1 => Some(CoreType::arrow(Set, Prop)),
            2 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
            _ => None,
        });
        let p = |x| T::app(Global(0), x);
        let q = |x| T::app(Global(1), x);
        let rel = |x, y| T::app(T::app(Global(2), x), y);
        // ∀x. P x → ∀y. Q y → R x y
        let rule = T::forall(
            Set,
            T::imp(
                p(Bound(0)),
                T::forall(Set, T::imp(q(Bound(0)), rel(Bound(1), Bound(0)))),
            ),
        );
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let ctx = root.extend_hypothesis(root.scoped_term(&rule).unwrap());
        // ∀y x. Q y → P x → R x y. Swapping R's arguments must fail.
        let target = |tail| {
            ctx.scoped_term(&T::forall(
                Set,
                T::forall(Set, T::imp(q(Bound(1)), T::imp(p(Bound(0)), tail))),
            ))
            .unwrap()
        };
        let run = |goal: &ScopedCheckedCore<u32>, cap| {
            let problem = SolverProblem {
                ctx: &ctx,
                goal,
                premises: &[],
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut rec = ProofReconstructor::new(&ctx, &[], 0, cap);
            let mut budget = BudgetTracker::new(SolverBudget::default());
            let mut work = 0;
            let result = try_prove(&problem, &mut budget, &mut rec, &mut work);
            assert_eq!(
                work,
                SolverBudget::default().max_work - budget.remaining_work()
            );
            if result.is_none() {
                assert_eq!(rec.proof_nodes(), 0);
            }
            result
        };
        let goal = target(rel(Bound(0), Bound(1)));
        let pf = run(&goal, 32).unwrap();
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .unwrap();
        assert_eq!(replayed.term(), goal.term());
        assert!(run(&goal, 2).is_none());
        assert!(run(&target(rel(Bound(1), Bound(0))), 32).is_none());
    }

    #[test]
    fn apply_with_rejects_mismatched_forall_argument_type_without_kernel_rejection() {
        use CanonicalTerm::{Bound, Global};
        use CoreType::{Prop, Set};
        let gt = GlobalTyping::from_lookup(|id| match id {
            0 => Some(Set),
            1 => Some(CoreType::arrow(CoreType::arrow(Set, Prop), Prop)),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let pred_ty = CoreType::arrow(Set, Prop);
        let rule = CanonicalTerm::forall(pred_ty, CanonicalTerm::app(Global(1), Bound(0)));
        let ctx = root.extend_hypothesis(root.scoped_term(&rule).unwrap());
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 64);
        let hyp = rec.use_hypothesis(0).unwrap();
        // Passing a `Set` argument to a `Set -> Prop` quantifier must return `None`
        // without poisoning `rec.rejection()`.
        let result = apply_with(&ctx, hyp, 1, std::iter::once(Global(0)), &mut rec, |_, _| {
            None
        });
        assert!(result.is_none());
        assert!(rec.rejection().is_none());
    }
}
