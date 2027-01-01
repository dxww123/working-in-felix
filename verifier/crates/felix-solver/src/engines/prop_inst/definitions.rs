//! Expose universal elimination rules nested inside predicate definitions.
//! The fact pool records origins only. Materialize a rule once it actually
//! closes the goal, so irrelevant definitions never enlarge the certificate.

use super::*;
use crate::engines::patterns::extract_conj;

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let mut slice = budget.with_work_cap(1792.min(budget.remaining_work() / 8 * 7));
    let before = slice.remaining_work();
    let result = derive(problem, &mut slice, rec)
        .or_else(|| backchain::witnesses::local(problem, &mut slice, rec))
        .or_else(|| {
            let mut trial = rec.clone();
            let proof =
                backchain::prove(problem.ctx, problem.goal.term(), &mut slice, &mut trial, 12)?;
            *rec = trial;
            Some(proof)
        });
    let used = budget.settle(before, &slice);
    *work += used;
    result
}

fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let mut pool = FactPool::new();
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        pool.insert(h.term().clone(), FactOrigin::Hyp(ix))?;
    }
    let mut defs = BTreeMap::new();
    for (ix, p) in problem.premises.iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        let (vars, body) = strip_foralls(p.fact.term());
        if let CanonicalTerm::Eq(CoreType::Prop, head, rhs) = body {
            if !vars.is_empty()
                && vars.len() <= 16
                && matches!(head.as_ref(), CanonicalTerm::App(..))
                && (matches!(
                    rhs.as_ref(),
                    CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..)
                ) || extract_conj(rhs).is_some())
            {
                let rule = pool.insert(p.fact.term().clone(), FactOrigin::Premise(ix))?;
                defs.entry(head.application_spine().0)
                    .or_insert_with(Vec::new)
                    .push((vars.len(), head, body, rule));
            }
        }
    }
    if defs.is_empty() {
        return None;
    }
    let mut id = 0;
    while id < pool.facts.len() && budget.consume_work(1) {
        let term = pool.facts[id].term.clone();
        if let Some((classical, a, b)) = extract_conj(&term) {
            let (left, right) = if classical {
                (
                    FactOrigin::ImpFalsumAndLeft(id),
                    FactOrigin::ImpFalsumAndRight(id),
                )
            } else {
                (FactOrigin::AndLeft(id), FactOrigin::AndRight(id))
            };
            pool.insert(a.clone(), left)?;
            pool.insert(b.clone(), right)?;
        } else if matches!(term, CanonicalTerm::App(..)) {
            for &(count, head, body, rule) in
                defs.get(term.application_spine().0).into_iter().flatten()
            {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; count];
                if !match_pattern(head, &term, count, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let instance = instantiate_many(body, &args);
                let CanonicalTerm::Eq(_, _, rhs) = &instance else {
                    continue;
                };
                if pool.find(rhs).is_some() || prop_term_size_bounded(rhs, 512) > 512 {
                    continue;
                }
                let rhs = rhs.as_ref().clone();
                let eq = pool.insert(instance, FactOrigin::ForallElim(rule, args))?;
                pool.insert(rhs, FactOrigin::IffMp(eq, id))?;
            }
        } else if matches!(term, CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..))
            && !matches!(pool.facts[id].origin, FactOrigin::Premise(_))
        {
            let mut tail = &term;
            while let CanonicalTerm::Forall(_, b) | CanonicalTerm::Imp(_, b) = tail {
                tail = b;
            }
            if matches!(tail, CanonicalTerm::Exists(..)) {
                let extra = ctx.scoped_term(&term).ok()?;
                let ext = ctx.extend_hypothesis(extra.clone());
                let mut trial = rec.clone();
                let derived = if matches!(term, CanonicalTerm::Exists(..)) {
                    let source = trial.use_hypothesis_in(&ext, 0).ok()?;
                    backchain::quantified::regroup(
                        &ext,
                        source,
                        problem.goal.term(),
                        budget,
                        &mut trial,
                        12,
                    )
                } else {
                    pointwise_witnesses(&ext, problem.goal.term(), budget, &mut trial).or_else(
                        || backchain::prove(&ext, problem.goal.term(), budget, &mut trial, 8),
                    )
                };
                // Materialization records import slots in the pool. Only
                // perform it once the speculative proof has succeeded.
                if let Some(pf) = derived {
                    let intro = trial.prove_imp_intro(extra, pf).ok()?;
                    let premise = pool.materialize(id, ctx, &mut trial).ok()?;
                    let proof = trial.prove_imp_elim(intro, premise).ok()?;
                    *rec = trial;
                    return Some(proof);
                }
            }
        }
        id += 1;
    }
    None
}

/// A definition may place a universal input before a sequence of
/// existential outputs. Specialize only at an input with a proved guard.
fn pointwise_witnesses<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
    use CanonicalTerm::*;
    if !matches!(goal,Exists(_,b) if matches!(b.as_ref(),Exists(..))) {
        return None;
    }
    let Forall(CoreType::Set, b) = ctx.hypotheses().first()?.term() else {
        return None;
    };
    let Imp(guard, result) = b.as_ref() else {
        return None;
    };
    if matches!(result.as_ref(), Forall(..)) {
        let source = rec.use_hypothesis_in(ctx, 0).ok()?;
        return nested::select(ctx, source, goal, budget, rec, 8);
    }
    if !matches!(result.as_ref(), Exists(..)) {
        return None;
    }
    for (i, h) in ctx.hypotheses().iter().enumerate().skip(1) {
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = [None];
        if !match_pattern(guard, h.term(), 1, 0, &mut slots) {
            continue;
        }
        let Some(value) = slots[0].take() else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = trial.use_hypothesis_in(ctx, 0).ok()?;
        let instance = trial
            .prove_forall_elim(rule, ctx.scoped_term(&value).ok()?)
            .ok()?;
        let fact = trial.use_hypothesis_in(ctx, i).ok()?;
        let mut output = trial.prove_imp_elim(instance, fact).ok()?;
        // Reduce constructor expressions to local names before opening
        // the witnesses. Replacements cross binders capture-avoidantly.
        for _ in 0..8 {
            let mut changed = false;
            for (j, def) in ctx.hypotheses().iter().enumerate() {
                let Eq(CoreType::Set, name, rhs) = def.term() else {
                    continue;
                };
                if !matches!(name.as_ref(), Bound(_)) || !matches!(rhs.as_ref(), App(..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let src = output.statement().term();
                let (next, found) = replace_subterm(src, rhs, name, 0);
                if !found {
                    continue;
                }
                let predicate = build_leibniz_pred(src, rhs)?;
                let eq = trial.use_hypothesis_in(ctx, j).ok()?;
                let rev = trial.prove_symm_in(ctx, eq).ok()?;
                output = trial
                    .prove_subst_eq_in(ctx, output, rev, &predicate, &next)
                    .ok()?;
                changed = true;
            }
            if !changed {
                break;
            }
        }
        if let Some(pf) = backchain::quantified::regroup(ctx, output, goal, budget, &mut trial, 16)
        {
            *rec = trial;
            return Some(pf);
        }
    }
    None
}

mod nested;
