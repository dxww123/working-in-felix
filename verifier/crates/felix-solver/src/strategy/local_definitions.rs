//! Select the local definitions needed to expand an atomic hypothesis.
//! Indices are relative to the same binder context throughout. We close the
//! projected proof with implications, then apply it to the actual hypotheses.
use super::{
    shallow, BudgetTracker, ProofContext, ProofReconstructor, SolveStats, SolvedProof,
    SolverProblem,
};
use crate::engines::ho_reduce::term_has_ho;
use felix_core::{canonical_free_indices_with, CanonicalTerm as Term, CoreType};
use std::collections::{BTreeMap, BTreeSet};

/// An equation for a rigid variable or a pointwise characterization of it.
/// The latter is often usable without unfolding the higher-order definition.
pub(crate) fn defined<G>(mut t: &Term<G>) -> Option<usize> {
    let mut depth = 0;
    while let Term::Forall(CoreType::Set, b) = t {
        t = b;
        depth += 1;
    }
    let head = match t {
        Term::Eq(CoreType::Set, l, _) if depth == 0 => l,
        Term::Eq(CoreType::Prop, l, _) if depth > 0 => l,
        _ => return None,
    };
    let mut result = None;
    let mut cursor = head.as_ref();
    while let Term::App(f, x) = cursor {
        if let Term::Bound(i) = x.as_ref() {
            if *i >= depth && result.replace(i - depth).is_some() {
                return None;
            }
        }
        cursor = f;
    }
    if let Term::Bound(i) = cursor {
        if *i >= depth && result.replace(i - depth).is_some() {
            return None;
        }
    }
    result
}

/// In a proof by cases the goal and one local implication have the
/// same domain. Keep the case split, direct definitions of its branch
/// arguments, and type guards required by the cited rules.
fn cases<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    limit: &mut BudgetTracker,
    fixed: &BTreeSet<usize>,
    definitions: &BTreeMap<usize, Vec<usize>>,
) -> Option<Vec<usize>> {
    use Term::{Forall, Imp, Or};
    let Forall(CoreType::Set, body) = problem.goal.term() else {
        return None;
    };
    let Imp(domain, _) = body.as_ref() else {
        return None;
    };
    let hyps = problem.ctx.hypotheses();
    let (i,split)=hyps.iter().enumerate().find(|(_,h)|{
        matches!(h.term(),Forall(CoreType::Set,t) if matches!(t.as_ref(),Imp(g,b) if g==domain && matches!(b.as_ref(),Or(..))))
    })?;
    let mut keep = BTreeSet::from([i]);
    let vars = canonical_free_indices_with(
        &mut || limit.consume_work(1).then_some(()).ok_or(()),
        split.term(),
    )
    .ok()?;
    for v in vars.difference(fixed) {
        if let Some(indices) = definitions.get(v) {
            keep.extend(indices);
        }
    }
    let mut heads = BTreeSet::new();
    for premise in problem.premises {
        let mut t = premise.fact.term();
        while let Forall(_, b) | Imp(_, b) = t {
            if !limit.consume_work(1) {
                return None;
            }
            if let Imp(g, _) = t {
                heads.insert(g.application_spine().0);
            }
            t = b;
        }
    }
    for (j, h) in hyps.iter().enumerate() {
        if matches!(h.term(), Term::App(..)) && heads.contains(h.term().application_spine().0) {
            keep.insert(j);
        }
    }
    (keep.len() > 1 && keep.len() < hyps.len()).then(|| keep.into_iter().collect())
}

fn support<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    limit: &mut BudgetTracker,
) -> Option<Vec<usize>> {
    let ctx = problem.ctx;
    let hyps = ctx.hypotheses();
    let vars = |t: &Term<G>, limit: &mut BudgetTracker| {
        canonical_free_indices_with(&mut || limit.consume_work(1).then_some(()).ok_or(()), t).ok()
    };
    let fixed = vars(problem.goal.term(), limit)?;
    if fixed.is_empty() {
        return None;
    }
    let mut definitions = BTreeMap::<usize, Vec<usize>>::new();
    for (i, h) in hyps.iter().enumerate() {
        if !limit.consume_work(1) {
            return None;
        }
        if let Some(v) = defined(h.term()) {
            if !fixed.contains(&v) && !term_has_ho(ctx, h.term()) {
                definitions.entry(v).or_default().push(i);
            }
        }
    }
    if definitions.is_empty() {
        return None;
    }
    if let Some(keep) = cases(problem, limit, &fixed, &definitions) {
        return Some(keep);
    }
    for (i, h) in hyps.iter().enumerate() {
        if !matches!(h.term(), Term::App(..)) {
            continue;
        }
        let seeds = vars(h.term(), limit)?;
        if seeds.is_disjoint(&fixed) {
            continue;
        }
        let mut known = fixed.union(&seeds).copied().collect::<BTreeSet<_>>();
        let mut pending = Vec::from_iter(seeds);
        let mut keep = BTreeSet::from([i]);
        while let Some(v) = pending.pop() {
            let Some(indices) = definitions.get(&v) else {
                continue;
            };
            for &j in indices {
                if keep.insert(j) {
                    for v in vars(hyps[j].term(), limit)? {
                        if known.insert(v) {
                            pending.push(v);
                        }
                    }
                }
            }
        }
        // Retain relational guards linking a newly exposed parameter
        // to the goal, without pulling in a fresh variable or theorem.
        if keep.len() > 1 && matches!(problem.goal.term(), Term::App(..)) {
            for (j, fact) in hyps.iter().enumerate() {
                if !matches!(fact.term(), Term::App(..)) || keep.contains(&j) {
                    continue;
                }
                let used = vars(fact.term(), limit)?;
                if !used.is_disjoint(&fixed) && !used.is_subset(&fixed) && used.is_subset(&known) {
                    keep.insert(j);
                }
            }
        }
        if keep.len() > 1 && keep.len() < hyps.len() {
            return Some(keep.into_iter().collect());
        }
    }
    None
}

pub(crate) fn attempt<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    let ctx = problem.ctx;
    if ctx.hypotheses().len() < 3
        || budget.remaining_work() < 4096
        || term_has_ho(ctx, problem.goal.term())
    {
        return None;
    }
    let cap = (budget.remaining_work() / 16).min(2048);
    let mut scan = budget.with_work_cap(cap);
    let selection = support(problem, &mut scan);
    let spent = budget.settle(cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    let indices = selection?;
    let extra = restoration_nodes(&indices)?;
    let local = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        indices
            .iter()
            .map(|&i| ctx.hypotheses()[i].clone())
            .collect(),
    );
    let focused = SolverProblem {
        ctx: &local,
        ..problem.clone()
    };
    let nodes = max_nodes.checked_sub(extra)?;
    let solved = if matches!(problem.goal.term(), Term::Forall(..)) {
        let mut pass = super::Pass::select(&focused, true);
        pass.cap = budget.remaining_work() / 3;
        pass.try_proof(&focused, budget, nodes, totals).ok()?
    } else {
        shallow(&focused, budget, nodes, totals, 8192)?
    };
    restore(problem, &indices, solved, max_nodes, budget)
}

/// Each selected hypothesis costs one introduction, one use in the
/// original context and one elimination. Reserve these before searching.
pub(crate) fn restoration_nodes(indices: &[usize]) -> Option<usize> {
    indices.len().checked_mul(3)
}

/// Close the projected proof from newest to oldest, then specialize it
/// with the original local evidence. No import is created or renumbered.
pub(crate) fn restore<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    indices: &[usize],
    mut solved: SolvedProof<G>,
    max_nodes: usize,
    budget: &mut BudgetTracker,
) -> Option<SolvedProof<G>> {
    let ctx = problem.ctx;
    let extra = restoration_nodes(indices)?;
    if solved.stats.proof_nodes > max_nodes.checked_sub(extra)? {
        return None;
    }
    if solved.proof.statement() != problem.goal {
        budget.reject(crate::RejectionReason::GoalMismatch);
        return None;
    }
    let mut rec = ProofReconstructor::new(ctx, problem.premises, problem.import_base, extra);
    let abstract_and_apply =
        || {
            let mut pf = solved.proof;
            for &i in indices {
                let hyp = ctx.hypotheses().get(i).ok_or(
                    crate::reconstruct::ReconstructError::Rejected(crate::RejectionReason::Premise),
                )?;
                pf = rec.prove_imp_intro(hyp.clone(), pf)?;
            }
            for &i in indices.iter().rev() {
                let hyp = rec.use_hypothesis(i)?;
                pf = rec.prove_imp_elim(pf, hyp)?;
            }
            Ok::<_, crate::reconstruct::ReconstructError>(pf)
        };
    solved.proof = abstract_and_apply()
        .inspect_err(|error| {
            if let crate::IncompleteReason::Rejected(why) = error.reason() {
                budget.reject(why);
            }
        })
        .ok()?;
    solved.stats.proof_nodes = solved.stats.proof_nodes.checked_add(rec.proof_nodes())?;
    if let Err(reason) = crate::reconstruct::verify_proof_replay_limits(
        ctx,
        problem.premises,
        problem.import_base,
        &solved.used_premises,
        &solved.proof,
        solved.stats.proof_nodes,
    ) {
        if let crate::IncompleteReason::Rejected(why) = reason {
            budget.reject(why);
        }
        return None;
    }
    Some(solved)
}
