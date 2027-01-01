//! Fill a conjunction from local projections under a small existential
//! prefix. Solve at most one remaining atom with a projected context, then
//! discharge every temporary assumption with its original derivation.
use super::*;
use crate::engines::{goal_split, EngineResult};
use felix_core::instantiate_canonical;
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

type Facts<G> = BTreeMap<CanonicalTerm<G>, usize>;

pub(in crate::engines::prop_inst) fn local<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    let mut pattern = problem.goal.term();
    let mut n = 0;
    while let Exists(CoreType::Set, body) = pattern {
        n += 1;
        if n > 6 {
            return None;
        }
        pattern = body;
    }
    if n == 0 || !matches!(pattern, And(..)) {
        return None;
    }
    let atoms = quantified::conjuncts(pattern)?;
    if atoms.len() <= n {
        return None;
    }
    let ctx = problem.ctx;
    let mut facts = Facts::new();
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !budget.consume_work(1) || facts.len() > 96 {
            return None;
        }
        if let Some(parts) = quantified::conjuncts(h.term()) {
            for fact in parts {
                if matches!(fact, App(..) | Eq(..)) {
                    facts.entry(fact.clone()).or_insert(i);
                }
            }
        }
    }
    let mut index = quantified::AtomIndex::new();
    for fact in facts.keys() {
        index.insert(fact, budget)?;
    }
    let mut slots = vec![None; n];
    let mut missing = 0;
    for pat in atoms {
        if index.matching(pat, &mut slots, budget).is_none() {
            missing += 1;
            if missing > 1 {
                return None;
            }
        }
    }
    let witnesses = slots.into_iter().collect::<Option<Vec<_>>>()?;
    let mut trial = rec.clone();
    let pf = introduce(
        ctx,
        problem.goal.term(),
        &witnesses,
        &facts,
        budget,
        &mut trial,
    )?;
    *rec = trial;
    Some(pf)
}

fn introduce<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    witnesses: &[CanonicalTerm<G>],
    facts: &Facts<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Some((arg, rest)) = witnesses.split_first() else {
        return rebuild(ctx, goal, facts, budget, rec);
    };
    let CanonicalTerm::Exists(ty, body) = goal else {
        return None;
    };
    let inner = introduce(
        ctx,
        &instantiate_canonical(arg, body),
        rest,
        facts,
        budget,
        rec,
    )?;
    let child = ctx.extend_binder(ty.clone());
    rec.prove_exists_intro_in(
        ctx,
        ctx.scoped_term(arg).ok()?,
        child.scoped_term(body).ok()?,
        inner,
    )
    .ok()
}

/// Source and target use the same witnesses. For a changed conjunct, use
/// the source-only conjunct as a proved premise. No witness is guessed here.
pub(super) fn repack<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    opened: usize,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if opened == 0 {
        return None;
    }
    let mut facts = Facts::new();
    for (i, h) in ctx.hypotheses().iter().take(opened).enumerate() {
        for atom in quantified::conjuncts(h.term())? {
            if i > 0 && matches!(atom, CanonicalTerm::Exists(..)) {
                continue;
            }
            if facts.len() == MAX_SPINE || !budget.consume_work(1) {
                return None;
            }
            facts.entry(atom.clone()).or_insert(i);
        }
    }
    rebuild(ctx, goal, &facts, budget, rec)
}

fn materialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    atom: &CanonicalTerm<G>,
    ix: usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let pf = rec.use_hypothesis_in(ctx, ix).ok()?;
    if pf.statement().term() == atom {
        Some(pf)
    } else {
        project(ctx, pf, atom, rec)
    }
}

fn rebuild<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    facts: &Facts<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    let targets = quantified::conjuncts(goal)?;
    let mut missing = targets.iter().filter(|a| !facts.contains_key(**a));
    let mut proofs = BTreeMap::new();
    if let Some(&atom) = missing.next() {
        if missing.next().is_some() || !matches!(atom, App(..) | Eq(CoreType::Set, ..)) {
            return None;
        }
        // Local support for an atomic predicate normally has the same head.
        // For a changed leaf use the one unmatched source projection.
        let mut extra = facts.iter().filter(|(fact, _)| !targets.contains(fact));
        let one = extra.clone().nth(1).is_none();
        let mut support = Vec::new();
        for (fact, &ix) in extra.by_ref() {
            if one
                || matches!((fact,atom),(App(..),App(..)) if fact.application_spine().0==atom.application_spine().0)
            {
                if support.len() >= 8 {
                    return None;
                }
                support.push(materialize(ctx, fact, ix, rec)?);
            }
        }
        let result = residual(ctx, atom, support, budget, rec)?;
        proofs.insert(atom.clone(), result);
    }
    for atom in targets {
        if let Some(&ix) = facts.get(atom) {
            proofs.insert(atom.clone(), materialize(ctx, atom, ix, rec)?);
        }
    }
    combine(goal, &proofs, budget, rec)
}

fn combine<G: Clone + Ord>(
    goal: &CanonicalTerm<G>,
    proofs: &BTreeMap<CanonicalTerm<G>, BuiltProof<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !budget.consume_work(1) {
        return None;
    }
    if let CanonicalTerm::And(a, b) = goal {
        let left = combine(a, proofs, budget, rec)?;
        let right = combine(b, proofs, budget, rec)?;
        rec.prove_and_intro(left, right).ok()
    } else {
        proofs.get(goal).cloned()
    }
}

pub(in crate::engines::prop_inst) fn residual<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    atom: &CanonicalTerm<G>,
    support: Vec<BuiltProof<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if support.is_empty() || budget.remaining_work() < 96 {
        return None;
    }
    let local = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        support.iter().map(|pf| pf.statement().clone()).collect(),
    );
    let goal = local.scoped_term(atom).ok()?;
    let problem = SolverProblem {
        ctx: &local,
        goal: &goal,
        premises: rec.premises(),
        import_base: rec.import_base(),
        task_mode: crate::SolverTaskMode::Theorem,
    };
    // A nested existential request must always receive a smaller budget.
    let cap = budget.remaining_work() / 4 * 3;
    let EngineResult::Proved { proof: mut pf, .. } =
        budget.run_capped(cap, |slice| goal_split::run(&problem, slice, rec))
    else {
        return None;
    };
    if pf.statement() != &goal {
        budget.reject(crate::RejectionReason::GoalMismatch);
        return None;
    }
    if pf
        .derivation()
        .dependencies_and_node_count()
        .1
        .iter()
        .any(|i| i.0 >= support.len())
    {
        budget.reject(crate::RejectionReason::Premise);
        return None;
    }
    for fact in &support {
        pf = rec.prove_imp_intro(fact.statement().clone(), pf).ok()?;
    }
    for fact in support.into_iter().rev() {
        pf = rec.prove_imp_elim(pf, fact).ok()?;
    }
    Some(pf)
}
