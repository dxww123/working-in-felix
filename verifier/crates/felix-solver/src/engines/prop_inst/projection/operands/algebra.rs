//! Guarded algebra in a context containing both abstract structures and
//! concrete descriptions of their operations. All contextual equations
//! are carried by explicit evidence and discharged on return.
use super::*;
mod rewrite;
mod scope;

pub(in super::super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !matches!(
        p.goal.term(),
        Term::App(..) | Term::Eq(CoreType::Set, ..) | Term::And(..)
    ) {
        return None;
    }
    if !p.premises.iter().take(MAX_RULES).any(|pr| {
        let Term::And(_, r) = pr.fact.term() else {
            return false;
        };
        matches!(r.as_ref(),Term::Eq(CoreType::Set,l,_) if matches!(l.as_ref(),Term::App(..)))
    }) {
        return None;
    }
    if !p.ctx.hypotheses().iter().any(|h|matches!(h.term(),Term::Eq(CoreType::Set,x,y) if matches!((x.as_ref(),y.as_ref()),(Term::Bound(_),Term::Global(_))))){return None;}
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(4096));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let result = derive(p, &mut slice, &mut trial);
    let spent = budget.settle(before, &slice);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}

fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let facts = scope::prepare(p.ctx, budget, rec)?;
    let hyp = facts.statement().clone();
    let child = p.ctx.extend_hypothesis(hyp.clone());
    let mut local = Local::new(&child, budget)?;
    let pf = prove(&mut local, p.goal.term(), budget, rec, MAX_DEPTH)?;
    let arrow = rec.prove_imp_intro(hyp, pf).ok()?;
    rec.prove_imp_elim(arrow, facts).ok()
}

fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Term::And(a, b) = goal {
        let left = prove(local, a, budget, rec, depth - 1)?;
        let right = prove(local, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    let Term::Eq(CoreType::Set, a, b) = goal else {
        return local.input(goal, budget, rec, MAX_DEPTH);
    };
    if let Some(pf) = direct(local, goal, budget, rec) {
        return Some(pf);
    }
    // Preserve common subterms on the first pass. A mismatched head
    // may need a deeper redex to expose the next outer rewrite.
    let mismatch = a.application_spine().0 != b.application_spine().0;
    for nested in [mismatch, !mismatch] {
        let mut trial = rec.clone();
        if let Some(pf) = rewrite::align(local, a, b, budget, &mut trial, 2 * MAX_DEPTH, nested) {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    local.equal(a, b, budget, rec, 2 * MAX_DEPTH)
}

fn direct<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        if n == 0
            || n > MAX_DEPTH
            || steps > 2 * MAX_DEPTH
            || !matches!(t, Term::Eq(CoreType::Set, ..))
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !local.matches(t, goal, &mut slots, 2 * MAX_DEPTH) {
            continue;
        }
        if slots.iter().any(Option::is_none) {
            local.bind_from_equalities(p.fact.term(), &mut slots, budget)?;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let src = trial.use_premise_in(local.ctx, i).ok()?;
        let Some(pf) = backchain::apply_with(
            local.ctx,
            src,
            steps,
            args.into_iter(),
            &mut trial,
            |g, r| {
                local
                    .guard(g, budget, r, 2)
                    .or_else(|| local.input(g, budget, r, MAX_DEPTH))
            },
        ) else {
            local.discard_cache();
            continue;
        };
        let (Term::Eq(_, x, y), Term::Eq(_, a, b)) = (pf.statement().term(), goal) else {
            return None;
        };
        if !local.compatible(a, x, 2 * MAX_DEPTH) || !local.compatible(y, b, 2 * MAX_DEPTH) {
            local.discard_cache();
            continue;
        }
        let left = local.congruence(a, x, &mut trial)?;
        let right = local.congruence(y, b, &mut trial)?;
        let first = trial.prove_trans_in(local.ctx, left, pf).ok()?;
        let result = trial.prove_trans_in(local.ctx, first, right).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}
