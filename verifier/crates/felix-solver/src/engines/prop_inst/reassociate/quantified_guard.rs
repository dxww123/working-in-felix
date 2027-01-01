//! Discharge a guarded equation by matching its full conclusion. An
//! induction hypothesis can supply a universally quantified guard after
//! introduction of its binders, with no guessing of the outer parameters.
use super::*;
use CanonicalTerm as Term;
mod agreement;

fn has_quantified_guard<G>(mut t: &Term<G>) -> bool {
    let mut nested = false;
    while let Term::Forall(_, b) | Term::Imp(_, b) = t {
        nested |= matches!(t,Term::Imp(g,_) if matches!(g.as_ref(),Term::Forall(..)));
        t = b;
    }
    nested && matches!(t, Term::Eq(CoreType::Set, ..))
}

pub(super) fn prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !problem
        .premises
        .iter()
        .any(|p| has_quantified_guard(p.fact.term()))
    {
        return None;
    }
    if let Some(proof) = agreement::attempt(problem, budget, rec, work) {
        return Some(proof);
    }
    let mut slice = budget.with_work_cap((budget.remaining_work() / 3).min(640));
    let start = slice.remaining_work();
    let mut trial = rec.clone();
    let result = backchain::prove(problem.ctx, problem.goal.term(), &mut slice, &mut trial, 24)
        .or_else(|| {
            trial = rec.clone();
            expanded(problem, &mut trial, &mut slice)
        });
    let spent = budget.settle(start, &slice);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}

fn expanded<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let Term::Eq(CoreType::Set, l, r) = problem.goal.term() else {
        return None;
    };
    let (a, left) = expand(ctx, l, budget, rec, 0)?;
    let (b, right) = expand(ctx, r, budget, rec, 0)?;
    if left.is_none() && right.is_none() {
        return None;
    }
    let goal = Term::Eq(CoreType::Set, a.into(), b.into());
    let mut eq = backchain::prove(ctx, &goal, budget, rec, 24)?;
    if let Some(l) = left {
        eq = rec.prove_trans_in(ctx, l, eq).ok()?;
    }
    if let Some(r) = right {
        let symm = rec.prove_symm_in(ctx, r).ok()?;
        eq = rec.prove_trans_in(ctx, eq, symm).ok()?;
    }
    Some(eq)
}

type Expansion<G> = (Term<G>, Option<BuiltProof<G>>);

/// Simultaneous one-step expansion. Do not recursively unfold a definition
/// in its own right-hand side.
fn expand<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<Expansion<G>> {
    if depth > 32 || !budget.consume_work(1) {
        return None;
    }
    match term {
        Term::Bound(_) => {
            for (i, h) in ctx.hypotheses().iter().enumerate() {
                if let Term::Eq(CoreType::Set, l, r) = h.term() {
                    if l.as_ref() == term && matches!(r.as_ref(), Term::App(..)) {
                        return Some((
                            r.as_ref().clone(),
                            Some(rec.use_hypothesis_in(ctx, i).ok()?),
                        ));
                    }
                }
            }
        }
        Term::App(f, x) => {
            let (a, left) = expand(ctx, f, budget, rec, depth + 1)?;
            let (b, right) = expand(ctx, x, budget, rec, depth + 1)?;
            if left.is_some() || right.is_some() {
                let fp = left.or_else(|| rec.prove_refl(&ctx.scoped_term(f).ok()?).ok())?;
                let xp = right.or_else(|| rec.prove_refl(&ctx.scoped_term(x).ok()?).ok())?;
                return Some((Term::app(a, b), Some(rec.prove_cong_app(fp, xp).ok()?)));
            }
        }
        _ => {}
    }
    Some((term.clone(), None))
}
