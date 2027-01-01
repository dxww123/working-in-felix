//! Evaluate two applications at the locally quantified argument, then
//! use an instantiated local equation and a guarded rewrite to connect
//! their values. A constructor name is unfolded only by congruence.
use super::*;
use CoreType::Set;
use Term::{App, Bound, Eq, Forall, Imp, Lam};
#[cfg(test)]
mod tests;

pub(in super::super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Forall(Set, t) = p.goal.term() else {
        return false;
    };
    let Imp(_, goal) = t.as_ref() else {
        return false;
    };
    let Eq(Set, x, y) = goal.as_ref() else {
        return false;
    };
    let (App(f, i), App(g, j)) = (x.as_ref(), y.as_ref()) else {
        return false;
    };
    let (App(op, a), App(other, c)) = (f.as_ref(), g.as_ref()) else {
        return false;
    };
    if !matches!(i.as_ref(), Bound(0))
        || i != j
        || op != other
        || p.ctx.hypotheses().len() > 96
        || p.premises.len() > MAX_RULES
    {
        return false;
    }
    [(a, c), (c, a)].into_iter().any(|(nested, name)| {
        let (App(..), Bound(k)) = (nested.as_ref(), name.as_ref()) else {
            return false;
        };
        let Some(id) = k.checked_sub(1) else {
            return false;
        };
        p.ctx.hypotheses().iter().any(|h| {
            let Eq(Set, left, right) = h.term() else {
                return false;
            };
            [(left, right), (right, left)]
                .into_iter()
                .any(|(lhs, rhs)| {
                    lhs.as_ref() == &Bound(id)
                        && matches!(rhs.as_ref(),App(_,t) if matches!(t.as_ref(),Lam(Set,_)))
                })
        })
    })
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, t) = p.goal.term() else {
        return None;
    };
    let Imp(guard, goal) = t.as_ref() else {
        return None;
    };
    let Eq(Set, x, y) = goal.as_ref() else {
        return None;
    };
    let scope = p.ctx.extend_binder(Set);
    let hyp = scope.scoped_term(guard).ok()?;
    let ctx = scope.extend_hypothesis(hyp.clone());
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut db = Local::new(&ctx, b)?;
    let left = db.apply(x, b, r, true)?;
    let right = db.apply(y, b, r, true)?;
    let (Eq(Set, _, a), Eq(Set, _, c)) = (left.statement().term(), right.statement().term()) else {
        return None;
    };
    let middle = db.through_image(a, c, b, r)?;
    let first = r.prove_trans_in(&ctx, left, middle).ok()?;
    let end = r.prove_symm_in(&ctx, right).ok()?;
    let pf = r.prove_trans_in(&ctx, first, end).ok()?;
    let arrow = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_forall_intro_in(p.ctx, Set, arrow).ok()
}
