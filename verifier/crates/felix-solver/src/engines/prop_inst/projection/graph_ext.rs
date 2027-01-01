//! Lift a bundle of pointwise equations using supplied extensionality.
//! Check both lambda applications against the same introduced element.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Imp, Lam};
#[cfg(test)]
mod tests;

fn paired<G: std::cmp::Eq>(t: &Term<G>) -> bool {
    let Eq(Set, x, y) = t else { return false };
    let (App(f, a), App(g, c)) = (x.as_ref(), y.as_ref()) else {
        return false;
    };
    f == g && matches!(a.as_ref(), Lam(Set, _)) && matches!(c.as_ref(), Lam(Set, _))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    matches!(p.goal.term(), And(..))
        && p.ctx.hypotheses().len() <= 96
        && p.premises.len() <= MAX_RULES
        && !p.premises.is_empty()
        && backchain::conjuncts(p.goal.term()).is_some_and(|v| v.into_iter().all(paired))
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(p.ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    bundle(p, p.goal.term(), b, r)
}

fn bundle<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let And(a, c) = goal {
        let left = bundle(p, a, b, r)?;
        let right = bundle(p, c, b, r)?;
        return r.prove_and_intro(left, right).ok();
    }
    for (i, pr) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n > MAX_DEPTH || steps != n + 1 || !matches!(out, Eq(Set, ..)) {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !matching::match_trigger(out, goal, &mut slots, b)? {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let mut trial = r.clone();
        let src = trial.use_premise_in(p.ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(p.ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                point(p.ctx, g, b, r)
            })
        {
            if pf.statement().term() == goal {
                *r = trial;
                return Some(pf);
            }
        }
    }
    None
}

fn beta<G: Clone + Ord>(t: &Term<G>) -> Option<Term<G>> {
    let App(f, x) = t else { return None };
    let Lam(Set, body) = f.as_ref() else {
        return None;
    };
    if !matches!(x.as_ref(), Bound(0)) || prop_term_size_bounded(body, 1024) >= 1024 {
        return None;
    }
    Some(felix_core::instantiate_canonical(x, body))
}

fn point<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    g: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = g else { return None };
    let Imp(input, out) = body.as_ref() else {
        return None;
    };
    let Eq(Set, x, y) = out.as_ref() else {
        return None;
    };
    let (a, c) = (beta(x)?, beta(y)?);
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(input).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        let Imp(guard, tail) = body.as_ref() else {
            continue;
        };
        if guard != input {
            continue;
        }
        for part in backchain::conjuncts(tail)? {
            let Eq(Set, l, v) = part else { continue };
            b.consume_work(1).then_some(())?;
            let rev = l.as_ref() == &c && v.as_ref() == &a;
            if !rev && !(l.as_ref() == &a && v.as_ref() == &c) {
                continue;
            }
            b.consume_work(8).then_some(())?;
            let src = r.use_hypothesis_in(&child, i + 1).ok()?;
            let rule = r
                .prove_forall_elim(src, child.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let arg = r.use_hypothesis_in(&child, 0).ok()?;
            let mut pf = r.prove_imp_elim(rule, arg).ok()?;
            if pf.statement().term() != part {
                pf = backchain::project(&child, pf, part, r)?;
            }
            if rev {
                pf = r.prove_symm_in(&child, pf).ok()?;
            }
            let eq = r
                .prove_convert_in(&child, pf, &child.scoped_term(out).ok()?)
                .ok()?;
            let result = r.prove_imp_intro(hyp, eq).ok()?;
            return r.prove_forall_intro_in(ctx, Set, result).ok();
        }
    }
    None
}
