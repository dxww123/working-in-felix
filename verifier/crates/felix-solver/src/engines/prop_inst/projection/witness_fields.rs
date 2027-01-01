//! Recover the parameters of an existential theorem from universal
//! guards. Reuse its witness, keeping only the requested projections.
use super::*;
use felix_core::shift_canonical;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Exists, Forall, Imp};
#[cfg(test)]
mod tests;

fn fields<G: Clone + Ord>(t: &Term<G>) -> bool {
    let Exists(Set, body) = t else { return false };
    let Some(xs) = backchain::conjuncts(body) else {
        return false;
    };
    xs.iter().filter(|x| matches!(x, Forall(Set, _))).count() >= 2
        && xs.iter().any(|x| matches!(x, App(..)))
}

fn rule<G: Clone + Ord>(t: &Term<G>) -> Option<(usize, usize)> {
    let (types, mut body) = strip_foralls(t);
    if types.is_empty() || types.len() > MAX_DEPTH || types.iter().any(|t| *t != Set) {
        return None;
    }
    let mut universal = 0;
    let mut steps = types.len();
    while let Imp(g, x) = body {
        steps += 1;
        if steps > MAX_DEPTH * 2 {
            return None;
        }
        universal += usize::from(matches!(g.as_ref(), Forall(Set, _)));
        body = x;
    }
    (universal >= 2 && fields(body)).then_some((types.len(), steps))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    p.premises.len() <= MAX_RULES
        && p.ctx.hypotheses().len() <= 96
        && fields(p.goal.term())
        && p.premises.iter().any(|p| rule(p.fact.term()).is_some())
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    for (i, pr) in p.premises.iter().enumerate() {
        let term = pr.fact.term();
        let Some((n, steps)) = rule(term) else {
            continue;
        };
        let mut slots = vec![None; n];
        let (_, mut t) = strip_foralls(term);
        while let Imp(g, x) = t {
            if matches!(g.as_ref(), Forall(Set, _)) {
                for h in ctx.hypotheses() {
                    if !matches!(h.term(), Forall(Set, _)) {
                        continue;
                    }
                    b.consume_work(1).then_some(())?;
                    let mut next = slots.clone();
                    if matching::match_trigger(g, h.term(), &mut next, b)? {
                        slots = next;
                        break;
                    }
                }
            }
            t = x;
        }
        let mut db = Local::projected(ctx, b)?;
        if slots.iter().any(Option::is_none) {
            db.bind_from_equalities(term, &mut slots, b)?;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = r.clone();
        b.consume_work(steps).then_some(())?;
        let src = trial.use_premise_in(ctx, i).ok()?;
        let Some(exists) =
            backchain::apply_with(ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                if let Eq(Set, l, v) = g {
                    if l == v {
                        return r.prove_refl(&ctx.scoped_term(l).ok()?).ok();
                    }
                }
                db.known(g, r)
            })
        else {
            continue;
        };
        let Exists(Set, body) = exists.statement().term() else {
            return None;
        };
        let scope = ctx.extend_binder(Set);
        let pair = scope.scoped_term(body).ok()?;
        let child = scope.extend_hypothesis(pair.clone());
        let mut local = Local::projected(&child, b)?;
        let Some(pf) = select(&mut local, goal, b, &mut trial) else {
            continue;
        };
        let x = child.scoped_term(&Bound(0)).ok()?;
        let target = child
            .extend_binder(Set)
            .scoped_term(&shift_canonical(1, 1, goal))
            .ok()?;
        let rebuilt = trial.prove_exists_intro_in(&child, x, target, pf).ok()?;
        let cond = trial.prove_imp_intro(pair, rebuilt).ok()?;
        let result = trial
            .prove_exists_elim_in(ctx, exists, p.goal.clone(), cond)
            .ok()?;
        *r = trial;
        return Some(result);
    }
    None
}

fn select<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(1).then_some(())?;
    if let And(l, v) = goal {
        let a = select(db, l, b, r)?;
        let c = select(db, v, b, r)?;
        return r.prove_and_intro(a, c).ok();
    }
    if let Some(pf) = db.known(goal, r) {
        return Some(pf);
    }
    let Forall(Set, x) = goal else { return None };
    let Imp(guard, output) = x.as_ref() else {
        return None;
    };
    let ctx = db.ctx;
    for part in backchain::conjuncts(ctx.hypotheses().first()?.term())? {
        let Forall(Set, y) = part else { continue };
        let Imp(input, tail) = y.as_ref() else {
            continue;
        };
        if input != guard || !backchain::conjuncts(tail)?.contains(&output.as_ref()) {
            continue;
        }
        b.consume_work(8).then_some(())?;
        let scope = ctx.extend_binder(Set);
        let hyp = scope.scoped_term(guard).ok()?;
        let ext = scope.extend_hypothesis(hyp.clone());
        let src = r.use_hypothesis_in(&ext, 1).ok()?;
        let field = backchain::project(&ext, src, &shift_canonical(1, 0, part), r)?;
        let arrow = r
            .prove_forall_elim(field, ext.scoped_term(&Bound(0)).ok()?)
            .ok()?;
        let arg = r.use_hypothesis_in(&ext, 0).ok()?;
        let body = r.prove_imp_elim(arrow, arg).ok()?;
        let value = backchain::project(&ext, body, output, r)?;
        let pf = r.prove_imp_intro(hyp, value).ok()?;
        return r.prove_forall_intro_in(ctx, Set, pf).ok();
    }
    None
}
