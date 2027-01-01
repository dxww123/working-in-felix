//! Type a collection of named maps by proving the closure of their
//! defining expressions. Instantiate local contracts only at the fresh
//! domain point. Every lifted equation uses a supplied evaluation law.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Imp, Intrinsic, Lam};
#[cfg(test)]
mod tests;
mod typing;

fn member<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(f, d) = t else { return None };
    let App(rel, x) = f.as_ref() else { return None };
    matches!(rel.as_ref(), Intrinsic(CoreIntrinsicTag::Member)).then_some((x, d))
}

fn graph<G>(x: &Term<G>) -> bool {
    matches!(x,App(_,lam) if matches!(lam.as_ref(),Lam(Set,_)))
}

pub(in super::super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !matches!(p.goal.term(), And(..))
        || p.ctx.hypotheses().len() > 96
        || p.premises.len() > MAX_RULES
    {
        return None;
    }
    let mut named = 0;
    let mut fields = false;
    for t in backchain::conjuncts(p.goal.term())? {
        if matches!(member(t), Some((Bound(_), App(..)))) {
            named += 1;
        } else if matches!(t,Forall(Set,body) if matches!(body.as_ref(),Imp(_,out) if matches!(out.as_ref(),And(..))))
        {
            fields = true;
        } else {
            return None;
        }
    }
    if !(2..=8).contains(&named) {
        return None;
    }
    let mut typing = false;
    let mut definition = false;
    for law in p.premises {
        let (_, tail) = strip_foralls(law.fact.term());
        match tail {
            Imp(guard, out)
                if matches!(guard.as_ref(), Forall(Set, _)) && member(out).is_some() =>
            {
                typing = true
            }
            Eq(Set, _, y) if graph(y) => definition = true,
            _ => {}
        }
    }
    if !typing || (!fields && !definition) {
        return None;
    }
    let cap = (b.remaining_work() - b.remaining_work().div_ceil(8)).min(1024);
    let mut slice = b.with_work_cap(cap);
    let mut trial = r.clone();
    let pf = (|| {
        slice
            .consume_work(p.ctx.hypotheses().len() + p.premises.len())
            .then_some(())?;
        let mut db = Local::projected(p.ctx, &mut slice)?;
        bundle(&mut db, p.goal.term(), &mut slice, &mut trial)
    })();
    *work += b.settle(cap, &slice);
    if pf.is_some() {
        *r = trial;
    }
    pf
}

fn bundle<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let And(l, v) = t {
        let a = bundle(db, l, b, r)?;
        let c = bundle(db, v, b, r)?;
        return r.prove_and_intro(a, c).ok();
    }
    if matches!(t, Forall(..)) {
        return point(db.ctx, t, b, r);
    }
    let (name, set) = member(t)?;
    let ctx = db.ctx;
    let value = db
        .equations
        .get(name)?
        .iter()
        .find(|(x, _, _)| matches!(x, App(..)))?
        .0
        .clone();
    let mut eq = db.congruence(name, &value, r)?;
    if !graph(&value) {
        let rhs = db.apply(&value, b, r, true)?;
        eq = r.prove_trans_in(ctx, eq, rhs).ok()?;
    }
    let Eq(Set, _, v) = eq.statement().term() else {
        return None;
    };
    if !graph(v) {
        return None;
    }
    let pred = Intrinsic(CoreIntrinsicTag::Member);
    let goal = Term::app(Term::app(pred.clone(), v.as_ref().clone()), set.clone());
    for (i, pr) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n > MAX_DEPTH || steps != n + 1 || member(out).is_none() {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !db.matches(out, &goal, &mut slots, MAX_DEPTH) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps + 6).then_some(())?;
        let mut trial = r.clone();
        let src = trial.use_premise_in(ctx, i).ok()?;
        let Some(mut pf) =
            backchain::apply_with(ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                point(ctx, g, b, r)
            })
        else {
            continue;
        };
        if pf.statement().term() != &goal {
            let align = db.congruence(pf.statement().term(), &goal, &mut trial)?;
            pf = trial.prove_eq_mp(align, pf).ok()?;
        }
        let op = trial.prove_refl(&ctx.scoped_term(&pred).ok()?).ok()?;
        let back = trial.prove_symm_in(ctx, eq).ok()?;
        let head = trial.prove_cong_app(op, back).ok()?;
        let fixed = trial.prove_refl(&ctx.scoped_term(set).ok()?).ok()?;
        let change = trial.prove_cong_app(head, fixed).ok()?;
        let result = trial.prove_eq_mp(change, pf).ok()?;
        *r = trial;
        return Some(result);
    }
    None
}

fn point<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    g: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = g else { return None };
    let Imp(guard, out) = body.as_ref() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(guard).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let mut db = typing::at(&child, guard, b, r)?;
    let pf = if let Some((App(lam, x), set)) = member(out) {
        let Lam(Set, expr) = lam.as_ref() else {
            return None;
        };
        if !matches!(x.as_ref(), Bound(0)) || prop_term_size_bounded(expr, 1024) >= 1024 {
            return None;
        }
        let actual = felix_core::instantiate_canonical(x, expr);
        let t = Term::app(
            Term::app(Intrinsic(CoreIntrinsicTag::Member), actual),
            set.clone(),
        );
        let val = typing::close(&mut db, &t, b, r, 8)?;
        r.prove_convert_in(&child, val, &child.scoped_term(out).ok()?)
            .ok()?
    } else {
        equations(&mut db, out, b, r)?
    };
    let guard = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_forall_intro_in(ctx, Set, guard).ok()
}

fn equations<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let And(x, y) = t {
        let l = equations(db, x, b, r)?;
        let v = equations(db, y, b, r)?;
        return r.prove_and_intro(l, v).ok();
    }
    let Eq(Set, x, y) = t else { return None };
    let l = evaluate(db, x, b, r, 6)?;
    let v = evaluate(db, y, b, r, 6)?;
    let (Eq(_, _, a), Eq(_, _, c)) = (l.statement().term(), v.statement().term()) else {
        return None;
    };
    let mid = db.congruence(a, c, r)?;
    let left = r.prove_trans_in(db.ctx, l, mid).ok()?;
    let right = r.prove_symm_in(db.ctx, v).ok()?;
    r.prove_trans_in(db.ctx, left, right).ok()
}

fn evaluate<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let App(f, x) = t {
        if matches!(x.as_ref(), Bound(0)) {
            if let Some(pf) = db.apply(t, b, r, true) {
                return Some(pf);
            }
        }
        let left = evaluate(db, f, b, r, depth - 1)?;
        let right = evaluate(db, x, b, r, depth - 1)?;
        return r.prove_cong_app(left, right).ok();
    }
    r.prove_refl(&db.ctx.scoped_term(t).ok()?).ok()
}
