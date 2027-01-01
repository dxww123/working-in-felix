//! Membership in a locally named set built by applying a lambda and
//! separating a base set. Both the separation law and all conjuncts
//! of the predicate require explicit proofs in the current context.
use super::*;
#[cfg(test)]
mod tests;
use CoreIntrinsicTag::{Member, Sep};
use CoreType::{Prop, Set};
use Term::{App, Bound, Eq, Intrinsic, Lam};

fn law<G>() -> Term<G> {
    let app = Term::app;
    let member = |s| app(app(Intrinsic(Member), Bound(0)), s);
    let set = app(app(Intrinsic(Sep), Bound(2)), Bound(1));
    let body = Term::and(member(Bound(2)), app(Bound(1), Bound(0)));
    Term::forall(
        Set,
        Term::forall(
            CoreType::arrow(Set, Prop),
            Term::forall(Set, Term::eq_term(Prop, member(set), body)),
        ),
    )
}

pub(in super::super) fn try_prove<'a, G: Clone + Ord>(
    p: &'a SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if p.ctx.hypotheses().len() > 112
        || p.premises.len() > MAX_RULES
        || !matches!(p.goal.term(), App(..) | Term::And(..))
    {
        return None;
    }
    if !p.premises.iter().any(|pr|matches!(pr.fact.term(), Term::Forall(Set,t) if matches!(t.as_ref(),Term::Forall(CoreType::Arrow(..),_)))){return None}
    let expected = law();
    let ix = p
        .premises
        .iter()
        .position(|pr| pr.fact.term() == &expected)?;
    let member = |t: &'a Term<G>| {
        let App(op, name) = t else { return None };
        let App(m, x) = op.as_ref() else { return None };
        if !matches!(m.as_ref(), Intrinsic(Member))
            || !matches!(name.as_ref(), Bound(_) | Term::Global(_))
        {
            return None;
        }
        p.ctx.hypotheses().iter().any(|h|matches!(h.term(),Eq(Set,l,t) if l==name && matches!(t.as_ref(),App(f,_) if matches!(f.as_ref(),App(..)|Bound(_)) ))).then_some((op,x,name))
    };
    let (op, x, name, source) = if let Some((op, x, name)) = member(p.goal.term()) {
        (op, x, name, None)
    } else {
        let (i, (op, x, name)) = p
            .ctx
            .hypotheses()
            .iter()
            .take(MAX_DEPTH)
            .enumerate()
            .find_map(|(i, h)| member(h.term()).map(|item| (i, item)))?;
        (op, x, name, Some(i))
    };
    attempt(b, r, work, |b, r| {
        let ctx = p.ctx;
        b.consume_work(ctx.hypotheses().len() + p.premises.len())
            .then_some(())?;
        let mut local = selected(ctx, b, source.is_some())?;
        let definition = local.direct(name, r)?;
        let Eq(Set, _, call) = definition.statement().term() else {
            return None;
        };
        let (head, args) = call.application_spine();
        if args.is_empty() || args.len() > 4 {
            return None;
        }
        let mut expand = local.direct(head, r)?;
        let Eq(_, _, value) = expand.statement().term() else {
            return None;
        };
        let mut reduced = value.as_ref().clone();
        for arg in args {
            let Lam(Set, body) = &reduced else {
                return None;
            };
            if prop_term_size_bounded(arg, 64) > 64 || prop_term_size_bounded(body, 1024) > 1024 {
                return None;
            }
            reduced = felix_core::instantiate_canonical(arg, body);
            let refl = r.prove_refl(&ctx.scoped_term(arg).ok()?).ok()?;
            expand = r.prove_cong_app(expand, refl).ok()?;
        }
        let App(left, pred) = &reduced else {
            return None;
        };
        let App(sep, base) = left.as_ref() else {
            return None;
        };
        let Lam(Set, body) = pred.as_ref() else {
            return None;
        };
        if !matches!(sep.as_ref(), Intrinsic(Sep)) || !matches!(body.as_ref(), Term::And(..)) {
            return None;
        }

        if prop_term_size_bounded(x, 64) > 64 || prop_term_size_bounded(&reduced, 1024) > 1024 {
            return None;
        }
        let fields = felix_core::instantiate_canonical(x, body);
        if prop_term_size_bounded(&fields, 2048) > 2048 {
            return None;
        }
        let mut rule = r.use_premise_in(ctx, ix).ok()?;
        for arg in [base, pred, x] {
            rule = r.prove_forall_elim(rule, ctx.scoped_term(arg).ok()?).ok()?;
        }
        let normalized = Term::eq_term(Set, call.as_ref().clone(), reduced.clone());
        let expand = r
            .prove_convert_in(ctx, expand, &ctx.scoped_term(&normalized).ok()?)
            .ok()?;
        let eq = r.prove_trans_in(ctx, definition, expand).ok()?;
        let refl = r.prove_refl(&ctx.scoped_term(op).ok()?).ok()?;
        let cong = r.prove_cong_app(refl, eq).ok()?;
        let domain_term = Term::app(op.as_ref().clone(), base.as_ref().clone());
        if let Some(i) = source {
            let h = r.use_hypothesis_in(ctx, i).ok()?;
            let member = r.prove_eq_mp(cong, h).ok()?;
            let both = r.prove_eq_mp(rule, member).ok()?;
            let unpacked = ctx.scoped_term(&Term::and(domain_term, fields)).ok()?;
            let package = r.prove_convert_in(ctx, both, &unpacked).ok()?;
            let sub = ctx.extend_hypothesis(unpacked.clone());
            let mut db = selected(&sub, b, true)?;
            let pf = prove(&mut db, p.goal.term(), b, r, MAX_DEPTH)?;
            let step = r.prove_imp_intro(unpacked, pf).ok()?;
            return r.prove_imp_elim(step, package).ok();
        }
        let domain = local.known(&domain_term, r)?;
        let facts = prove(&mut local, &fields, b, r, MAX_DEPTH)?;
        let pair = r.prove_and_intro(domain, facts).ok()?;
        let Eq(Prop, _, rhs) = rule.statement().term() else {
            return None;
        };
        let pair = r
            .prove_convert_in(ctx, pair, &ctx.scoped_term(rhs).ok()?)
            .ok()?;
        let back = r.prove_symm_in(ctx, rule).ok()?;
        let membership = r.prove_eq_mp(back, pair).ok()?;
        let back = r.prove_symm_in(ctx, cong).ok()?;
        r.prove_eq_mp(back, membership).ok()
    })
}

fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(2) {
        return None;
    }
    if let Term::And(x, y) = goal {
        let a = prove(local, x, b, r, depth - 1)?;
        let c = prove(local, y, b, r, depth - 1)?;
        return r.prove_and_intro(a, c).ok();
    }
    if let Eq(Set, x, y) = goal {
        if let Some(pf) = chain(local, x, y, b, r, 0) {
            return Some(pf);
        }
    }
    local.known(goal, r)
}
fn selected<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    b: &mut BudgetTracker,
    only_eq: bool,
) -> Option<Local<'a, G>> {
    if !only_eq {
        return Local::projected(ctx, b);
    }
    let mut pool = FactPool::new();
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if i == 0 || matches!(h.term(), Eq(..)) {
            pool.insert(h.term().clone(), FactOrigin::Hyp(i))?;
        }
    }
    Local::from_pool(ctx, b, false, pool)
}

// Join consecutive directed equalities through local aliases at their endpoints.
fn chain<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    x: &Term<G>,
    y: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth >= MAX_DEPTH || !b.consume_work(1) {
        return None;
    }
    if local.compatible(x, y, MAX_DEPTH) {
        return local.congruence(x, y, r);
    }
    b.consume_work(local.pool.facts.len().div_ceil(64))
        .then_some(())?;
    for i in 0..local.pool.facts.len() {
        let Eq(Set, left, right) = &local.pool.facts[i].term else {
            continue;
        };
        if !matches!(left.as_ref(), App(..)) || !local.compatible(x, left, MAX_DEPTH) {
            continue;
        }
        if !b.consume_work(2) {
            return None;
        }
        let (a, c) = (left.clone(), right.clone());
        if x == c.as_ref() {
            continue;
        }
        if let Some(rest) = chain(local, &c, y, b, r, depth + 1) {
            let align = local.congruence(x, &a, r)?;
            let step = local.pool.materialize(i, local.ctx, r).ok()?;
            let start = r.prove_trans_in(local.ctx, align, step).ok()?;
            return r.prove_trans_in(local.ctx, start, rest).ok();
        }
    }
    None
}
