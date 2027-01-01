//! Prove an operation is preserved by a map defined pointwise. Expand
//! applications of that map only. Structure laws and all their input
//! conditions still have to be proved before comparing the two sides.
use super::*;
use CoreType::Set;
mod endo;
#[cfg(test)]
mod tests;
use Term::{And, App, Eq, Forall, Imp};

fn pair<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(f, y) = t else {
        return None;
    };
    let App(h, x) = f.as_ref() else {
        return None;
    };
    matches!(h.as_ref(), Term::Intrinsic(CoreIntrinsicTag::OrderedPair)).then_some((x, y))
}

fn law<G: std::cmp::Eq>(goal: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let Eq(Set, l, r) = goal else {
        return None;
    };
    let (App(map, arg), App(_, out)) = (l.as_ref(), r.as_ref()) else {
        return None;
    };
    let (x, y) = pair(out)?;
    if ![x, y].into_iter().all(|a| matches!(a,App(f,_) if f==map)) {
        return None;
    }
    let (x, y) = pair(arg)?;
    for a in [x, y] {
        if let App(op, t) = a {
            if pair(t).is_some() {
                return Some((map, op));
            }
        }
    }
    None
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    if matches!(p.goal.term(), App(..)) {
        return endo::relevant(p);
    }
    if !matches!(p.goal.term(), Forall(Set, _)) {
        return false;
    }
    let (n, steps, end) = conclusion(p.goal.term());
    n <= MAX_DEPTH && steps <= 2 * MAX_DEPTH && law(end).is_some()
}

pub(super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(1).then_some(())?;
    match goal {
        App(..) => endo::derive(ctx, goal, b, r),
        Forall(Set, body) => {
            let pf = derive(&ctx.extend_binder(Set), body, b, r)?;
            r.prove_forall_intro_in(ctx, Set, pf).ok()
        }
        Imp(g, body) => {
            let h = ctx.scoped_term(g).ok()?;
            let pf = derive(&ctx.extend_hypothesis(h.clone()), body, b, r)?;
            r.prove_imp_intro(h, pf).ok()
        }
        Eq(Set, l, right) => {
            let (map, op) = law(goal)?;
            let App(_, operator) = op else {
                return None;
            };
            let mut local = Local::projected(ctx, b)?;
            if let Some(alias) = operation(&mut local, operator, b, r) {
                let h = alias.statement().clone();
                let child = ctx.extend_hypothesis(h.clone());
                let mut local = Local::projected(&child, b)?;
                let pf = compare(&mut local, l, right, map, b, r)?;
                let pf = r.prove_imp_intro(h, pf).ok()?;
                return r.prove_imp_elim(pf, alias).ok();
            }
            compare(&mut local, l, right, map, b, r)
        }
        _ => None,
    }
}

fn operation<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    op: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(p.fact.term());
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || !matches!(out, And(..)) {
            continue;
        }
        let mut pending = vec![out];
        while let Some(part) = pending.pop() {
            if let And(l, r) = part {
                b.consume_work(1).then_some(())?;
                pending.extend([l.as_ref(), r.as_ref()]);
                continue;
            }
            let Eq(Set, l, _) = part else {
                continue;
            };
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !match_pattern(l, op, n, 0, &mut slots) {
                continue;
            }
            let (_, mut body) = strip_foralls(p.fact.term());
            // Resolve the most recently introduced definition first. It
            // can fix shared parameters of several earlier declarations.
            let mut guards = Vec::new();
            while let Imp(g, tail) = body {
                if matches!(g.as_ref(), Eq(Set, ..)) {
                    guards.push(g);
                }
                body = tail;
            }
            for g in guards.into_iter().rev() {
                for h in local.ctx.hypotheses() {
                    if !matches!(h.term(), Eq(Set, ..)) {
                        continue;
                    }
                    b.consume_work(1).then_some(())?;
                    let mut next = slots.clone();
                    if match_pattern(g, h.term(), n, 0, &mut next) {
                        slots = next;
                        break;
                    }
                }
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let target = instantiate_many(part, &args);
            let mark = r.checkpoint();
            let src = r.use_premise_in(local.ctx, i).ok()?;
            if let Some(fields) =
                backchain::apply_with(local.ctx, src, steps, args.into_iter(), r, |g, r| {
                    local.known(g, r)
                })
            {
                return backchain::project(local.ctx, fields, &target, r);
            }
            r.rollback(mark);
            local.discard_cache();
        }
    }
    None
}

fn eval<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, h) in local.ctx.hypotheses().iter().enumerate() {
        let (n, steps, out) = conclusion(h.term());
        let Eq(Set, l, _) = out else {
            continue;
        };
        if n == 0 || n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !match_pattern(l, t, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let src = r.use_hypothesis_in(local.ctx, i).ok()?;
        return backchain::apply_with(local.ctx, src, steps, args.into_iter(), r, |g, r| {
            local.known(g, r).or_else(|| local.apply(g, b, r, false))
        });
    }
    local.apply(t, b, r, true)
}

fn expand<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    t: &Term<G>,
    map: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let App(f, x) = t {
        if f.as_ref() == map {
            return eval(local, t, b, r);
        }
        let f = expand(local, f, map, b, r, depth - 1)?;
        let x = expand(local, x, map, b, r, depth - 1)?;
        return r.prove_cong_app(f, x).ok();
    }
    r.prove_refl(&local.ctx.scoped_term(t).ok()?).ok()
}
fn compare<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    l: &Term<G>,
    right: &Term<G>,
    map: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut left = eval(local, l, b, r)?;
    let mut right = expand(local, right, map, b, r, MAX_DEPTH)?;
    for iter in 0..4 {
        let Eq(Set, _, target) = right.statement().term() else {
            return None;
        };
        let Eq(Set, _, x) = left.statement().term() else {
            return None;
        };
        if local.compatible(x, target, MAX_DEPTH) {
            let mid = local.congruence(x, target, r)?;
            let link = r.prove_trans_in(local.ctx, left, mid).ok()?;
            let back = r.prove_symm_in(local.ctx, right).ok()?;
            return r.prove_trans_in(local.ctx, link, back).ok();
        }
        let step = endo::rewrite(local, x, b, r).or_else(|| local.rewrite(x, b, r, MAX_DEPTH))?;
        if !matches!(step.statement().term(),Eq(Set,_,y) if y!=x && prop_term_size_bounded(y,1024)<=1024)
        {
            return None;
        }
        left = r.prove_trans_in(local.ctx, left, step).ok()?;
        if iter == 0
            && matches!(left.statement().term(),Eq(Set,_,y) if !local.compatible(y,target,MAX_DEPTH))
        {
            if let Some(step) = endo::rewrite(local, target, b, r) {
                right = r.prove_trans_in(local.ctx, right, step).ok()?;
            }
        }
    }
    None
}
