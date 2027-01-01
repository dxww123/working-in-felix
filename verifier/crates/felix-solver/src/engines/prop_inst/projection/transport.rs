//! Transport a local guarded rule along equalities valid only on a subdomain.
//! The quantified rule fixes its arguments by the first conjunct and its
//! own input guards. Prove every guard from the current scope. For a
//! pointwise obligation introduce the binders, then specialize a matching
//! hypothesis at precisely those variables. Each conversion must be proved.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Imp};

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !paired(p.goal.term()) || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    let hs = p.ctx.hypotheses();
    hs.iter().any(|h| {
        matches!(h.term(), Forall(Set,b) if matches!(b.as_ref(), Imp(_,t) if matches!(t.as_ref(), Eq(Set,..))))
    }) && hs.iter().any(|h| candidate(h.term(), 4))
}

fn paired<G>(t: &Term<G>) -> bool {
    matches!(t, And(a,b) if matches!(a.as_ref(), App(..)) && matches!(b.as_ref(), Forall(Set,_)))
}

/// Cheap prefilter. Look through at most four levels of conjunctions.
fn candidate<G>(t: &Term<G>, depth: usize) -> bool {
    match t {
        And(a, b) if depth != 0 => candidate(a, depth - 1) || candidate(b, depth - 1),
        Forall(Set, _) => rule_parts(t).is_some(),
        _ => false,
    }
}

fn rule_parts<G>(mut rule: &Term<G>) -> Option<(usize, &Term<G>, &Term<G>)> {
    let mut n = 0;
    while let Forall(Set, body) = rule {
        n += 1;
        if n > 8 {
            return None;
        }
        rule = body;
    }
    let Imp(input, output) = rule else {
        return None;
    };
    let And(left, _) = output.as_ref() else {
        return None;
    };
    (n > 0 && paired(output)).then_some((n, input, left))
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let And(first, _) = p.goal.term() else {
        return None;
    };
    b.consume_work(ctx.hypotheses().len()).then_some(())?;
    let mut local = Local::projected(ctx, b)?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        for rule in backchain::conjuncts(h.term())? {
            let Some((n, input, left)) = rule_parts(rule) else {
                continue;
            };
            let mut slots = vec![None; n];
            if !match_pattern(left, first, n, 0, &mut slots) {
                continue;
            }
            for atom in backchain::conjuncts(input)? {
                if slots.iter().all(Option::is_some) {
                    break;
                }
                if !matches!(atom, App(..) | Eq(Set, ..)) {
                    continue;
                }
                for fact in ctx.hypotheses() {
                    if std::mem::discriminant(atom) != std::mem::discriminant(fact.term()) {
                        continue;
                    }
                    b.consume_work(1).then_some(())?;
                    let mut next = slots.clone();
                    if local.matches(atom, fact.term(), &mut next, MAX_DEPTH) {
                        slots = next;
                        break;
                    }
                }
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mark = r.checkpoint();
            let attempt = || {
                let mut source = r.use_hypothesis_in(ctx, i).ok()?;
                if rule != h.term() {
                    source = backchain::project(ctx, source, rule, r)?;
                }
                let pf =
                    backchain::apply_with(ctx, source, n + 1, args.into_iter(), r, |g, rec| {
                        prove(&mut local, g, 0, b, rec, MAX_DEPTH)
                    })?;
                if pf.statement().term() == p.goal.term() {
                    return Some(pf);
                }
                let extra = pf.statement().clone();
                let child = ctx.extend_hypothesis(extra.clone());
                let mut derived = Local::projected(&child, b)?;
                let target = prove(&mut derived, p.goal.term(), 0, b, r, MAX_DEPTH)?;
                let arrow = r.prove_imp_intro(extra, target).ok()?;
                r.prove_imp_elim(arrow, pf).ok()
            };
            if let Some(pf) = attempt() {
                return Some(pf);
            }
            local.discard_cache();
            r.rollback(mark);
        }
    }
    None
}

fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    introduced: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    let ctx = local.ctx;
    match goal {
        And(a, c) => {
            let pa = prove(local, a, introduced, b, r, depth - 1)?;
            let pc = prove(local, c, introduced, b, r, depth - 1)?;
            r.prove_and_intro(pa, pc).ok()
        }
        Forall(Set, body) => {
            let ext = ctx.extend_binder(Set);
            let mut next = Local::projected(&ext, b)?;
            let pf = prove(&mut next, body, introduced + 1, b, r, depth - 1)?;
            r.prove_forall_intro_in(ctx, Set, pf).ok()
        }
        Imp(a, c) => {
            let sc = ctx.scoped_term(a).ok()?;
            let ext = ctx.extend_hypothesis(sc.clone());
            let mut next = Local::projected(&ext, b)?;
            let pf = prove(&mut next, c, introduced, b, r, depth - 1)?;
            r.prove_imp_intro(sc, pf).ok()
        }
        _ => {
            if let Some(pf) = local.known(goal, r) {
                return Some(pf);
            }
            if introduced == 0 {
                return None;
            }
            for (i, h) in ctx.hypotheses().iter().enumerate() {
                for rule in backchain::conjuncts(h.term())? {
                    if !matches!(rule, Forall(Set, _)) {
                        continue;
                    }
                    let (n, steps, out) = conclusion(rule);
                    if n != introduced
                        || steps > MAX_DEPTH
                        || std::mem::discriminant(out) != std::mem::discriminant(goal)
                    {
                        continue;
                    }
                    b.consume_work(steps + 1).then_some(())?;
                    let mark = r.checkpoint();
                    let mut attempt = || {
                        let mut src = r.use_hypothesis_in(ctx, i).ok()?;
                        if h.term() != rule {
                            src = backchain::project(ctx, src, rule, r)?;
                        }
                        let args = (0..n).rev().map(Bound);
                        let pf = backchain::apply_with(ctx, src, steps, args, r, |g, r| {
                            guard(local, g, b, r)
                        })?;
                        if pf.statement().term() == goal {
                            return Some(pf);
                        }
                        if let (Eq(Set, x, y), Eq(Set, a, c)) = (pf.statement().term(), goal) {
                            let before = equal(local, a, x, b, r, MAX_DEPTH)?;
                            let after = equal(local, y, c, b, r, MAX_DEPTH)?;
                            let mid = r.prove_trans_in(ctx, before, pf).ok()?;
                            r.prove_trans_in(ctx, mid, after).ok()
                        } else {
                            let eq = equal(local, pf.statement().term(), goal, b, r, MAX_DEPTH)?;
                            r.prove_eq_mp(eq, pf).ok()
                        }
                    };
                    if let Some(pf) = attempt() {
                        return Some(pf);
                    }
                    local.discard_cache();
                    r.rollback(mark);
                }
            }
            None
        }
    }
}

fn guard<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = local.known(goal, r) {
        return Some(pf);
    }
    let ctx = local.ctx;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        let Imp(_, out) = body.as_ref() else { continue };
        for atom in backchain::conjuncts(out)? {
            b.consume_work(1).then_some(())?;
            let mut slot = [None];
            if !match_pattern(atom, goal, 1, 0, &mut slot) {
                continue;
            }
            let Some(arg) = slot[0].take() else { continue };
            let src = r.use_hypothesis_in(ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(ctx, src, 2, std::iter::once(arg), r, |g, r| {
                local.known(g, r)
            }) {
                if pf.statement().term() == goal {
                    return Some(pf);
                }
                return backchain::project(ctx, pf, goal, r);
            }
        }
    }
    None
}

fn equal<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    a: &Term<G>,
    c: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if local.compatible(a, c, depth) {
        return local.congruence(a, c, r);
    }
    let (App(f, x), App(g, y)) = (a, c) else {
        return None;
    };
    let ctx = local.ctx;
    if f != g {
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let Forall(Set, body) = h.term() else {
                continue;
            };
            let Imp(_, out) = body.as_ref() else { continue };
            let Eq(Set, left, right) = out.as_ref() else {
                continue;
            };
            for (u, v, flip) in [(left, right, false), (right, left, true)] {
                for (pat, target) in [(u, a), (v, c)] {
                    b.consume_work(1).then_some(())?;
                    let mut slot = [None];
                    if !match_pattern(pat, target, 1, 0, &mut slot) {
                        continue;
                    }
                    let Some(arg) = slot[0].take() else { continue };
                    let l = instantiate_many(u, std::slice::from_ref(&arg));
                    let q = instantiate_many(v, std::slice::from_ref(&arg));
                    if !local.compatible(a, &l, depth) || !local.compatible(&q, c, depth) {
                        continue;
                    }
                    let src = r.use_hypothesis_in(ctx, i).ok()?;
                    let Some(mut pf) =
                        backchain::apply_with(ctx, src, 2, std::iter::once(arg), r, |t, r| {
                            guard(local, t, b, r)
                        })
                    else {
                        continue;
                    };
                    if flip {
                        pf = r.prove_symm_in(ctx, pf).ok()?;
                    }
                    if a != &l {
                        let before = local.congruence(a, &l, r)?;
                        pf = r.prove_trans_in(ctx, before, pf).ok()?;
                    }
                    if &q != c {
                        let after = local.congruence(&q, c, r)?;
                        pf = r.prove_trans_in(ctx, pf, after).ok()?;
                    }
                    return Some(pf);
                }
            }
        }
    }
    let fp = equal(local, f, g, b, r, depth - 1)?;
    let xp = equal(local, x, y, b, r, depth - 1)?;
    r.prove_cong_app(fp, xp).ok()
}
