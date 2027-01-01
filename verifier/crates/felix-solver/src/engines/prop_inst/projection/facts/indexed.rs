//! Instantiate a component of a guarded bundle after aligning its
//! arguments by a local pointwise contract. In particular, the two
//! sides of the contract may be applications containing lambdas.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Imp, Lam};

fn has_graph<G>(t: &Term<G>, n: usize) -> bool {
    if n == 0 {
        return false;
    }
    match t {
        Lam(..) => true,
        App(a, b) => has_graph(a, n - 1) || has_graph(b, n - 1),
        _ => false,
    }
}

pub(in super::super) fn candidate<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, t) = p.goal.term() else {
        return false;
    };
    if !matches!((l.as_ref(), t.as_ref()), (App(..), App(..))) || !has_graph(l, 6) {
        return false;
    }
    p.ctx.hypotheses().iter().any(|h|{
        let Forall(Set,b)=h.term() else{return false};
        let Imp(_,out)=b.as_ref() else{return false};
        let And(a,b)=out.as_ref() else{return false};
        matches!((a.as_ref(),b.as_ref()),(Eq(Set,x,_),Eq(Set,y,_)) if has_graph(x,3)&&has_graph(y,3))
    })
}
fn specialize<G: Clone + Ord>(local: &mut Local<'_, G>, b: &mut BudgetTracker) -> Option<()> {
    let count = local.pool.facts.len();
    for h in local.ctx.hypotheses() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        let Imp(guard, tail) = body.as_ref() else {
            continue;
        };
        let App(f, domain) = guard.as_ref() else {
            continue;
        };
        if !matches!(f.as_ref(),App(_,v) if **v==Bound(0)) || !matches!(tail.as_ref(), And(..)) {
            continue;
        }
        if matches!(domain.as_ref(), App(..))
            && !matches!(tail.as_ref(),And(x,_) if matches!(x.as_ref(),Eq(Set,m,_) if has_graph(m,3)))
        {
            continue;
        }
        let id = local.pool.find(h.term())?;
        for j in 0..count {
            let fact = &local.pool.facts[j].term;
            if !matches!(fact, App(..)) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slot = [None];
            if !match_pattern(guard, fact, 1, 0, &mut slot) {
                continue;
            }
            let Some(arg) = slot[0].take() else { continue };
            let law = felix_core::instantiate_canonical(&arg, body);
            let Imp(_, out) = &law else { return None };
            let out = out.as_ref().clone();
            let src = local
                .pool
                .insert(law, FactOrigin::ForallElim(id, vec![arg]))?;
            local.pool.insert(out, FactOrigin::ImpElim(src, j))?;
        }
    }
    Some(())
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, t) = p.goal.term() else {
        return None;
    };
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut basis = Local::projected(ctx, b)?;
    specialize(&mut basis, b)?;
    let mut local = Local::from_pool(ctx, b, false, basis.pool)?;
    let options = local.equations.get(t.as_ref())?.clone();
    for (i, pr) in p.premises.iter().enumerate().rev() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n == 0 || n > 24 || steps > 52 || !matches!(out, And(..)) {
            continue;
        }
        let Some(parts) = backchain::conjuncts(out) else {
            continue;
        };
        for part in parts {
            let Eq(Set, a, c) = part else {
                continue;
            };
            if !has_graph(a, 6) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !local.matches(a, l, &mut slots, MAX_DEPTH) {
                continue;
            }
            for (rhs, _, _) in &options {
                let mut bindings = slots.clone();
                b.consume_work(1).then_some(())?;
                if !match_pattern(c, rhs, n, 0, &mut bindings) {
                    continue;
                }
                local.bind_from_equalities(pr.fact.term(), &mut bindings, b)?;
                let mut rule = pr.fact.term();
                for _ in 0..n {
                    let Forall(Set, body) = rule else { return None };
                    rule = body;
                }
                while let Imp(g, body) = rule {
                    rule = body;
                    let Eq(Set, name, value) = g.as_ref() else {
                        continue;
                    };
                    let Bound(k) = name.as_ref() else {
                        continue;
                    };
                    if *k >= n || bindings[n - k - 1].is_some() {
                        continue;
                    }
                    let free = felix_core::canonical_free_indices_with(
                        &mut || b.consume_work(1).then_some(()).ok_or(()),
                        value,
                    )
                    .ok()?;
                    if !free.iter().all(|&j| j < n && bindings[n - j - 1].is_some()) {
                        continue;
                    }
                    let args = bindings
                        .iter()
                        .map(|x| x.as_ref().unwrap_or(l.as_ref()).clone())
                        .collect::<Vec<_>>();
                    bindings[n - k - 1] = Some(instantiate_many(value, &args));
                }
                let Some(args) = bindings.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(steps).then_some(())?;
                let mark = r.checkpoint();
                let mut prove = || {
                    let src = r.use_premise_in(ctx, i).ok()?;
                    let bundle =
                        backchain::apply_with(ctx, src, steps, args.iter().cloned(), r, |g, r| {
                            if let Some(pf) = local.known(g, r) {
                                return Some(pf);
                            }
                            let Eq(Set, x, y) = g else {
                                return None;
                            };
                            if local.compatible(x, y, MAX_DEPTH) {
                                return local.congruence(x, y, r);
                            }
                            let aliases = local.equations.get(x.as_ref())?.clone();
                            for (v, _, _) in &aliases {
                                if local.compatible(v, y, MAX_DEPTH) {
                                    let first = local.congruence(x, v, r)?;
                                    let second = local.congruence(v, y, r)?;
                                    return r.prove_trans_in(ctx, first, second).ok();
                                }
                            }
                            None
                        })?;
                    let goal = instantiate_many(part, &args);
                    let pf = backchain::project(ctx, bundle, &goal, r)?;
                    let Eq(Set, x, y) = &goal else { return None };
                    let left = local.congruence(l, x, r)?;
                    let right = local.congruence(y, t, r)?;
                    let start = r.prove_trans_in(ctx, left, pf).ok()?;
                    r.prove_trans_in(ctx, start, right).ok()
                };
                if let Some(pf) = prove() {
                    return Some(pf);
                }
                r.rollback(mark);
                local.discard_cache();
            }
        }
    }
    None
}
