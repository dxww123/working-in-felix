//! An endomorphism contract may be defined by a conjunction of typing
//! obligations and pointwise equations. Prove all fields, even when only
//! the last equation needs algebraic rewriting.
use super::*;
use CoreType::Prop;
#[cfg(test)]
mod tests;

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let App(first, _) = p.goal.term() else {
        return false;
    };
    let App(second, codomain) = first.as_ref() else {
        return false;
    };
    let App(third, domain) = second.as_ref() else {
        return false;
    };
    let App(head, map) = third.as_ref() else {
        return false;
    };
    if codomain != domain
        || !matches!(head.as_ref(), Term::Global(_))
        || !p.ctx.hypotheses().iter().any(|h| {
            let Eq(Set, name, rhs) = h.term() else {
                return false;
            };
            name == map
                && matches!(rhs.as_ref(), App(_, f) if matches!(f.as_ref(), Term::Lam(Set, _)))
        })
    {
        return false;
    }
    p.premises.iter().any(|pr| {
        let Eq(Prop, l, r) = conclusion(pr.fact.term()).2 else {
            return false;
        };
        l.application_spine().0 == head.as_ref() && matches!(r.as_ref(), And(..))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, pr) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        let Eq(Prop, l, _) = out else {
            continue;
        };
        if steps != n || n > MAX_DEPTH {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !match_pattern(l, goal, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let rule = r.use_premise_in(ctx, i).ok()?;
        let iff = backchain::apply_with(ctx, rule, steps, args.into_iter(), r, |_, _| None)?;
        let Eq(Prop, _, body) = iff.statement().term() else {
            return None;
        };
        let fields = prove(ctx, body, b, r, MAX_DEPTH)?;
        let inv = r.prove_symm_in(ctx, iff).ok()?;
        return r.prove_eq_mp(inv, fields).ok();
    }
    None
}

fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    match goal {
        And(l, t) => {
            let x = prove(ctx, l, b, r, depth - 1)?;
            let y = prove(ctx, t, b, r, depth - 1)?;
            r.prove_and_intro(x, y).ok()
        }
        Forall(Set, body) => {
            let pf = prove(&ctx.extend_binder(Set), body, b, r, depth - 1)?;
            r.prove_forall_intro_in(ctx, Set, pf).ok()
        }
        Imp(g, body) => {
            let h = ctx.scoped_term(g).ok()?;
            let pf = prove(&ctx.extend_hypothesis(h.clone()), body, b, r, depth - 1)?;
            r.prove_imp_intro(h, pf).ok()
        }
        App(..) => {
            let mut local = Local::projected(ctx, b)?;
            if let Some(pf) = inverse_graph::closure(&mut local, goal, b, r) {
                return Some(pf);
            }
            for (i, pr) in r.premises().iter().enumerate() {
                let (n, steps, out) = conclusion(pr.fact.term());
                if steps != n + 1 || n > MAX_DEPTH || !matches!(out, App(..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !local.matches(out, goal, &mut slots, MAX_DEPTH) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(steps).then_some(())?;
                let mark = r.checkpoint();
                let rule = r.use_premise_in(ctx, i).ok()?;
                let Some(pf) =
                    backchain::apply_with(ctx, rule, steps, args.into_iter(), r, |g, r| {
                        prove(ctx, g, b, r, depth - 1)
                    })
                else {
                    r.rollback(mark);
                    continue;
                };
                let eq = local.congruence(pf.statement().term(), goal, r)?;
                return r.prove_eq_mp(eq, pf).ok();
            }
            None
        }
        Eq(Set, l, right) => {
            let App(map, _) = l.as_ref() else {
                return None;
            };
            let mut local = Local::projected(ctx, b)?;
            compare(&mut local, l, right, map, b, r)
        }
        _ => None,
    }
}

// For ∀M R. module M R → ∀x y ... the first guard mentions the
// outer binders only. Filling its slots in the full binder list would
// confuse the ring with one of the pointwise arguments.
pub(super) fn rewrite<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in r.premises().iter().enumerate() {
        let rule = p.fact.term();
        let (n, steps, out) = conclusion(rule);
        let Eq(Set, l, _) = out else {
            continue;
        };
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        let (outer, body) = strip_foralls(rule);
        let k = outer.len();
        // Use this path only for a hidden parameter anchored by at
        // least one argument from the same outer quantifier block.
        if k < 2 || k >= n || !matches!(body, Imp(..)) {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !match_pattern(l, t, n, 0, &mut slots) {
            continue;
        }
        if slots[..k].iter().all(Option::is_none)
            || slots[..k].iter().all(Option::is_some)
            || local.bind_from_atoms(rule, &mut slots[..k], b).is_none()
        {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let mark = r.checkpoint();
        let src = r.use_premise_in(local.ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(local.ctx, src, steps, args.into_iter(), r, |g, r| {
                local.guard(g, b, r, MAX_DEPTH)
            })
        {
            return Some(pf);
        }
        r.rollback(mark);
        local.discard_cache();
    }
    None
}
