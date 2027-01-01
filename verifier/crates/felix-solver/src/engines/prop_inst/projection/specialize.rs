//! Specialize a local quantified definition at an existing witness, or
//! apply the resulting rule to a conjunction. Recover erased arguments
//! from structured guards, then check every guard after specialization.
use super::*;
use matching::match_trigger;
use CoreType::{Prop, Set};
use Term::{And, App, Eq, Forall, Imp};
#[cfg(test)]
mod tests;

fn definition<G>(term: &Term<G>) -> Option<(&Term<G>, &Term<G>, bool)> {
    let Forall(Set, body) = term else {
        return None;
    };
    let Eq(Prop, l, r) = body.as_ref() else {
        return None;
    };
    for (guard, pair, rev) in [(l, r, false), (r, l, true)] {
        let (App(..), And(a, b)) = (guard.as_ref(), pair.as_ref()) else {
            continue;
        };
        if [a, b]
            .iter()
            .any(|t| matches!(t.as_ref(), Forall(Set,x) if matches!(x.as_ref(),Forall(Set,_))))
        {
            return Some((guard, pair, rev));
        }
    }
    None
}

fn pair<G>(term: &Term<G>) -> bool {
    matches!(term,And(a,b) if matches!(a.as_ref(),App(..)) && matches!(b.as_ref(),App(..)))
}

fn rule<G>(mut t: &Term<G>) -> Option<(usize, &Term<G>, &Term<G>)> {
    let mut n = 0;
    while let Forall(Set, body) = t {
        n += 1;
        if n > MAX_DEPTH {
            return None;
        }
        t = body;
    }
    let Imp(input, output) = t else { return None };
    if n < 2
        || !matches!(input.as_ref(),And(a,b) if matches!(a.as_ref(),And(..)) || matches!(b.as_ref(),And(..)))
        || !pair(output)
    {
        return None;
    }
    Some((n, input, output))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let hs = p.ctx.hypotheses();
    if hs.len() > 96 {
        return false;
    }
    match p.goal.term() {
        Forall(Set, x) if matches!(x.as_ref(), Forall(Set, _)) => {
            hs.iter().any(|h| definition(h.term()).is_some())
        }
        t if pair(t) => hs.iter().any(|h| rule(h.term()).is_some()),
        _ => false,
    }
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let goal = p.goal.term();
    let hs = ctx.hypotheses();
    b.consume_work(hs.len()).then_some(())?;
    if matches!(goal, Forall(..)) {
        // Match the projected law under its own binders. A witness may use
        // the ambient context, never the law's locally quantified variables.
        for (i, h) in hs.iter().enumerate() {
            let Some((input, And(x, y), rev)) = definition(h.term()) else {
                continue;
            };
            for out in [x, y] {
                if !matches!(out.as_ref(), Forall(..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = [None];
                if !match_trigger(out, goal, &mut slots, b)? {
                    continue;
                }
                let Some(arg) = slots[0].take() else { continue };
                b.consume_work(4).then_some(())?;
                let mut local = Local::projected(ctx, b)?;
                let fact = felix_core::instantiate_canonical(&arg, input);
                let mark = r.checkpoint();
                let Some(guard) = local.known(&fact, r) else {
                    r.rollback(mark);
                    continue;
                };
                let src = r.use_hypothesis_in(ctx, i).ok()?;
                let mut eq = r.prove_forall_elim(src, ctx.scoped_term(&arg).ok()?).ok()?;
                if rev {
                    eq = r.prove_symm_in(ctx, eq).ok()?;
                }
                let pair = r.prove_eq_mp(eq, guard).ok()?;
                return backchain::project(ctx, pair, goal, r);
            }
        }
        return None;
    }
    let mut facts = vec![];
    for h in hs {
        let Some(parts) = backchain::conjuncts(h.term()) else {
            continue;
        };
        b.consume_work(parts.len().saturating_sub(1))
            .then_some(())?;
        facts.extend(parts);
        if facts.len() > 128 {
            return None;
        }
    }
    let mut local = Local::projected(ctx, b)?;
    for (i, h) in hs.iter().enumerate() {
        let Some((n, input, out)) = rule(h.term()) else {
            continue;
        };
        let mut slots = vec![None; n];
        b.consume_work(1).then_some(())?;
        if !match_trigger(out, goal, &mut slots, b)? {
            continue;
        }
        let Some(args) = complete(input, slots, &facts, b) else {
            continue;
        };
        let mark = r.checkpoint();
        let src = r.use_hypothesis_in(ctx, i).ok()?;
        b.consume_work(n + 1).then_some(())?;
        if let Some(pf) = backchain::apply_with(ctx, src, n + 1, args.into_iter(), r, |t, r| {
            prove(&mut local, t, b, r, 32)
        }) {
            if pf.statement().term() == goal {
                return Some(pf);
            }
        }
        local.discard_cache();
        r.rollback(mark);
    }
    None
}

fn complete<G: Clone + Ord>(
    input: &Term<G>,
    mut slots: Vec<Option<Term<G>>>,
    facts: &[&Term<G>],
    b: &mut BudgetTracker,
) -> Option<Vec<Term<G>>> {
    let n = slots.len();
    let mut guards = backchain::conjuncts(input)?;
    b.consume_work(guards.len()).then_some(())?;
    // A guard f(x)=f(a) may hold by reflexivity. The rigid side must
    // have no references to the parameters that are being inferred.
    for guard in &guards {
        let Eq(Set, l, r) = guard else { continue };
        for (pat, rigid) in [(l, r), (r, l)] {
            if !matches!(pat.as_ref(), App(..)) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            if contains_bound_below(rigid, n) {
                continue;
            }
            let mut next = slots.clone();
            if match_trigger(pat, &unshift_canonical(n, 0, rigid), &mut next, b)? {
                slots = next;
                break;
            }
        }
    }
    // Prefer quantified laws and definitions over ambiguous membership
    // tests. Longer application patterns often fix otherwise hidden inputs.
    guards.sort_by_cached_key(|t| {
        let priority = match t {
            Forall(..) => 0,
            Eq(..) => 1,
            _ => 2,
        };
        (priority, std::cmp::Reverse(prop_term_size_bounded(t, 64)))
    });
    for guard in guards {
        if slots.iter().all(Option::is_some) {
            break;
        }
        for &fact in facts {
            if std::mem::discriminant(guard) != std::mem::discriminant(fact) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut next = slots.clone();
            if match_trigger(guard, fact, &mut next, b)? {
                slots = next;
                break;
            }
        }
    }
    slots.into_iter().collect()
}

fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let And(a, c) = goal {
        let pa = prove(local, a, b, r, depth - 1)?;
        let pc = prove(local, c, b, r, depth - 1)?;
        return r.prove_and_intro(pa, pc).ok();
    }
    if let Eq(Set, a, c) = goal {
        if local.compatible(a, c, MAX_DEPTH) {
            return local.congruence(a, c, r);
        }
        if let Some(pf) = local.bridge_alias(a, c, r) {
            return Some(pf);
        }
        if let Some(pf) = local.bridge_alias(c, a, r) {
            return r.prove_symm_in(local.ctx, pf).ok();
        }
    }
    local.known(goal, r)
}
