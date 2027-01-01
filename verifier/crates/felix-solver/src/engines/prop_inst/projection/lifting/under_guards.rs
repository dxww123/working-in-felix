//! An imported equivalence may hide parameters in universal guards.
//! Infer them from local projections at the same binder depth, then
//! actually prove each selected guard before specializing the theorem.
use super::*;
use matching::match_trigger;
use CoreType::Set;

#[cfg(test)]
mod tests;

fn quantified<G>(t: &Term<G>) -> bool {
    matches!(t, Eq(Prop, x, y) if matches!(x.as_ref(), Exists(Set,_) | Forall(Set,_)) &&
        matches!(y.as_ref(), Exists(Set,_) | Forall(Set,_)))
}

// Only match rules whose full set of parameters is in scope for each
// guard. An interleaved binder would change the guard's slot numbering.
fn rule<G>(mut t: &Term<G>) -> Option<(usize, usize, &Term<G>)> {
    let mut n = 0;
    while let Forall(Set, x) = t {
        n += 1;
        if n > MAX_DEPTH {
            return None;
        }
        t = x;
    }
    let mut steps = n;
    let mut universal = false;
    while let Imp(g, x) = t {
        steps += 1;
        if steps > 2 * MAX_DEPTH {
            return None;
        }
        universal |= matches!(g.as_ref(), Forall(Set, _));
        t = x;
    }
    (n > 0 && universal && quantified(t)).then_some((n, steps, t))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    quantified(p.goal.term())
        && p.ctx.hypotheses().len() <= 96
        && p.premises.len() <= MAX_RULES
        && p.premises.iter().any(|pr| rule(pr.fact.term()).is_some())
}

struct Guard<'a, G> {
    index: usize,
    source: &'a Term<G>,
    projected: Term<G>,
}

fn project<G: Clone>(t: &Term<G>, leaf: &Term<G>) -> Term<G> {
    match t {
        Forall(ty, x) => Term::forall(ty.clone(), project(x, leaf)),
        Imp(a, c) => Term::imp(a.as_ref().clone(), project(c, leaf)),
        _ => leaf.clone(),
    }
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut guards = Vec::new();
    for (index, h) in ctx.hypotheses().iter().enumerate() {
        for source in backchain::conjuncts(h.term())? {
            if !matches!(source, Forall(Set, _)) {
                continue;
            }
            let (_, steps, tail) = conclusion(source);
            if steps > MAX_DEPTH {
                continue;
            }
            for leaf in backchain::conjuncts(tail)? {
                if guards.len() >= 96 || !b.consume_work(1) {
                    return None;
                }
                guards.push(Guard {
                    index,
                    source,
                    projected: project(source, leaf),
                });
            }
        }
    }
    for (i, pr) in p.premises.iter().enumerate() {
        let Some((n, steps, out)) = rule(pr.fact.term()) else {
            continue;
        };
        let rule = pr.fact.term();
        let mut slots = vec![None; n];
        if !match_trigger(out, p.goal.term(), &mut slots, b)? {
            continue;
        }
        let mut t = rule;
        let mut found = false;
        while let Forall(Set, body) | Imp(_, body) = t {
            if let Imp(input, _) = t {
                if matches!(input.as_ref(), Forall(Set, _)) {
                    let (_, depth, tail) = conclusion(input);
                    if depth > MAX_DEPTH {
                        break;
                    }
                    for part in backchain::conjuncts(tail)? {
                        let pattern = project(input, part);
                        for guard in &guards {
                            b.consume_work(1).then_some(())?;
                            let mut next = slots.clone();
                            if match_trigger(&pattern, &guard.projected, &mut next, b)? {
                                slots = next;
                                found = true;
                                break;
                            }
                        }
                    }
                }
            }
            t = body;
        }
        if !found {
            continue;
        }
        let mut db = Local::projected(ctx, b)?;
        db.bind_from_equalities(rule, &mut slots, b)?;
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let mut trial = r.clone();
        let src = trial.use_premise_in(ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                if let Some(pf) = db.known(g, r) {
                    return Some(pf);
                }
                let (_, depth, tail) = conclusion(g);
                if depth > MAX_DEPTH || !matches!(g, Forall(Set, _)) {
                    return None;
                }
                let mut selected = Vec::new();
                for part in backchain::conjuncts(tail)? {
                    if matches!(part, Forall(..) | Imp(..)) {
                        return None;
                    }
                    let pattern = project(g, part);
                    let i = guards.iter().position(|u| u.projected == pattern)?;
                    b.consume_work(i + 1).then_some(())?;
                    selected.push(&guards[i]);
                }
                prove(&mut selected.into_iter(), ctx, g, 0, 0, b, r)
            })
        {
            if pf.statement().term() == p.goal.term() {
                *r = trial;
                return Some(pf);
            }
        }
    }
    None
}

fn prove<'a, G: Clone + Ord + 'a>(
    guards: &mut impl Iterator<Item = &'a Guard<'a, G>>,
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    vars: usize,
    hyps: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(2).then_some(())?;
    match goal {
        Forall(ty, x) => {
            let child = ctx.extend_binder(ty.clone());
            let pf = prove(guards, &child, x, vars + 1, hyps, b, r)?;
            r.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
        }
        Imp(a, c) => {
            let arg = ctx.scoped_term(a).ok()?;
            let child = ctx.extend_hypothesis(arg.clone());
            let pf = prove(guards, &child, c, vars, hyps + 1, b, r)?;
            r.prove_imp_intro(arg, pf).ok()
        }
        And(x, y) => {
            let left = prove(guards, ctx, x, vars, hyps, b, r)?;
            let right = prove(guards, ctx, y, vars, hyps, b, r)?;
            r.prove_and_intro(left, right).ok()
        }
        _ => {
            let guard = guards.next()?;
            let mut src = r.use_hypothesis_in(ctx, guard.index + hyps).ok()?;
            let term = shift_canonical(vars, 0, guard.source);
            if src.statement().term() != &term {
                src = backchain::project(ctx, src, &term, r)?;
            }
            let body = backchain::apply_with(
                ctx,
                src,
                vars + hyps,
                (0..vars).rev().map(Bound),
                r,
                |g, r| {
                    let index = ctx
                        .hypotheses()
                        .iter()
                        .take(hyps)
                        .position(|h| h.term() == g)?;
                    r.use_hypothesis_in(ctx, index).ok()
                },
            )?;
            if body.statement().term() == goal {
                Some(body)
            } else {
                backchain::project(ctx, body, goal, r)
            }
        }
    }
}
