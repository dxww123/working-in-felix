//! Type maps defined by graphs and lift pointwise inverse equations. The
//! local closure proof supplies both the input to the second evaluation
//! and the guards for the underlying inverse law.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Imp, Lam};
mod inputs;
#[cfg(test)]
mod tests;

fn inverse_body<G: std::cmp::Eq>(body: &Term<G>) -> bool {
    let Imp(_, out) = body else { return false };
    let Eq(Set, lhs, x) = out.as_ref() else {
        return false;
    };
    let App(_, inner) = lhs.as_ref() else {
        return false;
    };
    matches!(x.as_ref(), Bound(0)) && matches!(inner.as_ref(), App(_, y) if y == x)
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !matches!(p.goal.term(), And(..))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    let Some(parts) = backchain::conjuncts(p.goal.term()) else {
        return false;
    };
    let mut typed = false;
    let mut inverse = false;
    for &part in &parts {
        match part {
            App(..) => typed = true,
            Forall(Set, body) if inverse_body(body) => inverse = true,
            _ => return false,
        }
    }
    if typed && !inverse {
        // For a pure typing bundle require a visible graph definition
        // for each map and a rule with a pointwise obligation.
        return p.premises.iter().any(|pr| {
            let (_, body) = strip_foralls(pr.fact.term());
            let Imp(guard, out) = body else { return false };
            matches!(guard.as_ref(), Forall(Set, _)) && matches!(out.as_ref(), App(..))
        }) && parts.into_iter().all(|part| {
            let App(pred, _) = part else { return false };
            let App(rel, name) = pred.as_ref() else {
                return false;
            };
            matches!(rel.as_ref(), Term::Intrinsic(CoreIntrinsicTag::Member))
                && p.ctx.hypotheses().iter().any(|h| {
                    let Eq(Set, l, r) = h.term() else {
                        return false;
                    };
                    l == name
                        && matches!(r.as_ref(), App(_, f) if matches!(f.as_ref(), Lam(Set, _)))
                })
        });
    }
    typed
        && inverse
        && p.premises
            .iter()
            .any(|pr| matches!(conclusion(pr.fact.term()).2, And(..)))
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::projected(p.ctx, b)?;
    bundle(p, p.goal.term(), &mut local, b, r, MAX_DEPTH)
}

fn bundle<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    goal: &Term<G>,
    local: &mut Local<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    match goal {
        And(l, t) => {
            let x = bundle(p, l, local, b, r, depth - 1)?;
            let y = bundle(p, t, local, b, r, depth - 1)?;
            r.prove_and_intro(x, y).ok()
        }
        Forall(..) => pointwise(p, goal, b, r),
        App(..) => local
            .known(goal, r)
            .or_else(|| typed_value(Some(p), local, goal, b, r)),
        _ => None,
    }
}

fn pointwise<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = goal else {
        return None;
    };
    let Imp(guard, out) = body.as_ref() else {
        return None;
    };
    let scope = p.ctx.extend_binder(Set);
    let domain = scope.scoped_term(guard).ok()?;
    let ext = scope.extend_hypothesis(domain.clone());
    if inputs::relevant(p, out) {
        let mark = r.checkpoint();
        let mut local = Local::projected(&ext, b)?;
        if let Some(pf) = closure(&mut local, out, b, r) {
            let pf = r.prove_imp_intro(domain, pf).ok()?;
            return r.prove_forall_intro_in(p.ctx, Set, pf).ok();
        }
        r.rollback(mark);
    }
    for (i, h) in p.ctx.hypotheses().iter().enumerate() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        if !matches!(body.as_ref(),Imp(input,_) if input==guard) {
            continue;
        }
        b.consume_work(3).then_some(())?;
        let mark = r.checkpoint();
        let mut run = || {
            let src = r.use_hypothesis_in(&ext, i + 1).ok()?;
            let forall = r
                .prove_forall_elim(src, ext.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let arg = r.use_hypothesis_in(&ext, 0).ok()?;
            let evidence = r.prove_imp_elim(forall, arg).ok()?;
            let hyp = evidence.statement().clone();
            let child = ext.extend_hypothesis(hyp.clone());
            let mut local = Local::projected(&child, b)?;
            let pf = match out.as_ref() {
                App(..) => closure(&mut local, out, b, r)?,
                Eq(Set, l, x) => cancel(p, &mut local, l, x, b, r)?,
                _ => return None,
            };
            let cut = r.prove_imp_intro(hyp, pf).ok()?;
            let pf = r.prove_imp_elim(cut, evidence).ok()?;
            let pf = r.prove_imp_intro(domain.clone(), pf).ok()?;
            r.prove_forall_intro_in(p.ctx, Set, pf).ok()
        };
        if let Some(pf) = run() {
            return Some(pf);
        }
        r.rollback(mark);
    }
    None
}

pub(super) fn closure<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = local.known(goal, r) {
        return Some(pf);
    }
    let App(pred, domain) = goal else {
        return None;
    };
    let App(rel, value) = pred.as_ref() else {
        return None;
    };
    let App(f, x) = value.as_ref() else {
        return None;
    };
    let Lam(_, body) = f.as_ref() else {
        return None;
    };
    if prop_term_size_bounded(value, 1024) > 1024 {
        return None;
    }
    let actual = felix_core::instantiate_canonical(x, body);
    let target = App(Arc::new(App(rel.clone(), Arc::new(actual))), domain.clone());
    let pf = local
        .known(&target, r)
        .or_else(|| typed_value(None, local, &target, b, r))?;
    r.prove_convert_in(local.ctx, pf, &local.ctx.scoped_term(goal).ok()?)
        .ok()
}

// A previously established contract may provide the type of the entire
// argument as one conjunct, even when that argument contains a lambda.
fn projected_input<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = local.known(goal, r) {
        return Some(pf);
    }
    for h in local.ctx.hypotheses() {
        let Some(parts) = backchain::conjuncts(h.term()) else {
            continue;
        };
        for part in parts {
            if !matches!(part, Forall(Set, _)) {
                continue;
            }
            let (n, steps, body) = conclusion(part);
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH || !matches!(body, And(..)) {
                continue;
            }
            let Some(outputs) = backchain::conjuncts(body) else {
                continue;
            };
            for output in outputs {
                if !matches!(output, App(..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(output, goal, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(steps).then_some(())?;
                let mark = r.checkpoint();
                let rule = local.known(part, r)?;
                if let Some(pf) =
                    backchain::apply_with(local.ctx, rule, steps, args.into_iter(), r, |g, r| {
                        local.known(g, r)
                    })
                {
                    return backchain::project(local.ctx, pf, goal, r);
                }
                r.rollback(mark);
                local.discard_cache();
            }
        }
    }
    None
}

// At the graph level a single universal guard opens a fresh domain
// element. Within that scope only checked local inputs may feed a rule.
fn typed_value<G: Clone + Ord>(
    graph_problem: Option<&SolverProblem<'_, G>>,
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let operation = graph_problem.is_none() && inputs::operation(goal, r.premises());
    for (i, pr) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n > MAX_DEPTH
            || steps <= n
            || steps > MAX_DEPTH * 2
            || (graph_problem.is_some() && steps != n + 1)
            || !matches!(out, App(..))
        {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !local.matches(out, goal, &mut slots, MAX_DEPTH) {
            continue;
        }
        if slots.iter().any(Option::is_none)
            && (graph_problem.is_some()
                || local
                    .bind_from_atoms(pr.fact.term(), &mut slots, b)
                    .is_none())
        {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let mark = r.checkpoint();
        let rule = r.use_premise_in(local.ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(local.ctx, rule, steps, args.into_iter(), r, |g, r| {
                match graph_problem {
                    Some(p) => pointwise(p, g, b, r),
                    None if operation => {
                        inputs::derive(local, g, b, r).or_else(|| projected_input(local, g, b, r))
                    }
                    None => projected_input(local, g, b, r),
                }
            })
        {
            if pf.statement().term() == goal {
                return Some(pf);
            }
            let eq = local.congruence(pf.statement().term(), goal, r)?;
            return r.prove_eq_mp(eq, pf).ok();
        }
        r.rollback(mark);
        local.discard_cache();
    }
    None
}

fn cancel<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    local: &mut Local<'_, G>,
    lhs: &Term<G>,
    x: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let App(f, t) = lhs else {
        return None;
    };
    let ctx = local.ctx;
    let inner = local.apply(t, b, r, true)?;
    let Eq(Set, _, value) = inner.statement().term() else {
        return None;
    };
    let outer = local.apply(&App(f.clone(), value.clone()), b, r, true)?;
    let Eq(Set, _, result) = outer.statement().term() else {
        return None;
    };
    let target = Term::eq_term(Set, result.as_ref().clone(), x.clone());
    let law = project_law(p, local, &target, b, r)?;
    let refl = r.prove_refl(&ctx.scoped_term(f).ok()?).ok()?;
    let first = r.prove_cong_app(refl, inner).ok()?;
    let second = r.prove_trans_in(ctx, outer, law).ok()?;
    r.prove_trans_in(ctx, first, second).ok()
}

fn project_law<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    local: &mut Local<'_, G>,
    target: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, pr) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n > MAX_DEPTH || steps > 2 * MAX_DEPTH || !matches!(out, And(..)) {
            continue;
        }
        for part in backchain::conjuncts(out)? {
            let (k, inner, body) = conclusion(part);
            if k == 0 || k > MAX_DEPTH || inner > 2 * MAX_DEPTH {
                continue;
            }
            for selected in backchain::conjuncts(body)? {
                if !matches!(selected, Eq(Set, ..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n + k];
                if !match_pattern(selected, target, n + k, 0, &mut slots) {
                    continue;
                }
                let Some(mut args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(steps + inner).then_some(())?;
                let ys = args.split_off(n);
                let selected_rule = instantiate_many(part, &args);
                let mark = r.checkpoint();
                let run = || {
                    let source = r.use_premise_in(ctx, i).ok()?;
                    let fields =
                        backchain::apply_with(ctx, source, steps, args.into_iter(), r, |g, r| {
                            local.known(g, r)
                        })?;
                    let rule = backchain::project(ctx, fields, &selected_rule, r)?;
                    let values =
                        backchain::apply_with(ctx, rule, inner, ys.into_iter(), r, |g, r| {
                            local.known(g, r)
                        })?;
                    if values.statement().term() == target {
                        return Some(values);
                    }
                    backchain::project(ctx, values, target, r)
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                r.rollback(mark);
                local.discard_cache();
            }
        }
    }
    None
}
