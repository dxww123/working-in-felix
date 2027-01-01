//! Evaluate a graph obtained by projecting a component of a composite
//! structure. Every step, including the graph domain, uses proved laws.
use super::*;
use felix_core::instantiate_canonical;
use CoreType::Set;
use Term::{And, App, Eq, Lam};
fn eligible<G: Clone + Ord>(p: &SolverProblem<'_, G>, left: &Term<G>) -> bool {
    let App(call, _) = left else {
        return false;
    };
    let App(_, op) = call.as_ref() else {
        return false;
    };
    let App(field, name) = op.as_ref() else {
        return false;
    };
    if !matches!(name.as_ref(), Term::Bound(_) | Term::Global(_)) {
        return false;
    }
    p.premises.iter().any(|pr|{
        let (n,steps,out)=conclusion(pr.fact.term());
        if n==0||steps!=n||!matches!(out,And(..)){return false;}
        backchain::conjuncts(out).is_some_and(|parts|parts.iter().any(|part|
            matches!(part,Eq(Set,l,_) if matches!(l.as_ref(),App(f,x) if field==f&&matches!(x.as_ref(),App(..)))))
        )
    })&&p.ctx.hypotheses().iter().any(|h|matches!(h.term(),Eq(Set,l,t) if l==name&&matches!(t.as_ref(),App(..))))
}
pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, t) = p.goal.term() else {
        return false;
    };
    p.premises.len() <= MAX_RULES
        && p.ctx.hypotheses().len() <= 96
        && (eligible(p, l) || eligible(p, t))
}
fn value<G>(pf: &BuiltProof<G>) -> Option<&Term<G>> {
    let Eq(Set, _, v) = pf.statement().term() else {
        return None;
    };
    Some(v)
}
pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, x, y) = p.goal.term() else {
        return None;
    };
    let ctx = p.ctx;
    let (left, right, flip) = if eligible(p, x) {
        (x, y, false)
    } else {
        (y, x, true)
    };
    let App(call, arg) = left.as_ref() else {
        return None;
    };
    let App(eval, op) = call.as_ref() else {
        return None;
    };
    let App(field, name) = op.as_ref() else {
        return None;
    };
    let mut local = Local::projected(ctx, b)?;
    let def = local.direct(name, r)?;
    let expanded = App(field.clone(), value(&def)?.clone().into());
    let fixed = r.prove_refl(&ctx.scoped_term(field).ok()?).ok()?;
    let step = r.prove_cong_app(fixed, def).ok()?;
    let selected = project(ctx, &expanded, b, r)?;
    let change = r.prove_trans_in(ctx, step, selected).ok()?;
    let graph = local.apply(value(&change)?, b, r, true)?;
    let whole = r.prove_trans_in(ctx, change, graph).ok()?;
    let fixed = r.prove_refl(&ctx.scoped_term(eval).ok()?).ok()?;
    let operation = r.prove_cong_app(fixed, whole).ok()?;
    let fixed = r.prove_refl(&ctx.scoped_term(arg).ok()?).ok()?;
    let application = r.prove_cong_app(operation, fixed).ok()?;
    let compute = local.apply(value(&application)?, b, r, true)?;
    let start = r.prove_trans_in(ctx, application, compute).ok()?;
    // Some applications are already beta-contracted during instantiation.
    let raw = value(&start)?;
    let result = match raw {
        App(f, a) if matches!(f.as_ref(), Lam(Set, ..)) => {
            let Lam(_, body) = f.as_ref() else {
                return None;
            };
            if prop_term_size_bounded(body, 512) > 512 || prop_term_size_bounded(a, 256) > 256 {
                return None;
            }
            instantiate_canonical(a, body)
        }
        _ => raw.clone(),
    };
    if prop_term_size_bounded(&result, 1024) > 1024 {
        return None;
    }
    let expected = Eq(Set, left.clone(), result.clone().into());
    let proof = r
        .prove_convert_in(ctx, start, &ctx.scoped_term(&expected).ok()?)
        .ok()?;
    let finish = align(&mut local, &result, right, b, r, MAX_DEPTH)?;
    let full = r.prove_trans_in(ctx, proof, finish).ok()?;
    if flip {
        r.prove_symm_in(ctx, full).ok()
    } else {
        Some(full)
    }
}
fn project<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, pr) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n == 0 || n > MAX_DEPTH || steps != n || !matches!(out, And(..)) {
            continue;
        }
        for part in backchain::conjuncts(out)? {
            let Eq(Set, l, _) = part else {
                continue;
            };
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !match_pattern(l, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(n).then_some(())?;
            let selected = instantiate_many(part, &args);
            let src = r.use_premise_in(ctx, i).ok()?;
            let pf = backchain::apply_with(ctx, src, n, args.into_iter(), r, |_, _| None)?;
            return backchain::project(ctx, pf, &selected, r);
        }
    }
    None
}
fn align<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    l: &Term<G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let Some(pf) = local
        .congruence(l, t, r)
        .or_else(|| local.bridge_alias(l, t, r))
    {
        return Some(pf);
    }
    let (App(f, x), App(g, y)) = (l, t) else {
        return None;
    };
    let a = align(local, f, g, b, r, depth - 1)?;
    let c = align(local, x, y, b, r, depth - 1)?;
    r.prove_cong_app(a, c).ok()
}

#[cfg(test)]
mod tests {
    use super::super::super::test_support::check_using;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};
    use Term::{Bound, Global};
    #[test]
    fn evaluating_a_projected_graph_requires_its_domain_and_component_laws() {
        let arrow = CoreType::arrow;
        let types = GlobalTyping::from_lookup(move |i: &u32| {
            Some(match i {
                10..=13 => arrow(Set, arrow(Set, Set)),
                14 => arrow(Set, Set),
                15 => arrow(Set, arrow(arrow(Set, Set), Set)),
                _ => Set,
            })
        });
        let app = Term::app;
        let bin = |op, x, y| app(app(Global(op), x), y);
        let mem = |x, d| app(app(Term::Intrinsic(CoreIntrinsicTag::Member), x), d);
        let all = |t| Term::forall(Set, t);
        let eq = |x, y| Term::eq_term(Set, x, y);
        let at = |f, x| bin(10, f, x);
        let combine = |x, y| bin(11, x, y);
        let compose = |f, g| bin(12, f, g);
        let field = |f| app(Global(14), f);
        let domain = Global(4);
        let point = Global(5);
        let make = all(all(Term::and(
            eq(Bound(0), Bound(0)),
            eq(
                field(compose(Bound(1), Bound(0))),
                bin(13, Bound(1), Bound(0)),
            ),
        )));
        let body = combine(at(Bound(2), Bound(0)), at(Bound(1), Bound(0)));
        let graph = all(all(eq(
            bin(13, Bound(1), Bound(0)),
            bin(15, domain.clone(), Term::lam(Set, body)),
        )));
        let eval = all(Term::forall(
            arrow(Set, Set),
            all(Term::imp(
                mem(Bound(0), Bound(2)),
                eq(
                    at(bin(15, Bound(2), Bound(1)), Bound(0)),
                    app(Bound(1), Bound(0)),
                ),
            )),
        ));
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
        for h in [
            eq(Global(1), compose(Global(2), Global(3))),
            eq(Global(2), Global(7)),
            eq(at(Global(7), point.clone()), Global(8)),
            eq(at(Global(3), point.clone()), Global(9)),
        ] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
        }
        let full = ctx.extend_hypothesis(ctx.scoped_term(&mem(point.clone(), domain)).unwrap());
        let laws = [("projection", make), ("graph", graph), ("evaluation", eval)];
        let left = at(field(Global(1)), point);
        let right = combine(Global(8), Global(9));
        let goal = eq(left.clone(), right.clone());
        let reverse = eq(right, left.clone());
        let wrong = eq(left, combine(Global(9), Global(8)));
        let prove = |ctx, laws, goal, n| {
            check_using(ctx, laws, goal, n, |p, b, r, w| {
                if !relevant(p) {
                    return None;
                }
                attempt(b, r, w, |b, r| derive(p, b, r))
            })
        };
        assert!(prove(&full, &laws, &goal, 2048));
        assert!(prove(&full, &laws, &reverse, 2048));
        assert!(!prove(&ctx, &laws, &goal, 2048));
        assert!(!prove(&full, &laws[..2], &goal, 2048));
        assert!(!prove(&full, &laws[1..], &goal, 2048));
        assert!(!prove(&full, &laws, &wrong, 2048));
        assert!(!prove(&full, &laws, &goal, 2));
    }
}
