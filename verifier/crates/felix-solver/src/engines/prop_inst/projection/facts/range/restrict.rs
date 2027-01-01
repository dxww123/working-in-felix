//! Restrict a universal condition in a locally defined family of sets.
//! Both uses of the membership law and the inclusion need explicit proofs.
use super::*;
use felix_core::instantiate_canonical;
use Term::{Bound, Lam};

pub(in super::super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Some((_, App(f, _))) = member(p.goal.term()) else {
        return false;
    };
    if !matches!(f.as_ref(), Bound(_))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    p.ctx.hypotheses().iter().any(|hyp|{
        matches!(hyp.term(),Eq(CoreType::Arrow(..),g,d) if f==g && matches!(d.as_ref(),Lam(Set,_)))
    })
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let goal = p.goal.term();
    let (x, App(f, arg)) = member(goal)? else {
        return None;
    };
    let (def,_) =p.ctx.hypotheses().iter().enumerate().find(|(_,h)|matches!(h.term(),Eq(CoreType::Arrow(..),g,d) if f==g && matches!(d.as_ref(),Lam(Set,_))))?;
    let ctx = p.ctx;
    let target = unfold(ctx, def, goal, b, r)?;
    let Eq(Prop, _, rhs) = target.statement().term() else {
        return None;
    };
    let And(base, all) = rhs.as_ref() else {
        return None;
    };
    let Forall(Set, body) = all.as_ref() else {
        return None;
    };
    let Imp(guard, out) = body.as_ref() else {
        return None;
    };
    for (id, h) in ctx.hypotheses().iter().enumerate() {
        let Some((y, App(g, other))) = member(h.term()) else {
            continue;
        };
        if x != y || f != g || arg == other {
            continue;
        }
        let mark = r.checkpoint();
        let mut run = || {
            let rule = unfold(ctx, def, h.term(), b, r)?;
            let Eq(Prop, _, source) = rule.statement().term() else {
                return None;
            };
            let And(known, condition) = source.as_ref() else {
                return None;
            };
            let Forall(Set, step) = condition.as_ref() else {
                return None;
            };
            let Imp(old_guard, end) = step.as_ref() else {
                return None;
            };
            if known != base || end != out {
                return None;
            }
            let fact = r.use_hypothesis_in(ctx, id).ok()?;
            let pair = r.prove_eq_mp(rule.clone(), fact).ok()?;
            let left = r.prove_and_left(pair.clone()).ok()?;
            let right = r.prove_and_right(pair).ok()?;
            let assumption = right.statement().clone();
            let ext = ctx.extend_hypothesis(assumption.clone());
            let scope = ext.extend_binder(Set);
            let input = scope.scoped_term(guard).ok()?;
            let child = scope.extend_hypothesis(input.clone());
            let mut local = Local::projected(&child, b)?;
            let have = local.through_inclusion(old_guard, b, r)?;
            let general = r.use_hypothesis_in(&child, 1).ok()?;
            let step = r
                .prove_forall_elim(general, child.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let done = r.prove_imp_elim(step, have).ok()?;
            let arrow = r.prove_imp_intro(input, done).ok()?;
            let all = r.prove_forall_intro_in(&ext, Set, arrow).ok()?;
            let arrow = r.prove_imp_intro(assumption, all).ok()?;
            let restricted = r.prove_imp_elim(arrow, right).ok()?;
            let both = r.prove_and_intro(left, restricted).ok()?;
            let back = r.prove_symm_in(ctx, target.clone()).ok()?;
            r.prove_eq_mp(back, both).ok()
        };
        if let Some(pf) = run() {
            return Some(pf);
        }
        r.rollback(mark);
    }
    None
}

fn unfold<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    id: usize,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let App(mem, set) = goal else {
        return None;
    };
    let App(f, arg) = set.as_ref() else {
        return None;
    };
    let Eq(_, head, def) = ctx.hypotheses().get(id)?.term() else {
        return None;
    };
    let Lam(Set, body) = def.as_ref() else {
        return None;
    };
    if f != head
        || !b.consume_work(10)
        || prop_term_size_bounded(goal, 256) > 256
        || prop_term_size_bounded(body, 256) > 256
    {
        return None;
    }
    let expanded = Term::app(mem.as_ref().clone(), instantiate_canonical(arg, body));
    if prop_term_size_bounded(&expanded, 512) > 512 {
        return None;
    }
    let eq = r.use_hypothesis_in(ctx, id).ok()?;
    let at = r.prove_refl(&ctx.scoped_term(arg).ok()?).ok()?;
    let applied = r.prove_cong_app(eq, at).ok()?;
    let fixed = r.prove_refl(&ctx.scoped_term(mem).ok()?).ok()?;
    let lifted = r.prove_cong_app(fixed, applied).ok()?;
    let step = Eq(Prop, goal.clone().into(), expanded.clone().into());
    let lifted = r
        .prove_convert_in(ctx, lifted, &ctx.scoped_term(&step).ok()?)
        .ok()?;
    let mut local = Local::projected(ctx, b)?;
    let rule = local.characterization_where(&expanded, b, r, |t| matches!(t, And(..)))?;
    let Eq(Prop, l, rhs) = rule.statement().term() else {
        return None;
    };
    let And(base, pred) = rhs.as_ref() else {
        return None;
    };
    if l.as_ref() != &expanded {
        return None;
    }
    let condition = match pred.as_ref() {
        App(fun, x) => {
            let Lam(Set, body) = fun.as_ref() else {
                return None;
            };
            instantiate_canonical(x, body)
        }
        Forall(..) => pred.as_ref().clone(),
        _ => return None,
    };
    let out = Eq(
        Prop,
        goal.clone().into(),
        And(base.clone(), condition.into()).into(),
    );
    let iff = r.prove_trans_in(ctx, lifted, rule).ok()?;
    r.prove_convert_in(ctx, iff, &ctx.scoped_term(&out).ok()?)
        .ok()
}

#[cfg(test)]
mod tests {
    use super::super::super::super::super::test_support::check;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};
    use Term::Global;
    #[test]
    fn narrowing_requires_the_domain_relation_and_both_definitions() {
        let arrow = CoreType::arrow;
        let types = GlobalTyping::from_lookup(move |id: &u32| {
            Some(match id {
                77 => arrow(Set, arrow(arrow(Set, Prop), Set)),
                81 | 82 => arrow(Set, arrow(Set, Prop)),
                _ => Set,
            })
        });
        let app = Term::app;
        let bin = |op, x, y| app(app(Global(op), x), y);
        let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
        let all = |t| Term::forall(Set, t);
        let def = Term::eq_term(
            arrow(Set, Set),
            Bound(0),
            Term::lam(
                Set,
                bin(
                    77,
                    Global(1),
                    Term::lam(
                        Set,
                        all(Term::imp(
                            mem(Bound(0), Bound(2)),
                            bin(82, Bound(1), Bound(0)),
                        )),
                    ),
                ),
            ),
        );
        let restrict = all(all(Term::eq_term(
            Prop,
            bin(81, Bound(1), Bound(0)),
            all(Term::imp(mem(Bound(0), Bound(2)), mem(Bound(0), Bound(1)))),
        )));
        let separate = all(Term::forall(
            arrow(Set, Prop),
            all(Term::eq_term(
                Prop,
                mem(Bound(0), bin(77, Bound(2), Bound(1))),
                Term::and(mem(Bound(0), Bound(2)), app(Bound(1), Bound(0))),
            )),
        ));
        let laws = [("separate", separate), ("inclusion", restrict)];
        let goal = mem(Global(2), app(Bound(0), Global(3)));
        let old = mem(Global(2), app(Bound(0), Global(4)));
        let base =
            ProofContext::root(checked_foundation().unwrap(), types).extend_binder(arrow(Set, Set));
        let given =
            |ctx: &ProofContext<u32>, term| ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap());
        let ctx = given(&given(&base, def), old);
        let wrong = given(&ctx, bin(81, Global(4), Global(3)));
        let full = given(&ctx, bin(81, Global(3), Global(4)));
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&wrong, &laws, &goal, 2048));
        assert!(!check(&full, &laws[..1], &goal, 2048));
        assert!(!check(&full, &laws[1..], &goal, 2048));
        assert!(!check(&full, &laws, &goal, 2));
    }
}
