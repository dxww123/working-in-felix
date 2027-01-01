//! Pull a negative predicate back from a characterized image to its
//! domain. A smaller domain must be justified by a separate rule.
use super::*;
use crate::engines::patterns::substitution::build_leibniz_pred;
use felix_core::{instantiate_canonical, shift_canonical};
use Term::{Bound, Lam};
fn guard<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let Forall(Set, body) = t else {
        return None;
    };
    let Imp(input, output) = body.as_ref() else {
        return None;
    };
    let (Bound(0), _) = member(input)? else {
        return None;
    };
    Some((input, output))
}

pub(in super::super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    let Some(first) = guard(p.goal.term()) else {
        return false;
    };
    let (input, out) = guard(first.1).unwrap_or(first);
    matches!(out, Not(_))
        && matches!(member(input), Some((_, App(..))))
        && p.ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(),Not(x) if matches!(x.as_ref(),Exists(Set,_))))
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(6).then_some(())?;
    if let Some((input, out)) = guard(goal) {
        let scope = ctx.extend_binder(Set);
        let hyp = scope.scoped_term(input).ok()?;
        let child = scope.extend_hypothesis(hyp.clone());
        let pf = derive(&child, out, b, r)?;
        let arrow = r.prove_imp_intro(hyp, pf).ok()?;
        return r.prove_forall_intro_in(ctx, Set, arrow).ok();
    }
    let Not(_) = goal else {
        return None;
    };
    let input = ctx.hypotheses().first()?.term();
    let mut local = Local::projected(ctx, b)?;
    let App(mem, set) = input else {
        return None;
    };
    let App(_, arg) = set.as_ref() else {
        return None;
    };
    let mut source = input.clone();
    let mut fact = r.use_hypothesis_in(ctx, 0).ok()?;
    // A family indexed by an outer variable may be defined only on
    // that variable's guarded domain.
    for (id, h) in ctx.hypotheses().iter().enumerate() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        if !matches!(body.as_ref(),Imp(_,rhs) if matches!(rhs.as_ref(),Eq(Set,..))) {
            continue;
        }
        b.consume_work(2).then_some(())?;
        let Imp(cond, law) = &instantiate_canonical(arg, body) else {
            continue;
        };
        let Eq(Set, left, right) = law.as_ref() else {
            continue;
        };
        if left != set {
            continue;
        }
        let Some(have) = local.known(cond, r) else {
            continue;
        };
        let all = r.use_hypothesis_in(ctx, id).ok()?;
        let rule = r.prove_forall_elim(all, ctx.scoped_term(arg).ok()?).ok()?;
        let eq = r.prove_imp_elim(rule, have).ok()?;
        let fixed = r.prove_refl(&ctx.scoped_term(mem).ok()?).ok()?;
        let change = r.prove_cong_app(fixed, eq).ok()?;
        fact = r.prove_eq_mp(change, fact).ok()?;
        source = App(mem.clone(), right.clone());
        break;
    }
    let rule = local.characterization_where(&source, b, r, |t| matches!(t, Exists(Set, ..)))?;
    let Eq(Prop, l, _) = rule.statement().term() else {
        return None;
    };
    if l.as_ref() != &source {
        return None;
    }
    let image = r.prove_eq_mp(rule, fact).ok()?;
    let Exists(Set, body) = image.statement().term() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(body).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let pf = exclude(&child, &shift_canonical(1, 0, goal), b, r)?;
    let branch = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_exists_elim_in(ctx, image, ctx.scoped_term(goal).ok()?, branch)
        .ok()
}

fn exclude<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Not(atom) = goal else {
        return None;
    };
    let And(input, eq) = ctx.hypotheses().first()?.term() else {
        return None;
    };
    let Eq(Set, y, raw) = eq.as_ref() else {
        return None;
    };
    if prop_term_size_bounded(atom, 256) > 256 || prop_term_size_bounded(raw, 256) > 256 {
        return None;
    }
    let pred = build_leibniz_pred(atom, y)?;
    let value = match raw.as_ref() {
        App(f, x) => match f.as_ref() {
            Lam(Set, body) => instantiate_canonical(x, body),
            _ => raw.as_ref().clone(),
        },
        _ => raw.as_ref().clone(),
    };
    let result = instantiate_canonical(&value, &pred);
    let assumption = ctx.scoped_term(atom).ok()?;
    let child = ctx.extend_hypothesis(assumption.clone());
    for (id, h) in ctx.hypotheses().iter().enumerate() {
        let Not(t) = h.term() else {
            continue;
        };
        let Exists(Set, body) = t.as_ref() else {
            continue;
        };
        b.consume_work(3).then_some(())?;
        let And(guard, output) = &instantiate_canonical(&Bound(0), body) else {
            continue;
        };
        if std::mem::discriminant(output.as_ref()) != std::mem::discriminant(&result) {
            continue;
        }
        let pair = r.use_hypothesis_in(&child, 1).ok()?;
        let inside = r.prove_and_left(pair.clone()).ok()?;
        let have = if guard == input {
            inside
        } else {
            lift(&child, inside, guard, b, r)?
        };
        let eq = r.prove_and_right(pair).ok()?;
        let norm = Eq(Set, y.clone(), value.clone().into());
        let change = r
            .prove_convert_in(&child, eq, &child.scoped_term(&norm).ok()?)
            .ok()?;
        let positive = r.use_hypothesis_in(&child, 0).ok()?;
        let done = r
            .prove_subst_eq_in(&child, positive, change, &pred, &result)
            .ok()?;
        let done = if output.as_ref() == &result {
            done
        } else {
            // The pulled-back expression may use a locally defined
            // coordinate whose equation is conditional on the domain.
            let known = have.statement().clone();
            let scope = child.extend_hypothesis(known.clone());
            let mut local = Local::new(&scope, b)?;
            let eq = local.congruence(&result, output, r)?;
            let converted = r.prove_eq_mp(eq, done.weaken_hypotheses(1)).ok()?;
            let arrow = r.prove_imp_intro(known, converted).ok()?;
            r.prove_imp_elim(arrow, have.clone()).ok()?
        };
        let both = r.prove_and_intro(have, done).ok()?;
        let scope = child.extend_binder(Set);
        let exists = r
            .prove_exists_intro_in(
                &child,
                child.scoped_term(&Bound(0)).ok()?,
                scope.scoped_term(body).ok()?,
                both,
            )
            .ok()?;
        let no = r.use_hypothesis_in(&child, id + 1).ok()?;
        let contradiction = r.prove_not_elim_in(&child, exists, no).ok()?;
        return r.prove_not_intro_in(ctx, assumption, contradiction).ok();
    }
    None
}

fn lift<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    fact: BuiltProof<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, pr) in r.premises().iter().take(MAX_RULES).enumerate() {
        let (types, law) = strip_foralls(pr.fact.term());
        let Imp(a, c) = law else {
            continue;
        };
        if types.len() > MAX_DEPTH || member(a).is_none() || member(c).is_none() {
            continue;
        }
        b.consume_work(2).then_some(())?;
        let mut slots = vec![None; types.len()];
        if !match_pattern(c, goal, types.len(), 0, &mut slots)
            || !match_pattern(a, fact.statement().term(), types.len(), 0, &mut slots)
        {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let law = r.use_premise_in(ctx, i).ok()?;
        return backchain::apply_with(ctx, law, types.len() + 1, args.into_iter(), r, |g, _| {
            (g == fact.statement().term()).then(|| fact.clone())
        });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::super::super::super::test_support::check;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};
    use Term::Global;
    #[test]
    fn image_exclusion_needs_domain_projection_and_the_coordinate_equation() {
        let arrow = CoreType::arrow;
        let types = GlobalTyping::from_lookup(move |id: &u32| {
            Some(match id {
                20 => arrow(Set, arrow(arrow(Set, Set), Set)),
                21 => arrow(Set, arrow(Set, Set)),
                22 => arrow(Set, arrow(Set, Prop)),
                23..=25 => arrow(Set, Set),
                _ => Set,
            })
        });
        let app = Term::app;
        let bin = |op, x, y| app(app(Global(op), x), y);
        let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
        let all = |t| Term::forall(Set, t);
        let image = all(Term::forall(
            arrow(Set, Set),
            all(Term::eq_term(
                Prop,
                mem(Bound(0), bin(20, Bound(2), Bound(1))),
                Term::exists(
                    Set,
                    Term::and(
                        mem(Bound(0), Bound(3)),
                        Term::eq_term(Set, Bound(1), app(Bound(2), Bound(0))),
                    ),
                ),
            )),
        ));
        let project = all(all(all(Term::imp(
            mem(Bound(0), bin(21, Bound(2), Bound(1))),
            mem(Bound(0), Bound(1)),
        ))));
        let mapped = |i| app(Global(23), i);
        let condition = |x| app(Global(24), x);
        let name = |i| app(Global(25), i);
        let domain = |i| mem(i, Global(1));
        let input = bin(
            20,
            bin(21, Global(3), Global(1)),
            Term::lam(Set, mapped(Bound(0))),
        );
        let goal = all(Term::imp(
            mem(Bound(0), input),
            Not(bin(22, Bound(0), condition(Bound(0))).into()),
        ));
        let absent = Not(Term::exists(
            Set,
            Term::and(domain(Bound(0)), bin(22, mapped(Bound(0)), name(Bound(0)))),
        )
        .into());
        let law = all(Term::imp(
            domain(Bound(0)),
            Term::eq_term(Set, name(Bound(0)), condition(mapped(Bound(0)))),
        ));
        let laws = [("image", image), ("projection", project)];
        let base = ProofContext::root(checked_foundation().unwrap(), types);
        let ctx = base.extend_hypothesis(base.scoped_term(&absent).unwrap());
        let full = ctx.extend_hypothesis(ctx.scoped_term(&law).unwrap());
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&ctx, &laws, &goal, 2048));
        assert!(!check(&full, &laws[..1], &goal, 2048));
        assert!(!check(&full, &laws[1..], &goal, 2048));
        assert!(!check(&full, &laws, &goal, 2));
    }
}
