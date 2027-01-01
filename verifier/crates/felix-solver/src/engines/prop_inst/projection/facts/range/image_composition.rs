//! Prove equality of a direct image and an iterated image by composing
//! witnesses. Definitions, domain equality and the pointwise equation
//! must come from the problem.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use Term::{Bound, Lam};
type Parts<'a, G> = (&'a Term<G>, &'a Term<G>, &'a Term<G>);
fn image<G>(t: &Term<G>) -> Option<Parts<'_, G>> {
    let App(op, f) = t else {
        return None;
    };
    let App(h, d) = op.as_ref() else {
        return None;
    };
    matches!(f.as_ref(), Lam(Set, ..)).then_some((h, d, f))
}
fn at<G: Clone>(f: &Term<G>, x: &Term<G>) -> Option<Term<G>> {
    let Lam(Set, body) = f else {
        return None;
    };
    Some(instantiate_canonical(x, body))
}
pub(in super::super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, x, y) = p.goal.term() else {
        return false;
    };
    let (Some((a, _, _)), Some((b, _, _))) = (image(x), image(y)) else {
        return false;
    };
    a == b && p.ctx.hypotheses().len() <= 96 && p.premises.len() <= MAX_RULES
}
pub(in super::super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, x, y) = p.goal.term() else {
        return None;
    };
    if prop_term_size_bounded(p.goal.term(), 512) > 512 {
        return None;
    }
    for (flat, nested, reverse) in [(x, y, false), (y, x, true)] {
        let mark = r.checkpoint();
        if let Some(eq) = compose(p.ctx, flat, nested, b, r) {
            return if reverse {
                r.prove_symm_in(p.ctx, eq).ok()
            } else {
                Some(eq)
            };
        }
        r.rollback(mark);
    }
    None
}
fn compose<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    flat: &Term<G>,
    nested: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (h, _, direct) = image(flat)?;
    let (_, name, outer) = image(nested)?;
    let mut local = Local::projected(ctx, b)?;
    let eq = local.image_definition(name, b, r)?;
    let Eq(Set, l, right) = eq.statement().term() else {
        return None;
    };
    if l.as_ref() != name {
        return None;
    }
    let (op, domain, _) = image(right)?;
    if h != op {
        return None;
    }
    let lhs = Term::app(Term::app(h.clone(), domain.clone()), direct.clone());
    let rhs = Term::app(Term::app(h.clone(), right.as_ref().clone()), outer.clone());
    let before = local.congruence(flat, &lhs, r)?;
    let head = r.prove_refl(&ctx.scoped_term(h).ok()?).ok()?;
    let set = r.prove_cong_app(head, eq).ok()?;
    let fun = r.prove_refl(&ctx.scoped_term(outer).ok()?).ok()?;
    let after = r.prove_cong_app(set, fun).ok()?;
    let after = r.prove_symm_in(ctx, after).ok()?;
    let target = Eq(Set, lhs.into(), rhs.into());
    for (i, pr) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n > MAX_DEPTH || steps != n + 2 || !matches!(out, Eq(Set, ..)) {
            continue;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, &target, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let rule = r.use_premise_in(ctx, i).ok()?;
        let middle = backchain::apply_with(ctx, rule, steps, args.into_iter(), r, |g, r| {
            direction(ctx, g, b, r)
        })?;
        let pf = r.prove_trans_in(ctx, before, middle).ok()?;
        return r.prove_trans_in(ctx, pf, after).ok();
    }
    None
}
impl<G: Clone + Ord> Local<'_, G> {
    fn image_definition(
        &mut self,
        name: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.direct(name, r) {
            if matches!(pf.statement().term(),Eq(Set,l,t) if l.as_ref()==name&&image(t).is_some()) {
                return Some(pf);
            }
        }
        for (i, pr) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(pr.fact.term());
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                let (extra, count, tail) = conclusion(part);
                let Eq(Set, l, t) = tail else {
                    continue;
                };
                if image(t).is_none() || n + extra > MAX_DEPTH || count > 2 * MAX_DEPTH {
                    continue;
                }
                b.consume_work(steps + count + 1).then_some(())?;
                let mut slots = vec![None; n + extra];
                if !match_pattern(l, name, n + extra, 0, &mut slots) {
                    continue;
                }
                let Some(mut args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let rest = args.split_off(n);
                let selected = instantiate_many(part, &args);
                let ctx = self.ctx;
                let theorem = r.use_premise_in(ctx, i).ok()?;
                let all =
                    backchain::apply_with(ctx, theorem, steps, args.into_iter(), r, |g, r| {
                        self.known(g, r)
                    })?;
                let pf = backchain::project(ctx, all, &selected, r)?;
                return backchain::apply_with(ctx, pf, count, rest.into_iter(), r, |g, r| {
                    self.known(g, r)
                });
            }
        }
        None
    }
}
fn direction<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = goal else {
        return None;
    };
    let Imp(input, out) = body.as_ref() else {
        return None;
    };
    let (_, from) = member(input)?;
    let (_, domain, _) = image(from)?;
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(input).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let pf = open(
        &child,
        input,
        out,
        if image(domain).is_some() { 2 } else { 1 },
        b,
        r,
    )?;
    let arrow = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_forall_intro_in(ctx, Set, arrow).ok()
}
fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    input: &Term<G>,
    goal: &Term<G>,
    depth: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(10).then_some(())?;
    let mut local = Local::projected(ctx, b)?;
    let fact = local.known(input, r)?;
    let law = local.characterization_where(input, b, r, |t| matches!(t, Exists(Set, ..)))?;
    if !matches!(law.statement().term(),Eq(Prop,l,_) if l.as_ref()==input) {
        return None;
    }
    let exists = r.prove_eq_mp(law, fact).ok()?;
    let Exists(Set, body) = exists.statement().term() else {
        return None;
    };
    let And(guard, equation) = body.as_ref() else {
        return None;
    };
    let Eq(Set, left, rhs) = equation.as_ref() else {
        return None;
    };
    let App(fun, arg) = rhs.as_ref() else {
        return None;
    };
    let value = at(fun, arg)?;
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(body).ok()?;
    let ext = scope.extend_hypothesis(hyp.clone());
    let pair = r.use_hypothesis_in(&ext, 0).ok()?;
    let inside = r.prove_and_left(pair.clone()).ok()?;
    let raw = r.prove_and_right(pair).ok()?;
    let normal = Eq(Set, left.clone(), value.into());
    let eq = r
        .prove_convert_in(&ext, raw, &ext.scoped_term(&normal).ok()?)
        .ok()?;
    let mid = ext.extend_hypothesis(eq.statement().clone());
    let child = mid.extend_hypothesis(inside.statement().clone());
    let out = shift_canonical(1, 0, goal);
    let pf = if depth == 2 {
        open(&child, guard, &out, 1, b, r)?
    } else {
        close(&child, &out, b, r)?
    };
    let imp = r.prove_imp_intro(inside.statement().clone(), pf).ok()?;
    let got = r.prove_imp_elim(imp, inside.weaken_hypotheses(1)).ok()?;
    let imp = r.prove_imp_intro(eq.statement().clone(), got).ok()?;
    let done = r.prove_imp_elim(imp, eq).ok()?;
    let branch = r.prove_imp_intro(hyp, done).ok()?;
    r.prove_exists_elim_in(ctx, exists, ctx.scoped_term(goal).ok()?, branch)
        .ok()
}

fn close<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (_, set) = member(goal)?;
    let (_, domain, _) = image(set)?;
    let mut local = Local::new(ctx, b)?;
    let witness = if let Some((_, _, f)) = image(domain) {
        at(f, &Bound(0))?
    } else {
        Bound(0)
    };
    local.insert_image(goal, &witness, b, r, 2)
}
impl<G: Clone + Ord> Local<'_, G> {
    fn insert_image(
        &mut self,
        goal: &Term<G>,
        witness: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(10) {
            return None;
        }
        let law = self.characterization_where(goal, b, r, |t| matches!(t, Exists(Set, ..)))?;
        let Eq(Prop, l, rhs) = law.statement().term() else {
            return None;
        };
        if l.as_ref() != goal {
            return None;
        }
        let Exists(Set, body) = rhs.as_ref() else {
            return None;
        };
        let And(guard, output) = &instantiate_canonical(witness, body) else {
            return None;
        };
        let inside = if let Some(pf) = self.known(guard, r) {
            pf
        } else {
            self.insert_image(guard, &Bound(0), b, r, depth - 1)?
        };
        let Eq(Set, x, raw) = output.as_ref() else {
            return None;
        };
        let App(f, arg) = raw.as_ref() else {
            return None;
        };
        let y = at(f, arg)?;
        let proof = if let Some(pf) = self.congruence(x, &y, r) {
            pf
        } else {
            let first = self.direct(x, r)?;
            let Eq(Set, left, t) = first.statement().term() else {
                return None;
            };
            if left != x {
                return None;
            }
            let last = if let Some(pf) = self.congruence(t, &y, r) {
                pf
            } else {
                // In the backward direction the intermediate witness
                // is the previously opened image element.
                let alias = self.direct(&Bound(1), r)?;
                let Eq(Set, _, v) = alias.statement().term() else {
                    return None;
                };
                let (mid, _) =
                    crate::engines::patterns::substitution::replace_subterm(t, &Bound(1), v, 0);
                let a = self.congruence(t, &mid, r)?;
                let c = self.congruence(&mid, &y, r)?;
                r.prove_trans_in(self.ctx, a, c).ok()?
            };
            r.prove_trans_in(self.ctx, first, last).ok()?
        };
        let normalized = r
            .prove_convert_in(self.ctx, proof, &self.ctx.scoped_term(output).ok()?)
            .ok()?;
        let both = r.prove_and_intro(inside, normalized).ok()?;
        let scope = self.ctx.extend_binder(Set);
        let actual = r
            .prove_exists_intro_in(
                self.ctx,
                self.ctx.scoped_term(witness).ok()?,
                scope.scoped_term(body).ok()?,
                both,
            )
            .ok()?;
        let back = r.prove_symm_in(self.ctx, law).ok()?;
        r.prove_eq_mp(back, actual).ok()
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::super::super::test_support::check_using;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};
    use Term::Global;
    #[test]
    fn both_inclusions_require_the_pointwise_equation_and_image_law() {
        let arrow = CoreType::arrow;
        let types = GlobalTyping::from_lookup(move |i: &u32| {
            Some(match i {
                10 => arrow(Set, arrow(arrow(Set, Set), Set)),
                11..=13 => arrow(Set, Set),
                _ => Set,
            })
        });
        let app = Term::app;
        let img = |x, f| app(app(Global(10), x), f);
        let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
        let all = |t| Term::forall(Set, t);
        let eq = |a, b| Term::eq_term(Set, a, b);
        let rel = |a, c| all(Term::imp(mem(Bound(0), Bound(a)), mem(Bound(0), Bound(c))));
        let ext = all(all(Term::imp(
            rel(2, 1),
            Term::imp(rel(1, 2), eq(Bound(1), Bound(0))),
        )));
        let law = all(Term::forall(
            arrow(Set, Set),
            all(Term::eq_term(
                Prop,
                mem(Bound(0), img(Bound(2), Bound(1))),
                Term::exists(
                    Set,
                    Term::and(
                        mem(Bound(0), Bound(3)),
                        eq(Bound(1), app(Bound(2), Bound(0))),
                    ),
                ),
            )),
        ));
        let map = |i| app(Global(i), Bound(0));
        let outer = |t| app(Global(13), t);
        let def = eq(Global(2), img(Global(1), Term::lam(Set, map(11))));
        let point = all(Term::imp(mem(Bound(0), Global(1)), eq(map(11), map(12))));
        let flat = img(Global(1), Term::lam(Set, outer(map(12))));
        let nested = img(Global(2), Term::lam(Set, outer(Bound(0))));
        let laws = [("image", law), ("ext", ext)];
        let base = ProofContext::root(checked_foundation().unwrap(), types);
        let ctx = base.extend_hypothesis(base.scoped_term(&def).unwrap());
        let full = ctx.extend_hypothesis(ctx.scoped_term(&point).unwrap());
        let prove = |c, laws, g, n| {
            check_using(c, laws, g, n, |p, b, r, w| {
                attempt(b, r, w, |b, r| derive(p, b, r))
            })
        };
        let goal = eq(flat.clone(), nested.clone());
        assert!(prove(&full, &laws, &goal, 2048));
        let reversed = eq(nested, flat);
        assert!(prove(&full, &laws, &reversed, 2048));
        assert!(!prove(&ctx, &laws, &goal, 2048));
        assert!(!prove(&full, &laws[1..], &goal, 2048));
        assert!(!prove(&full, &laws[..1], &goal, 2048));
        assert!(!prove(&full, &laws, &goal, 2));
    }
}
