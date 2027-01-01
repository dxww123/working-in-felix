//! Preserve a cover after pointwise modification of an indexed family.
//! Open both existential witnesses and reuse the source index. Even
//! well-typedness and agreement of the two domains require supplied laws.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use Term::Bound;

fn layers<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let App(outer, s) = t else {
        return None;
    };
    let App(inner, family) = s.as_ref() else {
        return None;
    };
    Some((outer, inner, family))
}

pub(in super::super::super) fn source<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> Option<usize> {
    let App(left, to) = p.goal.term() else {
        return None;
    };
    if !matches!(left.as_ref(),App(rel,_) if matches!(rel.as_ref(),Term::Global(_)))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return None;
    }
    let (outer, inner, new) = layers(to)?;
    if !matches!(outer, Intrinsic(_) | Term::Global(_)) || !matches!(inner, Term::Global(_)) {
        return None;
    }
    p.ctx.hypotheses().iter().position(|h| {
        let App(rel, from) = h.term() else {
            return false;
        };
        left == rel && matches!(layers(from),Some((a,b,old)) if a==outer&&b==inner&&old!=new)
    })
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    id: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let goal = p.goal.term();
    let App(_, to) = goal else {
        return None;
    };
    let App(_, from) = ctx.hypotheses().get(id)?.term() else {
        return None;
    };
    let mut local = Local::projected(ctx, b)?;
    let rule = local.characterization_where(goal, b, r, |t| matches!(t, Forall(Set, ..)))?;
    let Eq(Prop, l, rhs) = rule.statement().term() else {
        return None;
    };
    if l.as_ref() != goal {
        return None;
    }
    let Forall(Set, body) = rhs.as_ref() else {
        return None;
    };
    let Imp(input, output) = body.as_ref() else {
        return None;
    };
    let App(op, _) = output.as_ref() else {
        return None;
    };
    let start = App(op.clone(), shift_canonical(1, 0, from).into());

    let maps = [layers(from)?.2.clone(), layers(to)?.2.clone()];
    let before = local.pool.facts.len();
    local.contract_inputs(&maps, b, r)?;
    let mut facts = None;
    for i in before..local.pool.facts.len() {
        if !matches!(
            local.pool.facts[i].origin,
            FactOrigin::ImpElim(..) | FactOrigin::IffMp(..)
        ) {
            continue;
        }
        b.consume_work(3).then_some(())?;
        let fact = local.pool.materialize(i, ctx, r).ok()?;
        facts = Some(if let Some(left) = facts {
            r.prove_and_intro(left, fact).ok()?
        } else {
            fact
        });
    }
    let ext = if let Some(fact) = &facts {
        ctx.extend_hypothesis(fact.statement().clone())
    } else {
        ctx.clone()
    };
    let scope = ext.extend_binder(Set);
    let hyp = scope.scoped_term(input).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let done = open(&child, &start, output, 2, b, r)?;
    let imp = r.prove_imp_intro(hyp, done).ok()?;
    let all = r.prove_forall_intro_in(&ext, Set, imp).ok()?;
    let all = if let Some(fact) = facts {
        let use_rule = r.prove_imp_intro(fact.statement().clone(), all).ok()?;
        r.prove_imp_elim(use_rule, fact).ok()?
    } else {
        all
    };
    let back = r.prove_symm_in(ctx, rule).ok()?;
    r.prove_eq_mp(back, all).ok()
}

fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    input: &Term<G>,
    output: &Term<G>,
    depth: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(8).then_some(())?;
    let mut local = Local::projected(ctx, b)?;
    let fact = if depth == 2 {
        local.through_inclusion(input, b, r)?
    } else {
        local.known(input, r)?
    };
    let law = local.characterization_where(input, b, r, |t| matches!(t, Exists(Set, ..)))?;
    if !matches!(law.statement().term(),Eq(Prop,l,_) if l.as_ref()==input) {
        return None;
    }
    let exists = r.prove_eq_mp(law, fact).ok()?;
    let Exists(Set, body) = exists.statement().term() else {
        return None;
    };
    let And(guard, _) = body.as_ref() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let hyp = scope.scoped_term(body).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let goal = shift_canonical(1, 0, output);
    let pf = if depth == 2 {
        open(&child, guard, &goal, 1, b, r)?
    } else {
        pointwise(&child, &goal, b, r)?
    };
    let branch = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_exists_elim_in(ctx, exists, ctx.scoped_term(output).ok()?, branch)
        .ok()
}

fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (_, target) = member(goal)?;
    let (_, _, family) = layers(target)?;
    let mut local = Local::projected(ctx, b)?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        if !matches!(body.as_ref(),Imp(_,q) if matches!(q.as_ref(),And(..)|Eq(Set,..))) {
            continue;
        }
        b.consume_work(3).then_some(())?;
        let Imp(guard, parts) = &instantiate_canonical(&Bound(0), body) else {
            continue;
        };
        let Some(inside) = local.known(guard, r) else {
            continue;
        };
        for part in backchain::conjuncts(parts)? {
            let Eq(Set, u, v) = part else {
                continue;
            };
            for (image, term) in [(u, v), (v, u)] {
                let App(evaluate, index) = image.as_ref() else {
                    continue;
                };
                if !matches!(evaluate.as_ref(),App(_,f) if f.as_ref()==family)
                    || index.as_ref() != &Bound(0)
                {
                    continue;
                }
                let mark = r.checkpoint();
                let mut run = || {
                    let rule = r.use_hypothesis_in(ctx, i).ok()?;
                    let at = r
                        .prove_forall_elim(rule, ctx.scoped_term(&Bound(0)).ok()?)
                        .ok()?;
                    let outputs = r.prove_imp_elim(at, inside.clone()).ok()?;
                    let pair = r.prove_and_intro(inside.clone(), outputs).ok()?;
                    let extra = pair.statement().clone();
                    let ext = ctx.extend_hypothesis(extra.clone());
                    let mut here = Local::projected(&ext, b)?;
                    let proof = here.enter_cover(goal, image, term, b, r)?;
                    let use_it = r.prove_imp_intro(extra, proof).ok()?;
                    r.prove_imp_elim(use_it, pair).ok()
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                r.rollback(mark);
            }
        }
    }
    None
}

impl<G: Clone + Ord> Local<'_, G> {
    fn enter_cover(
        &mut self,
        goal: &Term<G>,
        value: &Term<G>,
        definition: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let App(op, _) = goal else {
            return None;
        };
        let input = App(op.clone(), definition.clone().into());
        let law = self.characterization_where(&input, b, r, |t| matches!(t, And(..)))?;
        let Eq(Prop, l, rhs) = law.statement().term() else {
            return None;
        };
        if l.as_ref() != &input {
            return None;
        }
        let And(a, c) = rhs.as_ref() else {
            return None;
        };
        let first = self.known(a, r)?;
        let second = self.known(c, r)?;
        let both = r.prove_and_intro(first, second).ok()?;
        let back = r.prove_symm_in(self.ctx, law).ok()?;
        let base = r.prove_eq_mp(back, both).ok()?;
        let member = App(op.clone(), value.clone().into());
        let change = self.congruence(&input, &member, r)?;
        let result = r.prove_eq_mp(change, base).ok()?;
        self.insert_cover(goal, value, Some(result), b, r)
    }

    fn insert_cover(
        &mut self,
        goal: &Term<G>,
        witness: &Term<G>,
        evidence: Option<BuiltProof<G>>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        b.consume_work(7).then_some(())?;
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
        let (first, last) = if let Some(pf) = evidence {
            if pf.statement().term() != output.as_ref() {
                return None;
            }
            (self.insert_cover(guard, &Bound(0), None, b, r)?, pf)
        } else {
            let Eq(Set, a, c) = output.as_ref() else {
                return None;
            };
            (self.known(guard, r)?, self.congruence(a, c, r)?)
        };
        let pair = r.prove_and_intro(first, last).ok()?;
        let scope = self.ctx.extend_binder(Set);
        let instance = r
            .prove_exists_intro_in(
                self.ctx,
                self.ctx.scoped_term(witness).ok()?,
                scope.scoped_term(body).ok()?,
                pair,
            )
            .ok()?;
        let back = r.prove_symm_in(self.ctx, law).ok()?;
        r.prove_eq_mp(back, instance).ok()
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::super::super::test_support::check;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};
    use Term::Global;
    #[test]
    fn transfer_reuses_the_index_only_after_checking_both_domains() {
        let arrow = CoreType::arrow;
        let types = GlobalTyping::from_lookup(move |id: &u32| {
            Some(match id {
                10 => arrow(Set, arrow(Set, Prop)),
                11..=14 => arrow(Set, Set),
                15 | 16 => arrow(Set, arrow(Set, Set)),
                17 => arrow(Set, Prop),
                _ => Set,
            })
        });
        let app = Term::app;
        let bin = |op, x, y| app(app(Global(op), x), y);
        let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
        let all = |t| Term::forall(Set, t);
        let eq = |a, c| Term::eq_term(Set, a, c);
        let iff = |a, c| Term::eq_term(Prop, a, c);
        let family = |x| app(Global(11), x);
        let domain = |x| app(Global(12), x);
        let union = |x| app(Global(13), x);
        let range = |x| app(Global(14), x);
        let value = |f, x| bin(15, f, x);
        let inter = |x, y| bin(16, x, y);
        let typed = |f| app(Global(17), f);
        let cover = |f| bin(10, Global(2), union(range(Global(f))));
        let rel = all(all(iff(
            bin(10, Bound(1), Bound(0)),
            all(Term::imp(mem(Bound(0), Bound(2)), mem(Bound(0), Bound(1)))),
        )));
        let outer = all(all(iff(
            mem(Bound(0), union(Bound(1))),
            Term::exists(
                Set,
                Term::and(mem(Bound(0), Bound(2)), mem(Bound(1), Bound(0))),
            ),
        )));
        let inner = all(all(Term::imp(
            typed(Bound(1)),
            iff(
                mem(Bound(0), range(Bound(1))),
                Term::exists(
                    Set,
                    Term::and(
                        mem(Bound(0), domain(Bound(2))),
                        eq(value(Bound(2), Bound(0)), Bound(1)),
                    ),
                ),
            ),
        )));
        let contract = all(all(Term::imp(
            mem(Bound(1), family(Bound(0))),
            Term::and(typed(Bound(1)), eq(Bound(0), domain(Bound(1)))),
        )));
        let both = all(all(all(iff(
            mem(Bound(0), inter(Bound(2), Bound(1))),
            Term::and(mem(Bound(0), Bound(2)), mem(Bound(0), Bound(1))),
        ))));
        let point = all(Term::imp(
            mem(Bound(0), Global(1)),
            eq(
                inter(Global(2), value(Global(3), Bound(0))),
                value(Global(4), Bound(0)),
            ),
        ));
        let laws = [
            ("range", inner),
            ("union", outer),
            ("inclusion", rel),
            ("typing", contract),
            ("intersection", both),
        ];
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
        for f in [cover(3), point, mem(Global(3), family(Global(1)))] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&f).unwrap());
        }
        let given =
            |d| ctx.extend_hypothesis(ctx.scoped_term(&mem(Global(4), family(Global(d)))).unwrap());
        let full = given(1);
        let goal = cover(4);
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&ctx, &laws, &goal, 2048));
        assert!(!check(&given(5), &laws, &goal, 2048));
        assert!(!check(&full, &laws[..4], &goal, 2048));
        assert!(!check(&full, &laws[1..], &goal, 2048));
        assert!(!check(&full, &laws, &goal, 2));
    }
}
