//! Cancel a pair of preimages by proving both inclusions. A local
//! composition equation is only a hint until its evaluation, the domain
//! of the identity and both graph characterizations have been checked.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use Term::Bound;
#[cfg(test)]
mod tests;

type Pair<'a, G> = (&'a Term<G>, &'a Term<G>);
fn chain<'a, G: std::cmp::Eq>(nested: &'a Term<G>, target: &Term<G>) -> Option<Pair<'a, G>> {
    let App(h, u) = nested else {
        return None;
    };
    let (App(pre, g), App(k, v)) = (h.as_ref(), u.as_ref()) else {
        return None;
    };
    let App(other, f) = k.as_ref() else {
        return None;
    };
    (pre == other && v.as_ref() == target).then_some((g, f))
}

pub(in super::super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, r) = p.goal.term() else {
        return false;
    };
    if p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
        || p.ctx.hypotheses().is_empty()
    {
        return false;
    }
    if chain(l, r).is_none() && chain(r, l).is_none() {
        return false;
    }
    p.premises.iter().any(|p|matches!(conclusion(p.fact.term()).2,Eq(Prop,_,rhs) if matches!(rhs.as_ref(),Exists(Set,..))))
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, t) = p.goal.term() else {
        return None;
    };
    let (g, f) = chain(l, t).or_else(|| chain(t, l))?;
    let maps = [g.clone(), f.clone()];
    // A mapping can be typed directly, or via a property such as
    // continuity. Derive the contracts once, before opening witnesses.
    let mut local = Local::projected(p.ctx, b)?;
    let initial = local.pool.facts.len();
    local.contract_inputs(&maps, b, r)?;
    let before = local.pool.facts.len();
    local.contract_inputs(&maps, b, r)?;

    let start = if before == local.pool.facts.len() {
        initial
    } else {
        before
    };
    let mut facts = None;
    for id in start..local.pool.facts.len() {
        if !matches!(
            local.pool.facts[id].origin,
            FactOrigin::ImpElim(..) | FactOrigin::IffMp(..)
        ) {
            continue;
        }
        let fact = local.pool.materialize(id, p.ctx, r).ok()?;
        facts = Some(if let Some(left) = facts {
            r.prove_and_intro(left, fact).ok()?
        } else {
            fact
        });
    }
    // Keep the proof of every introduced hypothesis. The original
    // extensionality rule still has to prove both inclusions.
    let evidence = facts?;
    let hypothesis = evidence.statement().clone();
    let child = p.ctx.extend_hypothesis(hypothesis.clone());
    for (i, law) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(law.fact.term());
        if n == 0
            || n > MAX_DEPTH
            || steps != n + 2
            || !matches!(out,Eq(Set,arg,_) if matches!(arg.as_ref(),Bound(_)))
        {
            continue;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, p.goal.term(), n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let theorem = r.use_premise_in(&child, i).ok()?;
        let pf = backchain::apply_with(&child, theorem, steps, args.into_iter(), r, |g, r| {
            inclusion(p, &child, g, b, r)
        })?;
        let implication = r.prove_imp_intro(hypothesis, pf).ok()?;
        return r.prove_imp_elim(implication, evidence).ok();
    }
    None
}

fn inclusion<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(Set, body) = t else {
        return None;
    };
    let Imp(input, out) = body.as_ref() else {
        return None;
    };
    let (x, start) = member(input)?;
    let (y, end) = member(out)?;
    if x != y {
        return None;
    }
    let scope = ctx.extend_binder(Set);
    let h = scope.scoped_term(input).ok()?;
    let ext = scope.extend_hypothesis(h.clone());

    let proof = if chain(start, end).is_some() {
        eliminate(&ext, input, out, start, 2, b, r)?
    } else {
        let (g, f) = chain(end, start)?;
        let local = Local::projected(&ext, b)?;
        let (_, identity) = local.inverse_pair(f, g)?;
        let App(_, domain) = identity else {
            return None;
        };
        let App(op, _) = input.as_ref() else {
            return None;
        };
        let need = Term::app(op.as_ref().clone(), domain.as_ref().clone());
        let sc = ext.scoped_term(&need).ok()?;
        let problem = SolverProblem {
            ctx: &ext,
            goal: &sc,
            ..*p
        };
        let typed = operands::derive(&problem, b, r)?;

        let inner = ext.extend_hypothesis(sc.clone());
        let mut local = Local::projected(&inner, b)?;
        let eq = local.cancellation(f, g, x, b, r)?;
        let Eq(Set, left, _) = eq.statement().term() else {
            return None;
        };
        let App(_, mid) = left.as_ref() else {
            return None;
        };
        let (_, set) = member(out)?;
        let App(_, sub) = set else {
            return None;
        };
        let inner_goal = Term::app(
            Term::app(Intrinsic(CoreIntrinsicTag::Member), mid.as_ref().clone()),
            sub.as_ref().clone(),
        );
        let base = local.known(input, r)?;
        let mid = mid.clone();
        let inside = local.enter(&inner_goal, x, base, Some(eq), b, r)?;
        let done = local.enter(out, &mid, inside, None, b, r)?;
        let arrow = r.prove_imp_intro(sc, done).ok()?;
        r.prove_imp_elim(arrow, typed).ok()?
    };
    let imp = r.prove_imp_intro(h, proof).ok()?;
    r.prove_forall_intro_in(ctx, Set, imp).ok()
}

/// Open one graph witness at a time. At the inner set, the
/// evaluations identify the witness with the original element.
fn eliminate<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    input: &Term<G>,
    target: &Term<G>,
    nest: &Term<G>,
    remaining: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(1).then_some(())?;
    let mut local = Local::projected(ctx, b)?;
    let fact = local.known(input, r)?;
    if remaining == 0 {
        let (x, set) = member(target)?;
        let (g, f) = chain(nest, set)?;
        let cancel = local.cancellation(f, g, x, b, r)?;
        let Eq(Set, t, _) = cancel.statement().term() else {
            return None;
        };
        let (z, source) = member(input)?;
        if source != set {
            return None;
        }
        let value = local.by_components(t, z, b, r, MAX_DEPTH)?;
        let back = r.prove_symm_in(ctx, value).ok()?;
        let eq = r.prove_trans_in(ctx, back, cancel).ok()?;
        return graph::transport(ctx, fact, eq, set, r);
    }
    let iff = local.characterization_where(input, b, r, |out| matches!(out, Exists(Set, ..)))?;
    if !matches!(iff.statement().term(),Eq(Prop,left,_) if left.as_ref()==input) {
        return None;
    }
    let exists = r.prove_eq_mp(iff, fact).ok()?;
    let Exists(Set, body) = exists.statement().term() else {
        return None;
    };
    let And(next, edge) = body.as_ref() else {
        return None;
    };
    let binder = ctx.extend_binder(Set);
    let h = binder.scoped_term(body).ok()?;
    let ext = binder.extend_hypothesis(h.clone());
    let mut local = Local::projected(&ext, b)?;
    let rule = local.characterization_where(edge, b, r, |out| matches!(out, And(..)))?;
    if !matches!(rule.statement().term(),Eq(Prop,left,_) if left==edge) {
        return None;
    }
    let pair = local.known(edge, r)?;
    let values = r.prove_eq_mp(rule, pair).ok()?;
    let sc = values.statement().clone();
    let child = ext.extend_hypothesis(sc.clone());
    let pf = eliminate(
        &child,
        next,
        &shift_canonical(1, 0, target),
        &shift_canonical(1, 0, nest),
        remaining - 1,
        b,
        r,
    )?;
    let implication = r.prove_imp_intro(sc, pf).ok()?;
    let branch = r.prove_imp_elim(implication, values).ok()?;
    let arrow = r.prove_imp_intro(h, branch).ok()?;
    r.prove_exists_elim_in(ctx, exists, ctx.scoped_term(target).ok()?, arrow)
        .ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn inverse_pair(&self, f: &Term<G>, g: &Term<G>) -> Option<Pair<'_, G>> {
        self.pool.facts.iter().find_map(|fact| {
            let Eq(Set, l, t) = &fact.term else {
                return None;
            };
            let App(h, y) = l.as_ref() else {
                return None;
            };
            let App(_, x) = h.as_ref() else {
                return None;
            };
            (x.as_ref() == f && y.as_ref() == g && matches!(t.as_ref(), App(..)))
                .then_some((l.as_ref(), t.as_ref()))
        })
    }

    fn cancellation(
        &mut self,
        f: &Term<G>,
        g: &Term<G>,
        x: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (composite, identity) = self.inverse_pair(f, g)?;
        let (composite, identity) = (composite.clone(), identity.clone());
        for law in r.premises() {
            let Eq(Set, l, _) = conclusion(law.fact.term()).2 else {
                continue;
            };
            let App(h, _) = l.as_ref() else {
                continue;
            };
            let App(eval, op) = h.as_ref() else {
                continue;
            };
            if op.application_spine().0 != composite.application_spine().0 {
                continue;
            }
            let call = |name| Term::app(Term::app(eval.as_ref().clone(), name), x.clone());
            let a = call(composite);
            let c = call(identity);
            let first = self.explicit(&a, b, r)?;

            let eq = self.congruence(&a, &c, r)?;
            let last = self.explicit(&c, b, r)?;

            let rev = r.prove_symm_in(self.ctx, first).ok()?;
            let left = r.prove_trans_in(self.ctx, rev, eq).ok()?;
            return r.prove_trans_in(self.ctx, left, last).ok();
        }
        None
    }

    // Require a literal match here. Expanding the composition alias
    // in reverse would select the composition rule again on the identity.
    fn explicit(
        &mut self,
        term: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            let Eq(Set, l, _) = out else {
                continue;
            };
            if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || !matches!(l.as_ref(), App(..)) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !match_pattern(l, term, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let source = r.use_premise_in(self.ctx, i).ok()?;
            return backchain::apply_with(self.ctx, source, steps, args.into_iter(), r, |g, r| {
                self.known(g, r)
            });
        }
        None
    }

    /// Prove one existential in the reverse inclusion. The first
    /// graph value is its own witness, the second uses cancellation.
    fn enter(
        &mut self,
        t: &Term<G>,
        value: &Term<G>,
        inside: BuiltProof<G>,
        evaluation: Option<BuiltProof<G>>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.ctx;
        let pre = self.characterization_where(t, b, r, |out| matches!(out, Exists(Set, ..)))?;
        let Eq(Prop, actual, out) = pre.statement().term() else {
            return None;
        };
        if actual.as_ref() != t {
            return None;
        }
        let Exists(Set, body) = out.as_ref() else {
            return None;
        };
        let And(need, edge) = &instantiate_canonical(value, body) else {
            return None;
        };
        if inside.statement().term() != need.as_ref() {
            return None;
        }
        let graph = self.characterization_where(edge, b, r, |out| matches!(out, And(..)))?;
        let Eq(Prop, actual, conditions) = graph.statement().term() else {
            return None;
        };
        if actual != edge {
            return None;
        }
        let And(domain, computed) = conditions.as_ref() else {
            return None;
        };
        let typed = if let Some(pf) = self.known(domain, r) {
            pf
        } else {
            let App(head, d) = domain.as_ref() else {
                return None;
            };
            let (alias, _, _) = self.equations.get(d)?.first()?;
            let alternate = Term::app(head.as_ref().clone(), alias.clone());
            let proof = self.guard(&alternate, b, r, 3)?;
            let eq = self.congruence(&alternate, domain, r)?;
            r.prove_eq_mp(eq, proof).ok()?
        };

        let eq = match evaluation {
            Some(pf) if pf.statement().term() == computed.as_ref() => pf,
            Some(_) => return None,
            None => self.guard(computed, b, r, 2)?,
        };
        let both = r.prove_and_intro(typed, eq).ok()?;
        let inverse = r.prove_symm_in(ctx, graph).ok()?;
        let pair = r.prove_eq_mp(inverse, both).ok()?;
        let facts = r.prove_and_intro(inside, pair).ok()?;
        let formula = ctx.extend_binder(Set).scoped_term(body).ok()?;
        let exists = r
            .prove_exists_intro_in(ctx, ctx.scoped_term(value).ok()?, formula, facts)
            .ok()?;
        let back = r.prove_symm_in(ctx, pre).ok()?;
        r.prove_eq_mp(back, exists).ok()
    }
}
