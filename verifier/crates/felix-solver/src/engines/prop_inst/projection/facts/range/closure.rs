//! Introduce image elements through a local existential characterization.
//! Generate witnesses from actual closure laws on the source set, then
//! prove each requested image equation using the supplied guarded laws.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use Term::Bound;
#[cfg(test)]
mod tests;

fn guard<G>(goal: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let Forall(Set, body) = goal else {
        return None;
    };
    let Imp(p, q) = body.as_ref() else {
        return None;
    };
    let (Bound(0), _) = member(p)? else {
        return None;
    };
    Some((p, q))
}

pub(in super::super::super) fn definition<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
) -> Option<usize> {
    let (input, tail) = guard(p.goal.term())?;
    if p.premises.is_empty() || p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return None;
    }
    // Only consider one or two guarded elements and one or two
    // computed outputs in the same named image.
    let (_, set) = member(input)?;
    if !matches!(set, Bound(_) | Term::Global(_)) {
        return None;
    }
    let (domain, end) = if let Some((next, out)) = guard(tail) {
        let (_, domain) = member(next)?;
        if domain != &shift_canonical(1, 0, set) {
            return None;
        }
        (domain, out)
    } else {
        (set, tail)
    };
    let output = |t| matches!(member(t),Some((App(..),d)) if d==domain);
    if !match end {
        And(a, c) => output(a) && output(c),
        _ => output(end),
    } {
        return None;
    }
    p.ctx.hypotheses().iter().position(|hyp| {
        let Forall(Set, b) = hyp.term() else {
            return false;
        };
        let Eq(Prop, l, r) = b.as_ref() else {
            return false;
        };
        if l.as_ref() != input || prop_term_size_bounded(r, 128) >= 128 {
            return false;
        }
        let Exists(Set, pair) = r.as_ref() else {
            return false;
        };
        let And(a, b) = pair.as_ref() else {
            return false;
        };
        let Eq(Set, x, y) = b.as_ref() else {
            return false;
        };
        matches!(member(a), Some((Bound(0), _))) && **x == Bound(1) && matches!(y.as_ref(), App(..))
    })
}

pub(in super::super::super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    def: usize,
    count: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some((input, out)) = guard(goal) {
        if count >= 2 || !b.consume_work(6) {
            return None;
        }
        let Forall(Set, body) = ctx.hypotheses().get(def)?.term() else {
            return None;
        };
        if !matches!(body.as_ref(),Eq(Prop,l,_) if l.as_ref()==input) {
            return None;
        }
        let binder = ctx.extend_binder(Set);
        let hyp = binder.scoped_term(input).ok()?;
        let ext = binder.extend_hypothesis(hyp.clone());
        let rule = r.use_hypothesis_in(&ext, def + 1).ok()?;
        let eq = r
            .prove_forall_elim(rule, ext.scoped_term(&Bound(0)).ok()?)
            .ok()?;
        let fact = r.use_hypothesis_in(&ext, 0).ok()?;
        let image = r.prove_eq_mp(eq, fact).ok()?;
        let Exists(Set, pair) = image.statement().term() else {
            return None;
        };
        let nested = ext.extend_binder(Set);
        let witness = nested.scoped_term(pair).ok()?;
        let child = nested.extend_hypothesis(witness.clone());
        let proof = derive(
            &child,
            &shift_canonical(1, 0, out),
            def + 2,
            count + 1,
            b,
            r,
        )?;
        let branch = r.prove_imp_intro(witness, proof).ok()?;
        let pf = r
            .prove_exists_elim_in(&ext, image, ext.scoped_term(out).ok()?, branch)
            .ok()?;
        let imp = r.prove_imp_intro(hyp, pf).ok()?;
        return r.prove_forall_intro_in(ctx, Set, imp).ok();
    }
    let And(q, _) = ctx.hypotheses().first()?.term() else {
        return None;
    };
    let (_, source) = member(q)?;
    let mut local = Local::projected(ctx, b)?;
    // Expose at most two layers of definitions. Never rescan earlier
    // facts to specialize the second layer.
    let mut begin = 0;
    for _ in 0..2 {
        let end = local.pool.facts.len();
        local.contract_inputs_from(begin, std::slice::from_ref(source), b, r)?;
        if end == local.pool.facts.len() {
            break;
        }
        begin = end;
    }

    let start = local.pool.facts.len();
    local.closures(count, source, b)?;
    let mut candidates = vec![];
    for (id, f) in local.pool.facts.iter().enumerate().skip(start) {
        if let Some((u @ App(..), set)) = member(&f.term) {
            if set == source && prop_term_size_bounded(u, 128) < 128 {
                candidates.push((id, u.clone()));
            }
        }
    }

    local.image_outputs(goal, def, count, &candidates, b, r)
}

fn occurs<G>(t: &Term<G>, index: usize) -> bool {
    crate::dag::scoped_any(
        t,
        0,
        |node, depth| matches!(node,Bound(k) if *k==index+depth),
    )
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Use only the witnesses in this branch. The source law may
    /// have further universally quantified conjuncts. Queue those
    /// along with the other projections, retaining lazy proof origins.
    fn closures(&mut self, count: usize, set: &Term<G>, b: &mut BudgetTracker) -> Option<()> {
        let domain_name = shift_canonical(1, 0, set);
        let mut at = 0;
        let mut credit = 0;
        while at < self.pool.facts.len() {
            b.prepay(1, &mut credit).then_some(())?;
            let id = at;
            at += 1;
            let term = &self.pool.facts[id].term;
            if let And(a, c) = term {
                let (a, c) = (a.as_ref().clone(), c.as_ref().clone());
                self.pool.insert(a, FactOrigin::AndLeft(id))?;
                self.pool.insert(c, FactOrigin::AndRight(id))?;
                continue;
            }
            let Forall(Set, body) = term else {
                continue;
            };
            let Imp(input, _) = body.as_ref() else {
                continue;
            };
            let Some((Bound(0), domain)) = member(input) else {
                continue;
            };
            if domain != &domain_name {
                continue;
            }
            let body = body.clone();
            for index in (0..count).rev() {
                b.consume_work(2).then_some(())?;
                let arg = Bound(2 * index);
                let step = instantiate_canonical(&arg, &body);
                let Imp(p, q) = &step else {
                    return None;
                };
                let Some(proof) = self.pool.find(p) else {
                    continue;
                };
                let app = self
                    .pool
                    .insert(step.clone(), FactOrigin::ForallElim(id, vec![arg]))?;
                self.pool
                    .insert(q.as_ref().clone(), FactOrigin::ImpElim(app, proof))?;
            }
        }
        Some(())
    }

    // Each elimination introduces the image element, then its source
    // witness. Their final indices are 2*i+1 and 2*i respectively.
    fn image_outputs(
        &mut self,
        goal: &Term<G>,
        def: usize,
        count: usize,
        candidates: &[(usize, Term<G>)],
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.ctx;
        if let And(a, c) = goal {
            let left = self.image_outputs(a, def, count, candidates, b, r)?;
            let right = self.image_outputs(c, def, count, candidates, b, r)?;
            return r.prove_and_intro(left, right).ok();
        }
        let (value, _) = member(goal)?;
        if prop_term_size_bounded(value, 128) >= 128 {
            return None;
        }
        let all = r.use_hypothesis_in(ctx, def).ok()?;
        let eq = r
            .prove_forall_elim(all, ctx.scoped_term(value).ok()?)
            .ok()?;
        let Eq(Prop, p, q) = eq.statement().term() else {
            return None;
        };
        if p.as_ref() != goal {
            return None;
        }
        let Exists(Set, body) = q.as_ref() else {
            return None;
        };
        for (id, arg) in candidates {
            b.consume_work(1).then_some(())?;
            if (0..count).any(|i| occurs(value, 2 * i + 1) != occurs(arg, 2 * i)) {
                continue;
            }
            let And(need, want) = &instantiate_canonical(arg, body) else {
                return None;
            };
            if self.pool.facts[*id].term != **need {
                continue;
            }
            let Eq(Set, target, actual) = want.as_ref() else {
                return None;
            };
            let mark = r.checkpoint();
            let Some(equality) = self.map_law(actual, target, b, r) else {
                self.discard_cache();
                r.rollback(mark);
                continue;
            };
            let source = self.pool.materialize(*id, ctx, r).ok()?;
            let pair = r.prove_and_intro(source, equality).ok()?;
            let ty = ctx.extend_binder(Set).scoped_term(body).ok()?;
            let exists = r
                .prove_exists_intro_in(ctx, ctx.scoped_term(arg).ok()?, ty, pair)
                .ok()?;
            let back = r.prove_symm_in(ctx, eq).ok()?;
            return r.prove_eq_mp(back, exists).ok();
        }
        None
    }

    fn map_law(
        &mut self,
        t: &Term<G>,
        target: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.ctx;
        let prefix = self.project_field(t, b, r, MAX_DEPTH);
        let mut base = t;
        if let Some(pf) = &prefix {
            let Eq(Set, _, value) = pf.statement().term() else {
                return None;
            };
            base = value;
        }

        let law = self.apply(base, b, r, true)?;
        let Eq(Set, _, rhs) = law.statement().term() else {
            return None;
        };
        let end = self.congruence(rhs, target, r)?;
        let mut proof = r.prove_trans_in(ctx, law, end).ok()?;
        if let Some(pf) = prefix {
            proof = r.prove_trans_in(ctx, pf, proof).ok()?;
        }
        r.prove_symm_in(ctx, proof).ok()
    }

    /// Permit one projected equality to align the operation in the source
    /// with that in the map law. Each application crossed needs congruence.
    fn project_field(
        &self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        let App(f, x) = t else {
            return None;
        };
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n != steps || n == 0 || n > MAX_DEPTH || !matches!(out, And(..)) {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                let Eq(Set, l, _) = part else {
                    continue;
                };
                if !matches!(l.as_ref(), App(..))
                    || l.application_spine().0 != t.application_spine().0
                {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(l, t, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let source = r.use_premise_in(self.ctx, i).ok()?;
                let selected = instantiate_many(part, &args);
                let full =
                    backchain::apply_with(self.ctx, source, n, args.into_iter(), r, |_, _| None)?;
                return backchain::project(self.ctx, full, &selected, r);
            }
        }
        if let Some(a) = self.project_field(f, b, r, depth - 1) {
            let c = r.prove_refl(&self.ctx.scoped_term(x).ok()?).ok()?;
            return r.prove_cong_app(a, c).ok();
        }
        let c = self.project_field(x, b, r, depth - 1)?;
        let a = r.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
        r.prove_cong_app(a, c).ok()
    }
}
