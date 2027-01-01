//! Push an evaluation through a named binary map operation. Both
//! operand contracts must hold, including any codomain weakening.
use super::*;

pub(super) fn shape<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    l: &Term<G>,
    goal: &Term<G>,
) -> Option<&'a Term<G>> {
    let (apply, map, x) = split(l)?;
    let (op, p, q) = split(goal)?;
    if apply == op || !matches!(map, App(..)) || !matches!(q, App(..)) {
        return None;
    }
    let (_, a, b) = split(p)?;
    if ![a, b]
        .into_iter()
        .all(|v| matches!(split(v),Some((h,_,arg)) if h==apply && arg==x))
    {
        return None;
    }
    ctx.hypotheses()
        .iter()
        .filter_map(|h| other(h.term(), map))
        .find(|t| {
            let Some((_, left, right)) = split(t) else {
                return false;
            };
            matches!((split(left), split(right)), (Some(_), Some(_)))
        })
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    pub(super) fn mapped_sum(
        &mut self,
        l: &Term<G>,
        goal: &Term<G>,
        map: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        let (app, _, x) = split(l)?;
        let call = |v: &Term<G>| Term::app(Term::app(app.clone(), v.clone()), x.clone());
        let (op, p, q) = split(goal)?;
        let (_, f, g) = split(map)?;
        let head = call(map);
        let aligned = self.local.congruence(l, &head, r)?;
        let together = Term::app(Term::app(op.clone(), call(f)), call(g));
        let rule = self.law(&head, Some(&together), r)?;
        let start = r.prove_trans_in(ctx, aligned, rule).ok()?;
        let left = self.law(&call(f), Some(p), r)?;
        let right = self.law(&call(g), Some(q), r)?;
        let mut product = Product { op, s: self };
        let end = product.both(left, right, r)?;
        r.prove_trans_in(ctx, start, end).ok()
    }

    pub(super) fn local_instance(
        &mut self,
        goal: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let (n, steps, out) = conclusion(h.term());
            if n == 0 || n > 4 || steps > 8 || !matches!(out, App(..)) {
                continue;
            }
            self.b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !match_pattern(out, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            self.b.consume_work(steps).then_some(())?;
            if let Some(pf) = self.trial(r, |s, r| {
                let src = r.use_hypothesis_in(ctx, i).ok()?;
                backchain::apply_with(ctx, src, steps, args.into_iter(), r, |g, r| s.guard(g, r))
            }) {
                return Some(pf);
            }
        }
        None
    }

    pub(super) fn bind_type(
        &mut self,
        i: usize,
        n: usize,
        slots: &mut [Option<Term<G>>],
        r: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        let mut t = r.premises()[i].fact.term();
        if self.local.bind_from_atoms(t, slots, self.b).is_some() {
            return Some(());
        }
        for _ in 0..n {
            let Term::Forall(_, b) = t else {
                return None;
            };
            t = b;
        }
        let Term::Imp(ty, _) = t else {
            return None;
        };
        let (_, Term::Bound(index), _) = split(ty)? else {
            return None;
        };
        let operand = slots.get(n.checked_sub(index + 1)?)?.as_ref()?;
        if !matches!(operand, App(..)) {
            return None;
        }
        for (_, k, steps, out) in self.rules.iter().copied() {
            if k != steps || k == 0 {
                continue;
            }
            let Some((_, pattern, _)) = split(out) else {
                continue;
            };
            if !matches!(pattern, App(..)) {
                continue;
            }
            self.b.consume_work(1).then_some(())?;
            let mut bindings = vec![None; k];
            if !match_pattern(pattern, operand, k, 0, &mut bindings) {
                continue;
            }
            let Some(args) = bindings.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut next = slots.to_vec();
            if match_pattern(ty, &instantiate_many(out, &args), n, 0, &mut next)
                && next.iter().all(Option::is_some)
            {
                slots.clone_from_slice(&next);
                return Some(());
            }
        }
        None
    }

    // For the definition U ⊆ V ↔ ∀t. t ∈ U → t ∈ V, specialize
    // a singleton membership equivalence and transport membership.
    pub(super) fn inclusion(
        &mut self,
        goal: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        for j in 0..self.rules.len() {
            let (i, n, steps, out) = self.rules[j];
            let Eq(Prop, p, body) = out else { continue };
            if n != steps || !matches!(body.as_ref(), Term::Forall(Set, _)) {
                continue;
            }
            self.b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !match_pattern(p, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let Term::Forall(Set, ref body) = instantiate_many(body, &args) else {
                continue;
            };
            let Term::Imp(guard, tail) = body.as_ref() else {
                continue;
            };
            let (rel, Term::Bound(0), cod) = split(tail)? else {
                continue;
            };
            let child = ctx.extend_binder(Set);
            let hyp = child.scoped_term(guard).ok()?;
            let ext = child.extend_hypothesis(hyp.clone());
            for (k, m, count, t) in self.rules.iter().copied() {
                let Eq(Prop, a, b) = t else { continue };
                if m != count || !matches!(b.as_ref(), Eq(Set, ..)) {
                    continue;
                }
                self.b.consume_work(1).then_some(())?;
                let mut bindings = vec![None; m];
                if !match_pattern(a, guard, m, 0, &mut bindings) {
                    continue;
                }
                let Some(v) = bindings.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let Eq(Set, ref variable, ref x) = instantiate_many(b, &v) else {
                    continue;
                };
                if **variable != Term::Bound(0) {
                    continue;
                }
                self.b.consume_work(n + m + 6).then_some(())?;
                let rule = r.use_premise_in(&ext, k).ok()?;
                let law = backchain::apply_with(&ext, rule, count, v.into_iter(), r, |_, _| None)?;
                let mem = r.use_hypothesis_in(&ext, 0).ok()?;
                let equal = r.prove_eq_mp(law, mem).ok()?;
                let swap = r.prove_symm_in(&ext, equal).ok()?;
                let lift = r.prove_refl(&ext.scoped_term(rel).ok()?).ok()?;
                let fun = r.prove_cong_app(lift, swap).ok()?;
                let stay = r.prove_refl(&ext.scoped_term(cod).ok()?).ok()?;
                let trans = r.prove_cong_app(fun, stay).ok()?;
                let actual = Term::app(Term::app(rel.clone(), x.as_ref().clone()), cod.clone());
                let local = Local::projected(&ext, self.b)?;
                let mut child = Search {
                    local,
                    b: self.b,
                    rules: self.rules.clone(),
                    cache: vec![],
                    pending: vec![],
                    infer_domain: false,
                    project_guards: false,
                    maps: true,
                };
                let value = child
                    .local_instance(&actual, r)
                    .or_else(|| child.local.known(&actual, r))?;
                let pf = r.prove_eq_mp(trans, value).ok()?;
                let imp = r.prove_imp_intro(hyp, pf).ok()?;
                let quantified = r.prove_forall_intro_in(ctx, Set, imp).ok()?;
                let src = r.use_premise_in(ctx, i).ok()?;
                let def = backchain::apply_with(ctx, src, steps, args.into_iter(), r, |_, _| None)?;
                let flip = r.prove_symm_in(ctx, def).ok()?;
                return r.prove_eq_mp(flip, quantified).ok();
            }
        }
        None
    }
}
