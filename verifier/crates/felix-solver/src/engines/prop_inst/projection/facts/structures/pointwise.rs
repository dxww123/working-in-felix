//! For a function space whose operations are defined by a package
//! of pointwise equations, prove equations by typed extensionality.
use super::*;
pub(super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let And(pair, right) = goal else {
        return None;
    };
    let And(typing, left) = pair.as_ref() else {
        return None;
    };
    let (_, carrier) = mem(typing)?;
    let (Eq(Set, _, v), Eq(Set, _, w)) = (left.as_ref(), right.as_ref()) else {
        return None;
    };
    if v != w {
        return None;
    }
    let mut local = Local::projected(ctx, b)?;
    let have = local.known(typing, r)?;
    let target = local.function_type(v, carrier, b, r)?;
    let first = local.extension(left, carrier, &target, b, r)?;
    let second = local.extension(right, carrier, &target, b, r)?;
    let pair = r.prove_and_intro(have, first).ok()?;
    r.prove_and_intro(pair, second).ok()
}
impl<G: Clone + Ord> Local<'_, G> {
    fn function_type(
        &mut self,
        value: &Term<G>,
        carrier: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let mem = Term::app(Term::Intrinsic(CoreIntrinsicTag::Member), value.clone());
        let typing = Term::app(mem.clone(), carrier.clone());
        let fact = self
            .known(&typing, r)
            .or_else(|| self.apply(&typing, b, r, false))?;
        let eq = self.direct(carrier, r)?;
        let Eq(Set, left, d) = eq.statement().term() else {
            return None;
        };
        if left.as_ref() != carrier {
            return None;
        }
        let alias = Term::app(mem.clone(), d.as_ref().clone());
        let fixed = r.prove_refl(&self.ctx.scoped_term(&mem).ok()?).ok()?;
        let step = r.prove_cong_app(fixed, eq).ok()?;
        let input = r.prove_eq_mp(step, fact).ok()?;
        let definition = self.characterization_where(&alias, b, r, |t| matches!(t, And(..)))?;
        if !matches!(definition.statement().term(),Eq(Prop,l,_) if l.as_ref()==&alias) {
            return None;
        }
        let both = r.prove_eq_mp(definition, input).ok()?;
        r.prove_and_left(both).ok()
    }
    fn extension(
        &mut self,
        goal: &Term<G>,
        carrier: &Term<G>,
        target: &BuiltProof<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, u, _) = goal else {
            return None;
        };
        let source = self.function_type(u, carrier, b, r)?;
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n > MAX_DEPTH || steps != n + 3 || !matches!(out, Eq(Set, ..)) {
                continue;
            }
            let (_, body) = strip_foralls(p.fact.term());
            let Imp(a, rest) = body else {
                continue;
            };
            let Imp(c, _) = rest.as_ref() else {
                continue;
            };
            let mut slots = vec![None; n];
            if !match_pattern(out, goal, n, 0, &mut slots)
                || !match_pattern(a, source.statement().term(), n, 0, &mut slots)
                || !match_pattern(c, target.statement().term(), n, 0, &mut slots)
            {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let ctx = self.ctx;
            let rule = r.use_premise_in(ctx, i).ok()?;
            return backchain::apply_with(ctx, rule, steps, args.into_iter(), r, |g, r| {
                if g == source.statement().term() {
                    return Some(source.clone());
                }
                if g == target.statement().term() {
                    return Some(target.clone());
                }
                let Forall(Set, body) = g else {
                    return None;
                };
                let Imp(input, equation) = body.as_ref() else {
                    return None;
                };
                let Eq(Set, l, t) = equation.as_ref() else {
                    return None;
                };
                let scope = ctx.extend_binder(Set);
                let hyp = scope.scoped_term(input).ok()?;
                let child = scope.extend_hypothesis(hyp.clone());
                let mut here = Local::projected(&child, b)?;
                let result = here.point(l, t, b, r)?;
                let arrow = r.prove_imp_intro(hyp, result).ok()?;
                r.prove_forall_intro_in(ctx, Set, arrow).ok()
            });
        }
        None
    }
    /// A single guarded field test yields both evaluation equations.
    /// The relation between their outputs still requires an independent
    /// pointwise proof.
    fn point(
        &mut self,
        l: &Term<G>,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for i in 0..self.pool.facts.len() {
            let (n, steps, out) = conclusion(&self.pool.facts[i].term);
            if n == 0 || n > MAX_DEPTH || steps != n + 1 || !matches!(out, And(..)) {
                continue;
            }
            let Some(parts) = backchain::conjuncts(out) else {
                continue;
            };
            for part in parts {
                let Eq(Set, x, _) = part else {
                    continue;
                };
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(x, l, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let first = instantiate_many(part, &args);
                let Eq(Set, _, a) = &first else {
                    return None;
                };
                let instance = instantiate_many(out, &args);
                let Some(last) = backchain::conjuncts(&instance)?
                    .into_iter()
                    .find(|p| matches!(p,Eq(Set,u,_) if u.as_ref()==t))
                else {
                    continue;
                };
                let Eq(Set, _, c) = last else {
                    return None;
                };
                let middle = Eq(Set, a.clone(), c.clone());
                let law = self.pool.materialize(i, self.ctx, r).ok()?;
                let fields =
                    backchain::apply_with(self.ctx, law, steps, args.into_iter(), r, |g, r| {
                        self.field_inputs(g, b, r, MAX_DEPTH)
                    })?;
                let lhs = backchain::project(self.ctx, fields.clone(), &first, r)?;
                let rhs = backchain::project(self.ctx, fields, last, r)?;
                let bridge = self.field_instance(&middle, b, r)?;
                let join = r.prove_trans_in(self.ctx, lhs, bridge).ok()?;
                let back = r.prove_symm_in(self.ctx, rhs).ok()?;
                return r.prove_trans_in(self.ctx, join, back).ok();
            }
        }
        None
    }
    fn field_inputs(
        &mut self,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.known(g, r) {
            return Some(pf);
        }
        let And(a, c) = g else {
            return None;
        };
        let l = self.field_inputs(a, b, r, depth - 1)?;
        let t = self.field_inputs(c, b, r, depth - 1)?;
        r.prove_and_intro(l, t).ok()
    }
    fn field_instance(
        &mut self,
        goal: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for i in 0..self.pool.facts.len() {
            let (n, steps, out) = conclusion(&self.pool.facts[i].term);
            if n == 0 || n > MAX_DEPTH || steps != n + 1 {
                continue;
            }
            let Some(parts) = backchain::conjuncts(out) else {
                continue;
            };
            for part in parts {
                if !matches!(part, Eq(Set, ..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(part, goal, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let law = self.pool.materialize(i, self.ctx, r).ok()?;
                let proof =
                    backchain::apply_with(self.ctx, law, steps, args.into_iter(), r, |g, r| {
                        self.field_inputs(g, b, r, MAX_DEPTH)
                    })?;
                return backchain::project(self.ctx, proof, goal, r);
            }
        }
        None
    }
}
