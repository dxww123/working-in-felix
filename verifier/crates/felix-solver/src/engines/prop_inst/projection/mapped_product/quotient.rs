//! Multiply out a locally named quotient. Each permutation, definition,
//! cancellation, side condition and unit law must come from the inputs.
use super::*;
use Term::{Imp, Not};
#[cfg(test)]
mod tests;

pub(super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, c) = p.goal.term() else {
        return None;
    };
    if p.premises.len() > MAX_RULES || p.premises.is_empty() {
        return None;
    }
    for (product, target, reverse) in [(l, c, false), (c, l, true)] {
        let Some((op, x, y)) = split(product) else {
            continue;
        };
        for (den, alias) in [(x, y), (y, x)] {
            if !matches!(alias, Term::Bound(_)) {
                continue;
            }
            let Some(value) = p
                .ctx
                .hypotheses()
                .iter()
                .filter_map(|h| other(h.term(), alias))
                .find(|v| matches!(split(v),Some((_,a,b)) if a==target.as_ref() && b==den))
            else {
                continue;
            };
            if let Some(proof) = attempt(budget, r, work, |b, r| {
                b.consume_work(p.ctx.hypotheses().len() + p.premises.len())
                    .then_some(())?;
                let rules = p
                    .premises
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| {
                        let (n, steps, tail) = conclusion(p.fact.term());
                        (n <= 8 && steps <= MAX_DEPTH).then_some((i, n, steps, tail))
                    })
                    .collect();
                let mut s = Search {
                    local: Local::projected(p.ctx, b)?,
                    b,
                    rules,
                    cache: vec![],
                    pending: vec![],
                    infer_domain: false,
                    project_guards: false,
                    maps: false,
                };
                let mut calc = Product { op, s: &mut s };
                let pf = calc.clear_quotient(product, alias, value, target, den, r)?;
                if reverse {
                    r.prove_symm_in(p.ctx, pf).ok()
                } else {
                    Some(pf)
                }
            }) {
                return Some(proof);
            }
        }
    }
    None
}

impl<G: Clone + Ord> Product<'_, '_, '_, G> {
    fn clear_quotient(
        &mut self,
        source: &Term<G>,
        name: &Term<G>,
        def: &Term<G>,
        num: &Term<G>,
        den: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.s.local.ctx;
        // q*d = (n*inv(d))*d = n*(inv(d)*d) = n*(d*inv(d)) = n*e = n
        let start = self.align(source, name, den, r)?;
        let named = self.s.local.congruence(name, def, r)?;
        let expanded = self.expand_quotient(def, num, den, r)?;
        let Eq(Set, _, pair) = expanded.statement().term() else {
            return None;
        };
        let (_, _, inv) = split(pair)?;
        let step = r.prove_trans_in(ctx, named, expanded.clone()).ok()?;
        let fixed = r.prove_refl(&ctx.scoped_term(den).ok()?).ok()?;
        let lift = self.both(step, fixed, r)?;
        let begin = r.prove_trans_in(ctx, start, lift).ok()?;
        let inner = self.mul(inv, den);
        let pair_den = self.mul(pair, den);
        let assoc = self.s.law(&pair_den, Some(&self.mul(num, &inner)), r)?;
        let through = r.prove_trans_in(ctx, begin, assoc).ok()?;
        let redex = self.mul(den, inv);
        let flip = self.s.law(&inner, Some(&redex), r)?;
        let _ = self.s.prove_side_condition(&redex, den, r);
        let cancel = self.s.law(&redex, None, r)?;
        let Eq(Set, _, unit) = cancel.statement().term() else {
            return None;
        };
        let finish = self.s.law(&self.mul(num, unit), Some(num), r)?;
        let pair_pf = r.prove_trans_in(ctx, flip, cancel).ok()?;
        let fixed = r.prove_refl(&ctx.scoped_term(num).ok()?).ok()?;
        let inside = self.both(fixed, pair_pf, r)?;
        let reduced = r.prove_trans_in(ctx, through, inside).ok()?;
        r.prove_trans_in(ctx, reduced, finish).ok()
    }

    fn expand_quotient(
        &mut self,
        def: &Term<G>,
        num: &Term<G>,
        den: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for j in 0..self.s.rules.len() {
            let (_, n, _, tail) = self.s.rules[j];
            let Eq(Set, a, c) = tail else { continue };
            for (from, to) in [(a, c), (c, a)] {
                if !matches!(from.as_ref(), App(..)) || !matches!(to.as_ref(), App(..)) {
                    continue;
                }
                self.s.b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !matching::match_trigger(from, def, &mut slots, self.s.b)? {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let value = instantiate_many(to, &args);
                let Some((op, x, App(_, d))) = split(&value) else {
                    continue;
                };
                if op == self.op && x == num && d.as_ref() == den {
                    return self.s.law(def, Some(&value), r);
                }
            }
        }
        None
    }
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    fn prove_side_condition(
        &mut self,
        redex: &Term<G>,
        den: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<()> {
        for j in 0..self.rules.len() {
            let (i, n, _, tail) = self.rules[j];
            let Eq(Set, from, _) = tail else { continue };
            if n != 1 {
                continue;
            }
            self.b.consume_work(1).then_some(())?;
            if !match_pattern(from, redex, 1, 0, &mut [Some(den.clone())]) {
                continue;
            }
            let (_, mut body) = strip_foralls(r.premises().get(i)?.fact.term());
            while let Imp(input, next) = body {
                body = next;
                if !matches!(input.as_ref(), Not(..)) {
                    continue;
                }
                let goal = felix_core::instantiate_canonical(den, input);
                let Not(prop) = &goal else { continue };
                let Eq(Set, a, c) = prop.as_ref() else {
                    continue;
                };
                if a.as_ref() != den || self.local.known(&goal, r).is_some() {
                    continue;
                }
                if let Some(pf) = self.trial(r, |s, r| s.irreflexive(den, c, r)) {
                    self.cache.push((goal, pf));
                    return Some(());
                }
            }
        }
        None
    }

    /// R(c,d) and not R(d,d) imply d != c. The typing rule may hold
    /// only for d, so derive the contradiction at d in both orientations.
    fn irreflexive(
        &mut self,
        d: &Term<G>,
        c: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        for j in 0..self.rules.len() {
            let (i, n, steps, out) = self.rules[j];
            let Not(atom) = out else { continue };
            if n != 1 {
                continue;
            }
            self.b.consume_work(steps + 2).then_some(())?;
            let diag = felix_core::instantiate_canonical(d, atom);
            let Some((rel, x, y)) = split(&diag) else {
                continue;
            };
            if x != d || y != d {
                continue;
            }
            for (a, v, first) in [(c, d, true), (d, c, false)] {
                let off = Term::app(Term::app(rel.clone(), a.clone()), v.clone());
                let Some(edge) = self.local.known(&off, r) else {
                    continue;
                };
                let src = r.use_premise_in(ctx, i).ok()?;
                let neg =
                    backchain::apply_with(ctx, src, steps, [d.clone()].into_iter(), r, |g, r| {
                        self.guard(g, r)
                    })?;
                let hyp = ctx
                    .scoped_term(&Eq(Set, d.clone().into(), c.clone().into()))
                    .ok()?;
                let ext = ctx.extend_hypothesis(hyp.clone());
                let eq = r.use_hypothesis_in(&ext, 0).ok()?;
                let rev = r.prove_symm_in(&ext, eq).ok()?;
                let same = r.prove_refl(&ext.scoped_term(d).ok()?).ok()?;
                let op = r.prove_refl(&ext.scoped_term(rel).ok()?).ok()?;
                let (l, t) = if first { (rev, same) } else { (same, rev) };
                let fun = r.prove_cong_app(op, l).ok()?;
                let both = r.prove_cong_app(fun, t).ok()?;
                let pos = r.prove_eq_mp(both, edge.weaken_hypotheses(1)).ok()?;
                let fal = r
                    .prove_not_elim_in(&ext, pos, neg.weaken_hypotheses(1))
                    .ok()?;
                return r.prove_not_intro_in(ctx, hyp, fal).ok();
            }
        }
        None
    }
}
