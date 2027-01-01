//! Prove a four-factor cancellation by specializing the actual algebraic
//! laws. The result can be an ordinary product or an application of a
//! named graph. Neither the graph evaluation nor any guard is assumed.
use super::*;
mod distribution;
mod interchange;
mod quotient;
mod mapped_sum;
use CoreType::{Prop, Set};
use Term::{And, App, Eq, Lam};

#[cfg(test)]
mod tests;

type Triple<'a, G> = (&'a Term<G>, &'a Term<G>, &'a Term<G>);
type Rule<'a, G> = (usize, usize, usize, &'a Term<G>);

fn split<G>(t: &Term<G>) -> Option<Triple<'_, G>> {
    let App(f, y) = t else { return None };
    let App(op, x) = f.as_ref() else { return None };
    Some((op, x, y))
}

fn other<'a, G: std::cmp::Eq>(t: &'a Term<G>, name: &Term<G>) -> Option<&'a Term<G>> {
    match t {
        Eq(Set, a, b) if a.as_ref() == name => Some(b),
        Eq(Set, a, b) if b.as_ref() == name => Some(a),
        _ => None,
    }
}

fn factors<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    t: &'a Term<G>,
    op: &Term<G>,
) -> Option<(&'a Term<G>, &'a Term<G>)> {
    std::iter::once(t)
        .chain(ctx.hypotheses().iter().filter_map(|h| other(h.term(), t)))
        .find_map(|u| {
            let (head, a, b) = split(u)?;
            (head == op).then_some((a, b))
        })
}

fn graph<'a, G: Clone + Ord>(ctx: &'a ProofContext<G>, name: &Term<G>) -> Option<Triple<'a, G>> {
    ctx.hypotheses().iter().find_map(|h| {
        let value = other(h.term(), name)?;
        let App(_, f) = value else { return None };
        let Lam(Set, body) = f.as_ref() else {
            return None;
        };
        Some((value, f.as_ref(), body.as_ref()))
    })
}

/// Inspect nested applications before looking through local aliases.
/// At least one pair must be visible and the result must agree in shape.
fn relevant<G: Clone + Ord>(ctx: &ProofContext<G>, l: &Term<G>, t: &Term<G>) -> bool {
    let (Some((op, a, b)), Some((head, name, _))) = (split(l), split(t)) else {
        return false;
    };
    let visible = |s: &Term<G>| matches!(split(s),Some((f,..)) if f==op);
    if !(visible(a) || visible(b)) {
        return false;
    }
    if op != head && graph(ctx, name).is_none() {
        return false;
    }
    let (Some((x, y)), Some((w, z))) = (factors(ctx, a, op), factors(ctx, b, op)) else {
        return false;
    };
    // At least one pair of factors must be structurally related, e.g. u
    // and inv(u). This is just a filter, never a cancellation rule.
    let wraps = |s: &Term<G>, u: &Term<G>| matches!(s,App(_,a) if a.as_ref()==u);
    [x, y]
        .into_iter()
        .any(|v| [w, z].into_iter().any(|u| wraps(v, u) || wraps(u, v)))
}

/// A cancellation needs an equation with a potentially matching head
/// and a closed result. Check only immediate arguments here. The full
/// free-index traversal and proof remain mandatory in Search::law.
fn permits_cancellation<G: Clone + Ord>(rule: &Rule<'_, G>, op: &Term<G>) -> bool {
    let (_, n, _, tail) = *rule;
    let Eq(Set, a, b) = tail else { return false };
    for (from, to) in [(a, b), (b, a)] {
        if matches!(to.as_ref(), Term::Bound(_))
            || matches!(to.as_ref(),App(f,x) if matches!(f.as_ref(),Term::Bound(_)) || matches!(x.as_ref(),Term::Bound(_)))
        {
            continue;
        }
        let App(head, _) = from.as_ref() else {
            continue;
        };
        match head.as_ref() {
            Term::Bound(_) => return true,
            App(f, _) if match_pattern(f, op, n, 0, &mut vec![None; n]) => return true,
            _ => (),
        }
    }
    false
}

pub(in crate::engines::prop_inst) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, t) = p.goal.term() else {
        return None;
    };
    if p.ctx.hypotheses().len() > 96 || p.premises.len() > 160 {
        return None;
    }
    if let Some(pf) = quotient::try_prove(p, budget, rec, work) {
        return Some(pf);
    }
    if facts::indexed::candidate(p) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| facts::indexed::derive(p, b, r)) {
            return Some(pf);
        }
    }
    for (a, c, rev) in [(l, t, false), (t, l, true)] {
        let expanded = interchange::shape(p.ctx, a, c);
        let product = distribution::shape(p.ctx, a, c);
        let maps = mapped_sum::shape(p.ctx, a, c);
        if maps.is_some()
            || product.is_some()
            || expanded.is_some()
            || interchange::difference_shape(p.ctx, a, c)
        {
            if let Some(proof) = attempt(budget, rec, work, |b, r| {
                b.consume_work(p.ctx.hypotheses().len() + p.premises.len())
                    .then_some(())?;
                let rules = p
                    .premises
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| {
                        let (n, steps, tail) = conclusion(p.fact.term());
                        (n <= 8 && steps <= 16).then_some((i, n, steps, tail))
                    })
                    .collect();
                let mut s = Search {
                    local: Local::projected(p.ctx, b)?,
                    b,
                    rules,
                    cache: vec![],
                    pending: vec![],
                    infer_domain: true,
                    project_guards: product.is_some(),
                    maps: maps.is_some(),
                };
                let pf = if let Some(map) = maps {
                    s.mapped_sum(a, c, map, r)?
                } else if let Some(data) = product {
                    s.distribute(a, c, data, r)?
                } else {
                    match expanded {
                        Some(u) => s.interchange(a, u, c, r)?,
                        None => s.difference(a, c, r)?,
                    }
                };
                if rev {
                    r.prove_symm_in(p.ctx, pf).ok()
                } else {
                    Some(pf)
                }
            }) {
                return Some(proof);
            }
        }
    }
    if p.premises.len() > 64 {
        return None;
    }
    let reverse = !relevant(p.ctx, l, t);
    if reverse && !relevant(p.ctx, t, l) {
        return None;
    }
    attempt(budget, rec, work, |b, r| {
        b.consume_work(p.premises.len()).then_some(())?;
        let rules = p
            .premises
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let (n, steps, tail) = conclusion(p.fact.term());
                (n <= 8 && steps <= 16).then_some((i, n, steps, tail))
            })
            .collect::<Vec<_>>();
        let (op, _, _) = split(if reverse { t } else { l })?;
        if !rules.iter().any(|rule| permits_cancellation(rule, op)) {
            return None;
        }
        b.consume_work(p.ctx.hypotheses().len()).then_some(())?;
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
        if reverse {
            let pf = s.solve(t, l, r)?;
            r.prove_symm_in(p.ctx, pf).ok()
        } else {
            s.solve(l, t, r)
        }
    })
}

struct Search<'a, 'b, G> {
    local: Local<'a, G>,
    b: &'b mut BudgetTracker,
    rules: Vec<Rule<'a, G>>,
    cache: Vec<(Term<G>, BuiltProof<G>)>,
    pending: Vec<Term<G>>,
    infer_domain: bool,
    project_guards: bool,
    maps: bool,
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    fn trial<'c>(
        &mut self,
        r: &mut ProofReconstructor<'c, G>,
        f: impl FnOnce(&mut Self, &mut ProofReconstructor<'c, G>) -> Option<BuiltProof<G>>,
    ) -> Option<BuiltProof<G>> {
        let mark = r.checkpoint();
        let size = self.cache.len();
        let result = f(self, r);
        if result.is_none() {
            self.local.discard_cache();
            self.cache.truncate(size);
            r.rollback(mark);
        }
        result
    }

    fn solve(
        &mut self,
        l: &Term<G>,
        t: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        let (op, a, b) = split(l)?;
        if ctx.scoped_term(op).ok()?.core_type() != &CoreType::arrow(Set, CoreType::arrow(Set, Set))
        {
            return None;
        }
        let (x, y) = factors(ctx, a, op)?;
        let (w, z) = factors(ctx, b, op)?;
        let (end, proof) = self.evaluate(t, op, r)?;
        let (head, first, last) = split(&end)?;
        if head != op {
            return None;
        }
        let product = Product { op, s: self };
        // Each pair and the two groups can be swapped. Prefer the order
        // already present in the goal and avoid generating a full AC orbit.
        for (left, right, swap) in [((x, y), (w, z), false), ((w, z), (x, y), true)] {
            for (x, y) in [left, (left.1, left.0)] {
                for (w, z) in [right, (right.1, right.0)] {
                    product.s.b.consume_work(1).then_some(())?;
                    let matches = |a, b| {
                        product.s.local.compatible(a, first, MAX_DEPTH)
                            && product.s.local.compatible(b, last, MAX_DEPTH)
                    };
                    let flip = !matches(x, w);
                    if flip && !matches(w, x) {
                        continue;
                    }
                    let mut attempt = |s: &mut Self, r: &mut ProofReconstructor<'_, G>| {
                        let mut p = Product { op, s };
                        let mut pf = p.cancel(l, swap, [x, y, w, z], r)?;
                        let result = if flip {
                            let step = p.s.law(&p.mul(x, w), Some(&p.mul(w, x)), r)?;
                            pf = r.prove_trans_in(ctx, pf, step).ok()?;
                            p.mul(w, x)
                        } else {
                            p.mul(x, w)
                        };
                        let align = p.s.local.congruence(&result, &end, r)?;
                        let via = r.prove_trans_in(ctx, pf, align).ok()?;
                        r.prove_trans_in(ctx, via, proof.clone()).ok()
                    };
                    if let Some(pf) = product.s.trial(r, &mut attempt) {
                        return Some(pf);
                    }
                }
            }
        }
        None
    }

    /// Derive evaluated = target. Beta-convert only the resulting
    /// application, after proving the actual evaluation rule.
    fn evaluate(
        &mut self,
        t: &Term<G>,
        op: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<(Term<G>, BuiltProof<G>)> {
        let ctx = self.local.ctx;
        let (apply, name, arg) = split(t)?;
        if apply == op {
            return Some((t.clone(), r.prove_refl(&ctx.scoped_term(t).ok()?).ok()?));
        }
        let (value, f, body) = graph(ctx, name)?;
        let arg_size = prop_term_size_bounded(arg, 32);
        let size = prop_term_size_bounded(body, 128) + arg_size;
        if arg_size >= 32 || size >= 128 || !self.b.consume_work(size) {
            return None;
        }
        let named = Term::app(Term::app(apply.clone(), value.clone()), arg.clone());
        let raw = Term::app(f.clone(), arg.clone());
        let end = felix_core::instantiate_canonical(arg, body);
        let norm = ctx
            .scoped_term(&Eq(Set, named.clone().into(), end.clone().into()))
            .ok()?;
        let step = self.law(&named, Some(&raw), r)?;
        let beta = r.prove_convert_in(ctx, step, &norm).ok()?;
        let alias = self.local.congruence(t, &named, r)?;
        let result = r.prove_trans_in(ctx, alias, beta).ok()?;
        Some((end, r.prove_symm_in(ctx, result).ok()?))
    }

    /// None requests a contraction to a closed term. Never infer that
    /// this term is neutral without proving the corresponding unit law.
    fn law(
        &mut self,
        from: &Term<G>,
        to: Option<&Term<G>>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        for j in 0..self.rules.len() {
            let (i, n, steps, tail) = self.rules[j];
            let Eq(Set, l, rhs) = tail else { continue };
            for (a, b, rev) in [(l, rhs, false), (rhs, l, true)] {
                if !matches!(a.as_ref(), App(..)) {
                    continue;
                }
                self.b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(a, from, n, 0, &mut slots) {
                    continue;
                }
                if let Some(to) = to {
                    if !match_pattern(b, to, n, 0, &mut slots) {
                        continue;
                    }
                } else if !felix_core::canonical_free_indices_with(
                    &mut || self.b.consume_work(1).then_some(()).ok_or(()),
                    b,
                )
                .ok()?
                .is_empty()
                {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                self.b.consume_work(steps + 1).then_some(())?;
                if let Some(pf) = self.trial(r, |s, r| {
                    let src = r.use_premise_in(ctx, i).ok()?;
                    let pf =
                        backchain::apply_with(ctx, src, steps, args.into_iter(), r, |g, r| {
                            s.guard(g, r)
                        })?;
                    if rev {
                        r.prove_symm_in(ctx, pf).ok()
                    } else {
                        Some(pf)
                    }
                }) {
                    return Some(pf);
                }
            }
        }
        None
    }

    fn guard(
        &mut self,
        goal: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !self.b.consume_work(1) || self.pending.len() >= MAX_DEPTH || self.pending.contains(goal)
        {
            return None;
        }
        if let Some((_, pf)) = self.cache.iter().find(|(g, _)| g == goal) {
            return Some(pf.clone());
        }
        if let Some(pf) = self.local.known(goal, r) {
            return Some(pf);
        }
        self.pending.push(goal.clone());
        let pf = if self.maps {
            self.trial(r, |s, r| s.local_instance(goal, r))
                .or_else(|| self.trial(r, |s, r| s.inclusion(goal, r)))
        } else {
            None
        };
        let pf = pf.or_else(|| self.derive(goal, r)).or_else(|| {
            if self.project_guards {
                self.projected_guard(goal, r)
            } else {
                None
            }
        });
        self.pending.pop();
        let pf = pf?;
        self.cache.push((goal.clone(), pf.clone()));
        Some(pf)
    }

    fn derive(
        &mut self,
        goal: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let And(a, b) = goal {
            let pa = self.guard(a, r)?;
            let pb = self.guard(b, r)?;
            return r.prove_and_intro(pa, pb).ok();
        }
        let ctx = self.local.ctx;
        for j in 0..self.rules.len() {
            let (i, n, steps, tail) = self.rules[j];
            let (outputs, source) = match tail {
                App(..) => (vec![tail], None),
                Eq(Prop, a, b) if n == steps => (backchain::conjuncts(b)?, Some(a)),
                _ => continue,
            };
            for atom in outputs {
                self.b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(atom, goal, n, 0, &mut slots) {
                    continue;
                }
                if slots.iter().any(Option::is_none)
                    && self.infer_domain
                    && (if self.maps {
                        self.bind_type(i, n, &mut slots, r)
                    } else {
                        self.bind_guard(i, n, &mut slots, r)
                    })
                    .is_none()
                {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                self.b.consume_work(steps).then_some(())?;
                if let Some(pf) = self.trial(r, |s, r| {
                    let rule = r.use_premise_in(ctx, i).ok()?;
                    let pf = backchain::apply_with(
                        ctx,
                        rule,
                        steps,
                        args.iter().cloned(),
                        r,
                        |g, r| s.guard(g, r),
                    )?;
                    let Some(a) = source else {
                        return Some(pf);
                    };
                    let fact = s.guard(&instantiate_many(a, &args), r)?;
                    let both = r.prove_eq_mp(pf, fact).ok()?;
                    if both.statement().term() == goal {
                        Some(both)
                    } else {
                        backchain::project(ctx, both, goal, r)
                    }
                }) {
                    return Some(pf);
                }
            }
        }
        None
    }
}

struct Product<'a, 'b, 'c, G> {
    op: &'a Term<G>,
    s: &'a mut Search<'b, 'c, G>,
}

impl<G: Clone + Ord> Product<'_, '_, '_, G> {
    fn mul(&self, x: &Term<G>, y: &Term<G>) -> Term<G> {
        Term::app(Term::app(self.op.clone(), x.clone()), y.clone())
    }

    fn both(
        &mut self,
        a: BuiltProof<G>,
        b: BuiltProof<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let head = self.s.local.congruence(self.op, self.op, r)?;
        let lhs = r.prove_cong_app(head, a).ok()?;
        r.prove_cong_app(lhs, b).ok()
    }

    fn align(
        &mut self,
        source: &Term<G>,
        x: &Term<G>,
        y: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let desired = self.mul(x, y);
        if self.s.local.compatible(source, &desired, MAX_DEPTH) {
            return self.s.local.congruence(source, &desired, r);
        }
        let reverse = self.mul(y, x);
        let start = self.s.local.congruence(source, &reverse, r)?;
        let swap = self.s.law(&reverse, Some(&desired), r)?;
        r.prove_trans_in(self.s.local.ctx, start, swap).ok()
    }

    // (x*y)*(z*w) = ((x*y)*z)*w = (x*(y*z))*w = (x*e)*w = x*w.
    fn cancel(
        &mut self,
        l: &Term<G>,
        swap: bool,
        [x, y, w, z]: [&Term<G>; 4],
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.s.local.ctx;
        let (_, a, b) = split(l)?;
        let xy = self.mul(x, y);
        let zw = self.mul(z, w);
        let yz = self.mul(y, z);
        let cancel = self.s.law(&yz, None, r)?;
        let Eq(Set, _, unit) = cancel.statement().term() else {
            return None;
        };
        let fixed = self.s.local.congruence(x, x, r)?;
        let neutral = if let Some(pf) = self.s.law(&self.mul(x, unit), Some(x), r) {
            let aligned = self.both(fixed, cancel, r)?;
            r.prove_trans_in(ctx, aligned, pf).ok()?
        } else {
            // Swap before cancelling. Closure can prove that the product
            // belongs to the domain without a separate guard for the unit.
            let ex = self.mul(unit, x);
            let flip = self.s.law(&self.mul(x, &yz), Some(&self.mul(&yz, x)), r)?;
            let reduce = self.s.law(&ex, Some(x), r)?;
            let aligned = self.both(cancel, fixed, r)?;
            let before = r.prove_trans_in(ctx, flip, aligned).ok()?;
            r.prove_trans_in(ctx, before, reduce).ok()?
        };
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let left = self.align(a, x, y, r)?;
        let right = self.align(b, z, w, r)?;
        let proof = if swap {
            let start = self.both(right, left, r)?;
            let flip = self
                .s
                .law(&self.mul(&zw, &xy), Some(&self.mul(&xy, &zw)), r)?;
            r.prove_trans_in(ctx, start, flip).ok()?
        } else {
            self.both(left, right, r)?
        };
        let xyz = self.mul(&xy, z);
        let group = self
            .s
            .law(&self.mul(&xy, &zw), Some(&self.mul(&xyz, w)), r)?;
        let through = r.prove_trans_in(ctx, proof, group).ok()?;
        let assoc = self.s.law(&xyz, Some(&self.mul(x, &yz)), r)?;
        let eq = r.prove_trans_in(ctx, assoc, neutral).ok()?;
        let fixed = self.s.local.congruence(w, w, r)?;
        let lift = self.both(eq, fixed, r)?;
        r.prove_trans_in(ctx, through, lift).ok()
    }
}
