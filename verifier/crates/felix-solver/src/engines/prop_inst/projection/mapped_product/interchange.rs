//! Align the sum of two binary combinations with the operation lifted
//! to a pair. Every distribution, regrouping and evaluation is imported
//! or a local hypothesis, including all domain side conditions.
use super::*;
use Term::{Forall, Imp};

pub(super) fn shape<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    l: &Term<G>,
    t: &Term<G>,
) -> Option<&'a Term<G>> {
    let (head, _, args) = split(t)?;
    let (_, a, c) = split(args)?;
    if !matches!((a, c), (App(..), App(..))) || !matches!(head, Term::Global(_)) {
        return None;
    }
    ctx.hypotheses()
        .iter()
        .filter_map(|h| other(h.term(), l))
        .find(|u| {
            let Some((plus, ab, product)) = split(u) else {
                return false;
            };
            let Some((f, _, _)) = split(ab) else {
                return false;
            };
            let Some((times, x, y)) = split(product) else {
                return false;
            };
            f == plus
                && times != plus
                && [x, y]
                    .iter()
                    .any(|v| matches!(split(v),Some((m,..)) if m==plus))
        })
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    // A result type need not determine the input domain of an application.
    // Bind the missing parameter against a projected local typing fact.
    pub(super) fn bind_guard(
        &mut self,
        i: usize,
        n: usize,
        slots: &mut Vec<Option<Term<G>>>,
        r: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        let mut t = r.premises().get(i)?.fact.term();
        for _ in 0..n {
            let Forall(_, body) = t else {
                return None;
            };
            t = body;
        }
        let Imp(input, _) = t else {
            return None;
        };
        let App(..) = input.as_ref() else {
            return None;
        };
        for h in self.local.ctx.hypotheses() {
            let Some(parts) = backchain::conjuncts(h.term()) else {
                continue;
            };
            for part in parts {
                self.b.consume_work(1).then_some(())?;
                let mut next = slots.clone();
                if match_pattern(input, part, n, 0, &mut next) && next.iter().all(Option::is_some) {
                    *slots = next;
                    return Some(());
                }
            }
        }
        None
    }
    pub(super) fn interchange(
        &mut self,
        l: &Term<G>,
        expanded: &Term<G>,
        target: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        let (op, ab, prod) = split(expanded)?;
        let (_, a, b) = split(ab)?;
        let (times, x, y) = split(prod)?;
        let left = matches!(split(x),Some((f,..)) if f==op);
        let (f, u, v) = split(if left { x } else { y })?;
        if f != op {
            return None;
        }
        let term = |m: &Term<G>, x: &Term<G>, y: &Term<G>| {
            Term::app(Term::app(m.clone(), x.clone()), y.clone())
        };
        let factor = |t| {
            if left {
                term(times, t, y)
            } else {
                term(times, x, t)
            }
        };
        let c = factor(u);
        let d = factor(v);
        let plus = |a: &Term<G>, b: &Term<G>| term(op, a, b);
        let ac = plus(a, &c);
        let bd = plus(b, &d);
        let cd = plus(&c, &d);
        let desired = plus(&ac, &bd);
        let (_, _, args) = split(target)?;
        let (_, arg1, arg2) = split(args)?;
        let mut finish = None;
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let (n, steps, out) = conclusion(h.term());
            if n != 2 || steps > 6 || !matches!(out, And(..) | Eq(Set, ..)) {
                continue;
            }
            self.b.consume_work(steps + 1).then_some(())?;
            for (x, y) in [(&ac, &bd), (&bd, &ac)] {
                if !self.local.compatible(arg1, x, MAX_DEPTH)
                    || !self.local.compatible(arg2, y, MAX_DEPTH)
                {
                    continue;
                }
                let args = [x.clone(), y.clone()];
                let goal = Eq(Set, target.clone().into(), desired.clone().into());
                let instance = instantiate_many(out, &args);
                let Some(parts) = backchain::conjuncts(&instance) else {
                    continue;
                };
                for part in parts {
                    let Eq(Set, eval, value) = part else { continue };
                    if **value != desired || !self.local.compatible(target, eval, MAX_DEPTH) {
                        continue;
                    }
                    let Some(proof) = self.trial(r, |s, r| {
                        let rule = r.use_hypothesis_in(ctx, i).ok()?;
                        let both = backchain::apply_with(
                            ctx,
                            rule,
                            steps,
                            args.iter().cloned(),
                            r,
                            |g, r| s.guard(g, r),
                        )?;
                        let law = if both.statement().term() == part {
                            both
                        } else {
                            backchain::project(ctx, both, part, r)?
                        };
                        let align = s.local.congruence(target, eval, r)?;
                        let pf = r.prove_trans_in(ctx, align, law).ok()?;
                        if pf.statement().term() != &goal {
                            return None;
                        }
                        r.prove_symm_in(ctx, pf).ok()
                    }) else {
                        continue;
                    };
                    finish = Some(proof);
                    break;
                }
                if finish.is_some() {
                    break;
                }
            }
            if finish.is_some() {
                break;
            }
        }
        let finish = finish?;
        let mut p = Product { op, s: self };
        let mut proof = p.s.local.congruence(l, expanded, r)?;
        let stay = p.s.local.congruence(ab, ab, r)?;
        let distribute = p.s.law(prod, Some(&cd), r)?;
        let lift = p.both(stay, distribute, r)?;
        proof = r.prove_trans_in(ctx, proof, lift).ok()?;
        let exchange = p.exchange([a, b, &c, &d], r)?;
        let proof = r.prove_trans_in(ctx, proof, exchange).ok()?;
        r.prove_trans_in(ctx, proof, finish).ok()
    }
}
impl<G: Clone + Ord> Product<'_, '_, '_, G> {
    fn exchange(
        &mut self,
        [a, b, c, d]: [&Term<G>; 4],
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.s.local.ctx;
        let op = self.op;
        let plus =
            |x: &Term<G>, y: &Term<G>| Term::app(Term::app(op.clone(), x.clone()), y.clone());
        let ab = &plus(a, b);
        let cd = plus(c, d);
        let bd = plus(b, d);
        let desired = plus(&plus(a, c), &bd);
        let p = self;
        // (a+b)+(c+d) = a+(b+(c+d)) = a+((b+c)+d)
        //             = a+((c+b)+d) = a+(c+(b+d)) = (a+c)+(b+d).
        let bcd = plus(b, &cd);
        let first = p.s.law(&plus(ab, &cd), Some(&plus(a, &bcd)), r)?;
        let mut proof = first;
        let bc = plus(b, c);
        let cb = plus(c, b);
        let mut mid = p.s.law(&bcd, Some(&plus(&bc, d)), r)?;
        let swap = p.s.law(&bc, Some(&cb), r)?;
        let stay = p.s.local.congruence(d, d, r)?;
        let swapped = p.both(swap, stay, r)?;
        mid = r.prove_trans_in(ctx, mid, swapped).ok()?;
        let cbd = plus(c, &bd);
        let assoc = p.s.law(&plus(&cb, d), Some(&cbd), r)?;
        mid = r.prove_trans_in(ctx, mid, assoc).ok()?;
        let stay = p.s.local.congruence(a, a, r)?;
        let lifted = p.both(stay, mid, r)?;
        proof = r.prove_trans_in(ctx, proof, lifted).ok()?;
        let last = p.s.law(&plus(a, &cbd), Some(&desired), r)?;
        let proof = r.prove_trans_in(ctx, proof, last).ok()?;
        Some(proof)
    }
}

pub(super) fn difference_shape<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    l: &Term<G>,
    t: &Term<G>,
) -> bool {
    let Some((op, ab, neg)) = split(t) else {
        return false;
    };
    let App(f, cd) = neg else { return false };
    if !matches!(f.as_ref(), Term::Global(_))
        || !matches!(split(ab),Some((g,..)) if g==op)
        || !matches!(split(cd),Some((g,..)) if g==op)
    {
        return false;
    }
    ctx.hypotheses().iter().any(|h| {
        if !matches!(h.term(), And(..)) {
            return false;
        }
        backchain::conjuncts(h.term()).is_some_and(|items| {
            items.into_iter().any(|part| {
                other(part, l)
                    .is_some_and(|rhs| matches!(split(rhs),Some((g,_,App(h,_))) if g==op && h==f))
            })
        })
    })
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    // Use local aliases to expand (a-b)-(c-d), then import the laws
    // distributing negation over a sum and cancelling two negations.
    pub(super) fn difference(
        &mut self,
        l: &Term<G>,
        t: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        let (op, ad, n) = split(t)?;
        let App(neg, bc) = n else { return None };
        let (_, a, d) = split(ad)?;
        let (_, b, c) = split(bc)?;
        let minus = |v: &Term<G>| Term::app(neg.as_ref().clone(), v.clone());
        let mut p = Product { op, s: self };
        let nb = minus(b);
        let nc = minus(c);
        let nd = minus(d);
        let ab = p.mul(a, &nb);
        let cd = p.mul(c, &nd);
        let expanded = p.mul(&ab, &minus(&cd));
        let mut proof = None;
        for h in ctx.hypotheses() {
            if !matches!(h.term(), And(..)) {
                continue;
            }
            for t in backchain::conjuncts(h.term())? {
                let Some(pair) = other(t, l) else { continue };
                if !p.s.local.compatible(pair, &expanded, MAX_DEPTH) {
                    continue;
                }
                let start = p.s.local.congruence(l, pair, r)?;
                let expand = p.s.local.congruence(pair, &expanded, r)?;
                proof = Some(r.prove_trans_in(ctx, start, expand).ok()?);
                break;
            }
            if proof.is_some() {
                break;
            }
        }
        let start = proof?;
        let nd2 = minus(&nd);
        let dist = p.s.law(&minus(&cd), Some(&p.mul(&nc, &nd2)), r)?;
        let twice = p.s.law(&nd2, Some(d), r)?;
        let stay = p.s.local.congruence(&nc, &nc, r)?;
        let lifted = p.both(stay, twice, r)?;
        let right = r.prove_trans_in(ctx, dist, lifted).ok()?;
        let flip = p.s.law(&p.mul(&nc, d), Some(&p.mul(d, &nc)), r)?;
        let right = r.prove_trans_in(ctx, right, flip).ok()?;
        let stay = p.s.local.congruence(&ab, &ab, r)?;
        let lift = p.both(stay, right, r)?;
        let start = r.prove_trans_in(ctx, start, lift).ok()?;
        let mid = p.exchange([a, &nb, d, &nc], r)?;
        let proof = r.prove_trans_in(ctx, start, mid).ok()?;
        let end = p.s.law(&p.mul(&nb, &nc), Some(n), r)?;
        let stay = p.s.local.congruence(ad, ad, r)?;
        let last = p.both(stay, end, r)?;
        r.prove_trans_in(ctx, proof, last).ok()
    }
}
