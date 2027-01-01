//! Multiply a named sum by a common right factor. Prove distribution
//! for each internal node, checking all type requirements along the way.
use super::*;
pub(super) fn shape<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    l: &Term<G>,
    goal: &Term<G>,
) -> Option<(&'a Term<G>, &'a Term<G>)> {
    let (mul, k, s) = split(goal)?;
    let (add, x, y) = split(s)?;
    if add == mul || !matches!(split(x),Some((g,..)) if g==mul) || !matches!(y, App(..)) {
        return None;
    }
    for pair in ctx.hypotheses().iter().filter_map(|h| other(h.term(), l)) {
        let Some((g, u, _)) = split(pair) else {
            continue;
        };
        if g != mul {
            continue;
        }
        for named in ctx.hypotheses().iter().filter_map(|h| other(h.term(), u)) {
            if matches!(split(named),Some((f,b,v)) if f==mul && b==k && matches!(split(v),Some((j,..)) if j==add))
            {
                return Some((pair, named));
            }
        }
    }
    None
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    pub(super) fn projected_guard(
        &mut self,
        goal: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        for (local, i, n, steps, out) in self
            .rules
            .iter()
            .copied()
            .map(|(i, n, s, o)| (false, i, n, s, o))
            .chain(ctx.hypotheses().iter().enumerate().map(|(i, h)| {
                let (n, s, o) = conclusion(h.term());
                (true, i, n, s, o)
            }))
            .filter(|(_, _, n, s, o)| *n > 0 && *n <= 4 && *s <= 8 && matches!(o, And(..)))
            .collect::<Vec<_>>()
        {
            let Some(parts) = backchain::conjuncts(out) else {
                continue;
            };
            for part in parts {
                if !matches!(part, App(..)) {
                    continue;
                }
                self.b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(part, goal, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                self.b.consume_work(steps).then_some(())?;
                if let Some(pf) = self.trial(r, |s, r| {
                    let src = if local {
                        r.use_hypothesis_in(ctx, i).ok()?
                    } else {
                        r.use_premise_in(ctx, i).ok()?
                    };
                    let both =
                        backchain::apply_with(ctx, src, steps, args.into_iter(), r, |g, r| {
                            s.guard(g, r)
                        })?;
                    backchain::project(ctx, both, goal, r)
                }) {
                    return Some(pf);
                }
            }
        }
        None
    }

    pub(super) fn distribute(
        &mut self,
        l: &Term<G>,
        goal: &Term<G>,
        (pair, named): (&Term<G>, &Term<G>),
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        let (mul, _, z) = split(pair)?;
        let (_, k, body) = split(named)?;
        let (_, _, rhs) = split(goal)?;
        let (add, _, _) = split(rhs)?;
        let mut p = Product { op: mul, s: self };
        let start = p.s.local.congruence(l, pair, r)?;
        let step = p.s.local.congruence(pair, &p.mul(named, z), r)?;
        let proof = r.prove_trans_in(ctx, start, step).ok()?;
        let assoc =
            p.s.law(&p.mul(named, z), Some(&p.mul(k, &p.mul(body, z))), r)?;
        let proof = r.prove_trans_in(ctx, proof, assoc).ok()?;
        let child = p.expand_right(body, z, add, rhs, MAX_DEPTH, r)?;
        let stay = p.s.local.congruence(k, k, r)?;
        let lift = p.both(stay, child, r)?;
        r.prove_trans_in(ctx, proof, lift).ok()
    }
}
impl<G: Clone + Ord> Product<'_, '_, '_, G> {
    fn expand_right(
        &mut self,
        body: &Term<G>,
        z: &Term<G>,
        add: &Term<G>,
        goal: &Term<G>,
        fuel: usize,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if fuel == 0 || !self.s.b.consume_work(1) {
            return None;
        }
        let orig = self.mul(body, z);
        if &orig == goal {
            return self.s.local.congruence(&orig, goal, r);
        }
        let (g, a, b) = split(body)?;
        let (f, x, y) = split(goal)?;
        if g != add || f != add {
            return None;
        }
        let pair = Term::app(Term::app(add.clone(), self.mul(a, z)), self.mul(b, z));
        let pf = self.s.law(&orig, Some(&pair), r)?;
        let left = self.expand_right(a, z, add, x, fuel - 1, r)?;
        let right = self.expand_right(b, z, add, y, fuel - 1, r)?;
        let mut sum = Product { op: add, s: self.s };
        let lift = sum.both(left, right, r)?;
        r.prove_trans_in(self.s.local.ctx, pf, lift).ok()
    }
}
