//! A pair of equalities shares a midpoint. First evaluate a composition
//! using a named graph inside an evaluation map. Then specialize the
//! pointwise law at the midpoint, proving all function-space memberships.
use super::*;
use CoreType::Set;
use Term::{And, App, Eq, Imp, Lam};
#[cfg(test)]
mod tests;

type Triple<'a, G> = (&'a Term<G>, &'a Term<G>, &'a Term<G>);
fn split<G>(t: &Term<G>) -> Option<Triple<'_, G>> {
    let App(h, y) = t else { return None };
    let App(f, x) = h.as_ref() else { return None };
    Some((f, x, y))
}
fn path<G: Clone + Ord>(g: &Term<G>) -> Option<Triple<'_, G>> {
    let And(first, last) = g else { return None };
    let (Eq(Set, a, b), Eq(Set, x, c)) = (first.as_ref(), last.as_ref()) else {
        return None;
    };
    (b == x).then_some((a, b, c))
}
pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if p.premises.is_empty() || p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    let Some((a, m, _)) = path(p.goal.term()) else {
        return false;
    };
    let (Some((h, fg, _)), Some((k, expr, _))) = (split(a), split(m)) else {
        return false;
    };
    let Some((_, _, inner)) = split(fg) else {
        return false;
    };
    h == k
        && matches!(expr, App(..))
        && p.ctx.hypotheses().iter().any(|x| {
            let Eq(Set, l, v) = x.term() else {
                return false;
            };
            [(l, v), (v, l)].into_iter().any(|(name, value)| {
                name.as_ref() == inner
                    && matches!(value.as_ref(),App(_,f) if matches!(f.as_ref(),Lam(..)))
            })
        })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (a, mid, end) = path(p.goal.term())?;
    let (_, fg, _) = split(a)?;
    let (_, f, g) = split(fg)?;
    b.consume_work(p.ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut db = Local::projected(p.ctx, b)?;
    let mut inputs = vec![];
    for (id, fact) in db.pool.facts.iter().enumerate() {
        let Some((h, x, _)) = split(&fact.term) else {
            continue;
        };
        if x == f || x == g {
            inputs.push((id, h.clone()));
        }
    }
    db.apply_contracts(inputs, None, b, r)?;
    let compose = db.chain_step(a, b, r)?;
    let Eq(Set, _, arg) = compose.statement().term() else {
        return None;
    };
    let project = db.chain_step(arg, b, r)?;
    let Eq(Set, _, at) = project.statement().term() else {
        return None;
    };
    let (head, inner, index) = split(at)?;
    let (eval, result, position) = split(mid)?;
    if eval != head || position != index {
        return None;
    }
    let graph = db.chain_step(inner, b, r)?;
    let Eq(Set, _, actual) = graph.statement().term() else {
        return None;
    };
    let adjust = db.congruence(actual, result, r)?;
    let eq = r.prove_trans_in(p.ctx, graph, adjust).ok()?;
    let op = r.prove_refl(&p.ctx.scoped_term(head).ok()?).ok()?;
    let ix = r.prove_refl(&p.ctx.scoped_term(index).ok()?).ok()?;
    let fun = r.prove_cong_app(op, eq).ok()?;
    let reduced = r.prove_cong_app(fun, ix).ok()?;
    let node = r.prove_trans_in(p.ctx, compose, project).ok()?;
    let first = r.prove_trans_in(p.ctx, node, reduced).ok()?;
    let point = db.chain_step(mid, b, r)?;
    let Eq(Set, _, value) = point.statement().term() else {
        return None;
    };
    let op = db.chain_step(value, b, r)?;
    let Eq(Set, _, dst) = op.statement().term() else {
        return None;
    };
    if dst.as_ref() != end {
        return None;
    }
    let last = r.prove_trans_in(p.ctx, point, op).ok()?;
    r.prove_and_intro(first, last).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn chain_step(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let law = p.fact.term();
            let (n, steps, out) = conclusion(law);
            let Eq(Set, from, _) = out else {
                continue;
            };
            if n == 0 || steps > MAX_DEPTH || from.application_spine().0 != t.application_spine().0
            {
                continue;
            }
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !self.matches(from, t, &mut slots, MAX_DEPTH) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_equalities(law, &mut slots, b)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let lhs = instantiate_many(from, &args);
            if !self.compatible(t, &lhs, MAX_DEPTH) {
                continue;
            }
            b.consume_work(steps).then_some(())?;
            let mut trial = r.clone();
            let src = trial.use_premise_in(self.ctx, i).ok()?;
            let Some(mut pf) = backchain::apply_with(
                self.ctx,
                src,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.chain_input(g, b, r, 3),
            ) else {
                self.discard_cache();
                continue;
            };
            if t != &lhs {
                let eq = self.congruence(t, &lhs, &mut trial)?;
                pf = trial.prove_trans_in(self.ctx, eq, pf).ok()?;
            }
            let pf = operands::reduce_application(self.ctx, pf, &mut trial)?;
            *r = trial;
            return Some(pf);
        }
        None
    }

    fn chain_input(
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
        let App(subject, want) = g else {
            return None;
        };
        for (i, p) in r.premises().iter().enumerate() {
            let law = p.fact.term();
            let (n, steps, out) = conclusion(law);
            let App(pattern, ty) = out else {
                continue;
            };
            if steps > MAX_DEPTH || n == 0 || out.application_spine().0 != g.application_spine().0 {
                continue;
            }
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(pattern, subject, &mut slots, b)? {
                continue;
            }
            // Retain the type implied by the subject when possible. It
            // can be a named carrier represented by a function space.
            if slots.iter().any(Option::is_none)
                && !matching::match_trigger(ty, want, &mut slots, b)?
            {
                continue;
            }
            let mut options = vec![];
            if slots.iter().all(Option::is_some) {
                options.push(slots);
            } else {
                let (_, mut current) = strip_foralls(law);
                while let Imp(input, next) = current {
                    current = next;
                    let Some((head, key, _)) = split(input) else {
                        continue;
                    };
                    let Term::Bound(k) = key else {
                        continue;
                    };
                    if *k >= n {
                        continue;
                    }
                    let Some(fixed) = slots[n - 1 - k].as_ref() else {
                        continue;
                    };
                    for fact in &self.pool.facts {
                        let Some((op, x, _)) = split(&fact.term) else {
                            continue;
                        };
                        if head != op || x != fixed {
                            continue;
                        }
                        b.consume_work(1).then_some(())?;
                        let mut attempt = slots.clone();
                        if self.matches(input, &fact.term, &mut attempt, MAX_DEPTH)
                            && attempt.iter().all(Option::is_some)
                        {
                            options.push(attempt);
                        }
                    }
                }
            }
            for option in options {
                let args = option.into_iter().collect::<Option<Vec<_>>>()?;
                let actual = instantiate_many(ty, &args);
                let mut trial = r.clone();
                let run = || {
                    b.consume_work(steps).then_some(())?;
                    let link = self
                        .congruence(&actual, want, &mut trial)
                        .or_else(|| self.bridge_alias(&actual, want, &mut trial))?;
                    let op = trial
                        .prove_refl(&self.ctx.scoped_term(subject).ok()?)
                        .ok()?;
                    let eq = trial.prove_cong_app(op, link).ok()?;
                    let src = trial.use_premise_in(self.ctx, i).ok()?;
                    let pf = backchain::apply_with(
                        self.ctx,
                        src,
                        steps,
                        args.into_iter(),
                        &mut trial,
                        |g, r| self.chain_input(g, b, r, depth - 1),
                    )?;
                    trial.prove_eq_mp(eq, pf).ok()
                };
                if let Some(pf) = run() {
                    *r = trial;
                    return Some(pf);
                }
                self.discard_cache();
            }
        }
        None
    }
}
