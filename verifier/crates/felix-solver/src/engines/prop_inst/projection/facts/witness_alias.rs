//! Use a named graph to infer an existential theorem's parameters.
//! The expansion is only a trigger. Rebuild the target under the actual
//! witness, proving every use of a local name by congruence.
use super::*;
use felix_core::shift_canonical;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Exists, Forall, Imp, Lam};
#[cfg(test)]
mod tests;

fn candidate<G: Clone + Ord>(t: &Term<G>) -> Option<(usize, usize, &Term<G>)> {
    let (n, steps, out) = conclusion(t);
    let Exists(Set, body) = out else { return None };
    if n == 0
        || n > MAX_DEPTH
        || steps <= n
        || steps > 2 * MAX_DEPTH
        || !matches!(body.as_ref(), And(..))
    {
        return None;
    }
    let mut cur = t;
    for _ in 0..n {
        let Forall(Set, b) = cur else { return None };
        cur = b;
    }
    while let Imp(g, next) = cur {
        if matches!(g.as_ref(), Forall(Set, _)) {
            return Some((n, steps, out));
        }
        cur = next;
    }
    None
}

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 128
        || !p
            .premises
            .iter()
            .any(|q| candidate(q.fact.term()).is_some())
    {
        return false;
    }
    let Exists(Set, body) = p.goal.term() else {
        return false;
    };
    let Some(parts) = backchain::conjuncts(body) else {
        return false;
    };
    parts.iter().any(|part| {
        let (_, args) = part.application_spine();
        args.iter().any(|x| {
            let Bound(i) = x else {
                return false;
            };
            let Some(j) = i.checked_sub(1) else {
                return false;
            };
            p.ctx.hypotheses().iter().any(|h| {
                let Eq(Set, a, c) = h.term() else {
                    return false;
                };
                [(a, c), (c, a)].into_iter().any(|(name, value)| {
                    name.as_ref() == &Bound(j)
                        && matches!(value.as_ref(), App(_,f) if matches!(f.as_ref(),Lam(..)))
                })
            })
        })
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut local = Local::projected(ctx, b)?;
    for (i, pr) in p.premises.iter().enumerate() {
        let term = pr.fact.term();
        let Some((n, steps, out)) = candidate(term) else {
            continue;
        };
        let Exists(Set, pattern) = out else {
            continue;
        };
        let target = Exists(Set, local.expand_graph(pattern, goal, b, MAX_DEPTH)?.into());
        let mut slots = vec![None; n];
        if !matching::match_trigger(out, &target, &mut slots, b)? {
            continue;
        }
        let Some(args) = local.infer_from_guards(term, slots, b) else {
            continue;
        };
        let mut trial = r.clone();
        let run = || {
            b.consume_work(steps).then_some(())?;
            let src = trial.use_premise_in(ctx, i).ok()?;
            let ex =
                backchain::apply_with(ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                    if let Eq(Set, l, t) = g {
                        if l == t {
                            return r.prove_refl(&ctx.scoped_term(l).ok()?).ok();
                        }
                    }
                    local
                        .known(g, r)
                        .or_else(|| local.project_under_guard(g, b, r))
                })?;
            let Exists(Set, body) = ex.statement().term() else {
                return None;
            };
            let scope = ctx.extend_binder(Set);
            let hyp = scope.scoped_term(body).ok()?;
            let child = scope.extend_hypothesis(hyp.clone());
            let mut db = Local::projected(&child, b)?;
            let pf = fields(&mut db, goal, b, &mut trial)?;
            let x = child.scoped_term(&Bound(0)).ok()?;
            let wanted = child
                .extend_binder(Set)
                .scoped_term(&shift_canonical(1, 1, goal))
                .ok()?;
            let rebuilt = trial.prove_exists_intro_in(&child, x, wanted, pf).ok()?;
            let arrow = trial.prove_imp_intro(hyp, rebuilt).ok()?;
            trial
                .prove_exists_elim_in(ctx, ex, p.goal.clone(), arrow)
                .ok()
        };
        if let Some(proof) = run() {
            *r = trial;
            return Some(proof);
        }
        local.discard_cache();
    }
    None
}

fn fields<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    b.consume_work(1).then_some(())?;
    if let And(l, c) = goal {
        let left = fields(db, l, b, r)?;
        let right = fields(db, c, b, r)?;
        return r.prove_and_intro(left, right).ok();
    }
    db.known(goal, r)
}

impl<G: Clone + Ord> Local<'_, G> {
    fn expand_graph(
        &self,
        p: &Term<G>,
        t: &Term<G>,
        b: &mut BudgetTracker,
        depth: usize,
    ) -> Option<Term<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        match (p, t) {
            (App(..), Bound(i)) if *i > 0 => {
                if let Some(xs) = self.equations.get(&Bound(*i - 1)) {
                    for (value, _, _) in xs {
                        if matches!(value,App(_,f) if matches!(f.as_ref(),Lam(..)))
                            && value.application_spine().0 == p.application_spine().0
                        {
                            if prop_term_size_bounded(value, 512) >= 512 {
                                return None;
                            }
                            return Some(shift_canonical(1, 0, value));
                        }
                    }
                }
                Some(t.clone())
            }
            (App(a, c), App(x, y)) | (And(a, c), And(x, y)) => {
                let l = self.expand_graph(a, x, b, depth - 1)?.into();
                let r = self.expand_graph(c, y, b, depth - 1)?.into();
                Some(if matches!(t, App(..)) {
                    App(l, r)
                } else {
                    And(l, r)
                })
            }
            _ => Some(t.clone()),
        }
    }
    // Only a unique extension may fix a hidden parameter. Revisit
    // ambiguous guards after the other ones narrow their candidates.
    fn infer_from_guards(
        &self,
        term: &Term<G>,
        mut slots: Vec<Option<Term<G>>>,
        b: &mut BudgetTracker,
    ) -> Option<Vec<Term<G>>> {
        let (_, body) = strip_foralls(term);
        for _ in 0..MAX_DEPTH {
            let old = slots.iter().filter(|s| s.is_some()).count();
            let mut ordered = Vec::new();
            let mut next = body;
            while let Imp(input, t) = next {
                next = t;
                if matches!(input.as_ref(), Forall(..) | App(..)) {
                    ordered.push(input);
                }
            }
            ordered.sort_by_key(|g| match g.as_ref() {
                Forall(..) => 0,
                App(..) if matches!(g.application_spine().0, Term::Intrinsic(_)) => 2,
                _ => 1,
            });
            for guard in ordered {
                let is_all = matches!(guard.as_ref(), Forall(..));
                let mut only = None;
                let head = guard.application_spine().0;
                for fact in &self.pool.facts {
                    if is_all {
                        if !matches!(fact.term, Forall(..)) {
                            continue;
                        }
                    } else if !matches!(fact.term, App(..))
                        || fact.term.application_spine().0 != head
                    {
                        continue;
                    }
                    b.consume_work(1).then_some(())?;
                    let mut trial = slots.clone();
                    if !matching::match_trigger(guard, &fact.term, &mut trial, b)? {
                        continue;
                    }
                    if only.is_some() {
                        only = None;
                        break;
                    }
                    only = Some(trial)
                }
                if let Some(accepted) = only {
                    slots = accepted;
                }
                if slots.iter().all(Option::is_some) {
                    return slots.into_iter().collect();
                }
            }
            if slots.iter().filter(|s| s.is_some()).count() == old {
                break;
            }
        }
        slots.into_iter().collect()
    }
    fn project_under_guard(
        &mut self,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Forall(Set, body) = g else { return None };
        let Imp(input, out) = body.as_ref() else {
            return None;
        };
        let scope = self.ctx.extend_binder(Set);
        let hyp = scope.scoped_term(input).ok()?;
        let child = scope.extend_hypothesis(hyp.clone());
        let mut local = Local::projected(&child, b)?;
        for id in 0..local.pool.facts.len() {
            let rule = local.pool.facts[id].term.clone();
            let Forall(Set, body) = &rule else {
                continue;
            };
            b.consume_work(1).then_some(())?;
            let Imp(guard, result) = &felix_core::instantiate_canonical(&Bound(0), body) else {
                continue;
            };
            if guard != input || !matches!(result.as_ref(), And(..)) {
                continue;
            }
            for part in backchain::conjuncts(result)? {
                if !local.compatible(part, out, MAX_DEPTH) {
                    continue;
                }
                b.consume_work(9).then_some(())?;
                let src = local.pool.materialize(id, &child, r).ok()?;
                let inst = r
                    .prove_forall_elim(src, child.scoped_term(&Bound(0)).ok()?)
                    .ok()?;
                let h = r.use_hypothesis_in(&child, 0).ok()?;
                let fields = r.prove_imp_elim(inst, h).ok()?;
                let selected = backchain::project(&child, fields, part, r)?;
                let link = local.congruence(part, out, r)?;
                let tail = r.prove_eq_mp(link, selected).ok()?;
                let pf = r.prove_imp_intro(hyp, tail).ok()?;
                return r.prove_forall_intro_in(self.ctx, Set, pf).ok();
            }
        }
        None
    }
}
