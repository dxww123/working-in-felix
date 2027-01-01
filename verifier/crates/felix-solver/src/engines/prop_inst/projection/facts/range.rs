//! Compose image inclusions with pointwise membership. An image is opened
//! by an imported existential characterization. Its ordered pair determines
//! an application only via a supplied rule with all guards proved.
use super::*;
use CoreType::{Prop, Set};
use Term::{And, App, Eq, Exists, Forall, Imp, Intrinsic, Not};
mod cases;
pub(in super::super) mod closure;
pub(in super::super) mod cover;
pub(in super::super) mod exclude_image;
mod graph;
pub(in super::super) mod image_composition;
mod observations;
pub(in super::super) mod preimage;
pub(in super::super) mod restrict;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !matches!(p.goal.term(), And(..)) || p.premises.len() > MAX_RULES {
        return false;
    }
    let Some(parts) = backchain::conjuncts(p.goal.term()) else {
        return false;
    };
    let mut relation = false;
    let mut image = false;
    for pr in p.premises {
        let (n, steps, out) = conclusion(pr.fact.term());
        if n != steps {
            continue;
        }
        let Eq(Prop, a, b) = out else {
            continue;
        };
        if matches!(b.as_ref(), Forall(Set, ..))
            && parts
                .iter()
                .any(|g| matches!(g, App(..)) && g.application_spine().0 == a.application_spine().0)
        {
            relation = true;
        }
        if member(a).is_some()
            && (matches!(b.as_ref(), Exists(Set, ..) | Term::Or(..))
                || matches!(b.as_ref(),And(_,neg) if matches!(neg.as_ref(),Not(..))))
        {
            image = true;
        }
    }
    relation && image
}

fn member<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(f, x) = t else {
        return None;
    };
    let App(h, y) = f.as_ref() else {
        return None;
    };
    matches!(h.as_ref(), Intrinsic(CoreIntrinsicTag::Member)).then_some((y, x))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    prove(p.ctx, p.goal.term(), budget, rec, MAX_DEPTH)
}

fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let And(a, b) = goal {
        let left = prove(ctx, a, budget, rec, depth - 1)?;
        let hypothesis = left.statement().clone();
        let child = ctx.extend_hypothesis(hypothesis.clone());
        let right = prove(&child, b, budget, rec, depth - 1)?;
        let use_it = rec.prove_imp_intro(hypothesis, right).ok()?;
        let applied = rec.prove_imp_elim(use_it, left.clone()).ok()?;
        return rec.prove_and_intro(left, applied).ok();
    }
    if let Forall(Set, body) = goal {
        let Imp(guard, out) = body.as_ref() else {
            return None;
        };
        let scope = ctx.extend_binder(Set);
        let hyp = scope.scoped_term(guard).ok()?;
        let child = scope.extend_hypothesis(hyp.clone());
        let mut local = Local::new(&child, budget)?;
        let pf = local
            .known(out, rec)
            .or_else(|| local.through_inclusion(out, budget, rec))
            .or_else(|| local.image_bound(guard, out, budget, rec))
            .or_else(|| local.outside(guard, out, budget, rec))
            .or_else(|| local.through_cases(&scope, guard, out, budget, rec))?;
        let intro = rec.prove_imp_intro(hyp, pf).ok()?;
        return rec.prove_forall_intro_in(ctx, Set, intro).ok();
    }
    let mut local = Local::projected(ctx, budget)?;
    if let Some(pf) = local.known(goal, rec) {
        return Some(pf);
    }
    if let Some(pf) = local.apply(goal, budget, rec, false) {
        return Some(pf);
    }
    if let Some(pf) = local.member_projection(goal, budget, rec) {
        return Some(pf);
    }
    let law =
        local.characterization_where(goal, budget, rec, |out| matches!(out, Forall(Set, ..)))?;
    let Eq(Prop, left, right) = law.statement().term() else {
        return None;
    };
    if left.as_ref() != goal {
        return None;
    }
    let pf = prove(ctx, right, budget, rec, depth - 1)?;
    let back = rec.prove_symm_in(ctx, law).ok()?;
    rec.prove_eq_mp(back, pf).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Use a proved relation with a membership-to-membership definition.
    /// Only the target element is tried as the quantified argument.
    pub(in super::super) fn through_inclusion(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (x, _) = member(goal)?;
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, t) = conclusion(p.fact.term());
            if n != steps || n > MAX_DEPTH {
                continue;
            }
            let Eq(Prop, left, right) = t else {
                continue;
            };
            let Forall(Set, arrow) = right.as_ref() else {
                continue;
            };
            let Imp(_, out) = arrow.as_ref() else {
                continue;
            };
            let mut slots = vec![None; n + 1];
            if !match_pattern(out, goal, n + 1, 0, &mut slots) {
                continue;
            }
            let head = left.application_spine().0;
            for id in 0..self.pool.facts.len() {
                let fact = &self.pool.facts[id].term;
                if !matches!(fact, App(..)) || fact.application_spine().0 != head {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots[..n].to_vec();
                if !match_pattern(left, fact, n, 0, &mut next) {
                    continue;
                }
                let Some(args) = next.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(self.ctx, i).ok()?;
                let eq = backchain::apply_with(
                    self.ctx,
                    rule,
                    n,
                    args.into_iter(),
                    &mut trial,
                    |_, _| None,
                )?;
                let known = self.pool.materialize(id, self.ctx, &mut trial).ok()?;
                let all = trial.prove_eq_mp(eq, known).ok()?;
                let at = trial
                    .prove_forall_elim(all, self.ctx.scoped_term(x).ok()?)
                    .ok()?;
                let Imp(g, result) = at.statement().term() else {
                    return None;
                };
                if result.as_ref() != goal {
                    self.discard_cache();
                    continue;
                }
                let Some(have) = self
                    .known(g, &mut trial)
                    .or_else(|| self.named_set(g, budget, &mut trial))
                else {
                    self.discard_cache();
                    continue;
                };
                let pf = trial.prove_imp_elim(at, have).ok()?;
                *rec = trial;
                return Some(pf);
            }
        }
        None
    }

    fn named_set(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let App(f, to) = goal else {
            return None;
        };
        for i in 0..self.pool.facts.len() {
            let App(g, from) = &self.pool.facts[i].term else {
                continue;
            };
            if f != g {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let Some(eq) = self.bridge_alias(&from.clone(), to, rec) else {
                continue;
            };
            let head = rec.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
            let change = rec.prove_cong_app(head, eq).ok()?;
            let pf = self.pool.materialize(i, self.ctx, rec).ok()?;
            return rec.prove_eq_mp(change, pf).ok();
        }
        None
    }

    /// If y belongs to X and p does not, an equivalence y ∈ S ↔ y = p
    /// rules out y ∈ S. Use the supplied set characterization in reverse.
    fn outside(
        &mut self,
        guard: &Term<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (x, source) = member(guard)?;
        let def = self.characterization_where(goal, budget, rec, |t| matches!(t, And(..)))?;
        let Eq(Prop, actual, body) = def.statement().term() else {
            return None;
        };
        let And(inside, negative) = body.as_ref() else {
            return None;
        };
        let Not(forbidden) = negative.as_ref() else {
            return None;
        };
        let good = self
            .known(inside, rec)
            .or_else(|| self.through_inclusion(inside, budget, rec))?;
        let unique =
            self.characterization_where(forbidden, budget, rec, |t| matches!(t, Eq(Set, ..)))?;
        let Eq(Prop, l, r) = unique.statement().term() else {
            return None;
        };
        let Eq(Set, a, b) = r.as_ref() else {
            return None;
        };
        if l != forbidden || a.as_ref() != x {
            return None;
        }
        let op = Term::app(Intrinsic(CoreIntrinsicTag::Member), b.as_ref().clone());
        let impossible = Term::app(op, source.clone());
        let not = self.known(&Not(impossible.into()), rec);
        let hyp = self.ctx.scoped_term(forbidden).ok()?;
        let child = self.ctx.extend_hypothesis(hyp.clone());
        let h = rec.use_hypothesis_in(&child, 0).ok()?;
        let eq = rec.prove_eq_mp(unique.weaken_hypotheses(1), h).ok()?;
        let contradiction = if let Some(not) = not {
            let have = self.known(guard, rec)?;
            let bad = graph::transport(&child, have.weaken_hypotheses(1), eq, source, rec)?;
            rec.prove_not_elim_in(&child, bad, not.weaken_hypotheses(1))
                .ok()?
        } else {
            Self::incompatible_observations(&child, eq, budget, rec)?
        };
        let exclude = rec.prove_not_intro_in(self.ctx, hyp, contradiction).ok()?;
        let both = rec.prove_and_intro(good, exclude).ok()?;
        let change = self.congruence(actual, goal, rec)?;
        let back = rec.prove_symm_in(self.ctx, def).ok()?;
        let fact = rec.prove_eq_mp(back, both).ok()?;
        rec.prove_eq_mp(change, fact).ok()
    }
}
