//! Prove a property of a choice between alternatives with complementary
//! guards. The choice law must be a supplied premise, and both alternatives
//! must independently satisfy the property in the original context.
use super::super::{build_leibniz_pred, replace_subterm, term_size_bounded};
use super::{
    beta_norm_checked, hyp_ref, materialize_fact, selector, BudgetTracker, BuiltProof as Proof,
    CanonicalTerm as Term, FactRef, ProofContext as Context, ProofReconstructor as Rec,
    ScopedCheckedCore as Checked,
};

#[cfg(test)]
mod tests;

struct Arm<'s, G> {
    clause: &'s Term<G>,
    condition: &'s Term<G>,
    value: &'s Term<G>,
    equality_first: bool,
    choice_on_left: bool,
    first: bool,
}

impl<'s, G: Clone + Ord> Arm<'s, G> {
    fn parse(clause: &'s Term<G>, choice: &Term<G>, first: bool) -> Option<Self> {
        let Term::And(a, b) = clause else {
            return None;
        };
        for (eq, condition, equality_first) in [(a, b, true), (b, a, false)] {
            let Term::Eq(_, l, r) = eq.as_ref() else {
                continue;
            };
            let (value, choice_on_left) = if l.as_ref() == choice {
                (r, true)
            } else if r.as_ref() == choice {
                (l, false)
            } else {
                continue;
            };
            return Some(Self {
                clause,
                condition,
                value,
                equality_first,
                choice_on_left,
                first,
            });
        }
        None
    }

    /// Under this guard, reflexivity provides a witness for the predicate.
    /// Specializing the selection law then proves P(s P).
    #[allow(clippy::too_many_arguments)]
    fn selected(
        &self,
        ctx: &Context<G>,
        rec: &mut Rec<'_, G>,
        choice: &Term<G>,
        law: usize,
        law_pred_ty: &felix_core::CoreType,
        law_elem_ty: &felix_core::CoreType,
        guard: Proof<G>,
        spec: &Checked<G>,
        budget: &mut BudgetTracker,
    ) -> Option<Proof<G>> {
        let Term::App(_, pred) = choice else {
            return None;
        };
        let pred_sc = ctx.scoped_term(pred).ok()?;
        let witness = ctx.scoped_term(self.value).ok()?;
        if pred_sc.core_type() != law_pred_ty || witness.core_type() != law_elem_ty {
            return None;
        }
        let refl = rec.prove_refl(&witness).ok()?;
        let branch = if self.equality_first {
            rec.prove_and_intro(refl, guard)
        } else {
            rec.prove_and_intro(guard, refl)
        }
        .ok()?;
        let schema = rec.use_premise_in(ctx, law).ok()?;
        let schema = rec.prove_forall_elim(schema, pred_sc).ok()?;
        let instance = rec.prove_forall_elim(schema, witness).ok()?;
        let Term::Imp(target, _) = instance.statement().term() else {
            return None;
        };
        let normal = beta_norm_checked(target, budget)?;
        let Term::Or(a, b) = &normal else {
            return None;
        };
        // Pre-check that `branch` matches the exact target arm BEFORE charging `or_left`/`or_right`
        // or calling `prove_convert_in` (guards dependent on `Bound(0)` cleanly bail here).
        if self.first {
            if branch.statement().term() != a.as_ref() {
                return None;
            }
        } else if branch.statement().term() != b.as_ref() {
            return None;
        }
        let sum = if self.first {
            rec.prove_or_left_in(ctx, branch, ctx.scoped_term(b).ok()?)
        } else {
            rec.prove_or_right_in(ctx, ctx.scoped_term(a).ok()?, branch)
        }
        .ok()?;
        let target_sc = ctx.scoped_term(target).ok()?;
        let witness_proof = if sum.statement().term() == target_sc.term() {
            sum
        } else {
            rec.prove_convert_in(ctx, sum, &target_sc).ok()?
        };
        let proved = rec.prove_imp_elim(instance, witness_proof).ok()?;
        if proved.statement().term() == spec.term() {
            Some(proved)
        } else if proved.statement().term() == &Term::app(pred.as_ref().clone(), choice.clone()) {
            // `spec` is `beta_norm_checked(App(pred, choice))`, verified by caller `prove`.
            rec.prove_convert_in(ctx, proved, spec).ok()
        } else {
            None
        }
    }

    /// Project the equation about the selected value and transport the
    /// property through it. The predicate may contain several occurrences.
    fn transport(
        &self,
        ctx: &Context<G>,
        rec: &mut Rec<'_, G>,
        evidence: FactRef,
        pred: &Term<G>,
        goal: &Term<G>,
    ) -> Option<Proof<G>> {
        let clause = ctx.scoped_term(self.clause).ok()?;
        let local = ctx.extend_hypothesis(clause.clone());
        let both = rec.use_hypothesis_in(&local, 0).ok()?;
        let eq = if self.equality_first {
            rec.prove_and_left(both)
        } else {
            rec.prove_and_right(both)
        }
        .ok()?;
        let eq = if self.choice_on_left {
            rec.prove_symm_in(&local, eq).ok()?
        } else {
            eq
        };
        let property = materialize_fact(evidence, &local, rec).ok()?;
        let result = rec
            .prove_subst_eq_in(&local, property, eq, pred, goal)
            .ok()?;
        rec.prove_imp_intro(clause, result).ok()
    }
}

fn complementary<G: Eq>(positive: &Arm<'_, G>, negative: &Arm<'_, G>) -> bool {
    matches!(negative.condition, Term::Not(inner) if inner.as_ref()==positive.condition)
}

#[allow(clippy::too_many_arguments)]
fn prove<G: Clone + Ord>(
    ctx: &Context<G>,
    goal: &Term<G>,
    choice: &Term<G>,
    law: usize,
    law_pred_ty: &felix_core::CoreType,
    law_elem_ty: &felix_core::CoreType,
    rec: &mut Rec<'_, G>,
    mut evidence: impl FnMut(&Term<G>, &mut BudgetTracker) -> Option<FactRef>,
    budget: &mut BudgetTracker,
) -> Option<Proof<G>> {
    let Term::App(_, pred) = choice else {
        return None;
    };
    let formula = beta_norm_checked(&Term::app(pred.as_ref().clone(), choice.clone()), budget)?;
    let Term::Or(a, b) = &formula else {
        return None;
    };
    let left = Arm::parse(a, choice, true)?;
    let right = Arm::parse(b, choice, false)?;
    let (pos, neg) = if complementary(&left, &right) {
        (&left, &right)
    } else if complementary(&right, &left) {
        (&right, &left)
    } else {
        return None;
    };
    let left_ev = evidence(left.value, budget)?;
    let right_ev = evidence(right.value, budget)?;

    // Under ¬P(s P), the positive arm rules out its guard. This supplies
    // the negative arm, contradicting the same assumption in turn.
    let spec = ctx.scoped_term(&formula).ok()?;
    let deny = ctx.extend_hypothesis(ctx.scoped_term(&Term::not(formula.clone())).ok()?);
    let condition = deny.scoped_term(pos.condition).ok()?;
    let positive = deny.extend_hypothesis(condition.clone());
    let yes = rec.use_hypothesis_in(&positive, 0).ok()?;
    let first = pos.selected(
        &positive,
        rec,
        choice,
        law,
        law_pred_ty,
        law_elem_ty,
        yes,
        &spec,
        budget,
    )?;
    let denied = rec.use_hypothesis_in(&positive, 1).ok()?;
    let impossible = rec.prove_not_elim_in(&positive, first, denied).ok()?;
    let no = rec.prove_not_intro_in(&deny, condition, impossible).ok()?;
    let second = neg.selected(
        &deny,
        rec,
        choice,
        law,
        law_pred_ty,
        law_elem_ty,
        no,
        &spec,
        budget,
    )?;
    let denied = rec.use_hypothesis_in(&deny, 0).ok()?;
    let impossible = rec.prove_not_elim_in(&deny, second, denied).ok()?;
    let disj = rec.prove_by_contradiction_in(ctx, &spec, impossible).ok()?;

    let property = build_leibniz_pred(goal, choice)?;
    let l = left.transport(ctx, rec, left_ev, &property, goal)?;
    let r = right.transport(ctx, rec, right_ev, &property, goal)?;
    rec.prove_or_elim_in(ctx, disj, l, r).ok()
}

#[cfg(test)]
pub(super) fn try_prove<'p, G: Clone + Ord>(
    ctx: &Context<G>,
    goal: &Checked<G>,
    premises: &[Term<G>],
    rec: &Rec<'p, G>,
    budget: &mut BudgetTracker,
) -> Option<(Proof<G>, Rec<'p, G>)> {
    try_prove_filtered(ctx, goal, premises, &std::collections::BTreeSet::new(), rec, budget)
}

pub(super) fn try_prove_filtered<'p, G: Clone + Ord>(
    ctx: &Context<G>,
    goal: &Checked<G>,
    premises: &[Term<G>],
    shadowed: &std::collections::BTreeSet<usize>,
    rec: &Rec<'p, G>,
    budget: &mut BudgetTracker,
) -> Option<(Proof<G>, Rec<'p, G>)> {
    if term_size_bounded(goal.term(), 512) > 512 {
        return None;
    }
    let mut credit = 0usize;
    let mut laws = Vec::new();
    for (ix, p) in premises.iter().enumerate() {
        if !budget.prepay(1, &mut credit) {
            return None;
        }
        if shadowed.contains(&ix) {
            continue;
        }
        if let Some(sl) = selector(p) {
            laws.push((ix, sl));
        }
    }
    if laws.is_empty() {
        return None;
    }
    let mut stack = vec![goal.term()];
    let mut seen = std::collections::HashSet::new();
    while let Some(choice) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(choice)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        match choice {
            Term::App(f, arg) => {
                stack.extend([f.as_ref(), arg.as_ref()]);
                if !matches!(arg.as_ref(), Term::Lam(..)) {
                    continue;
                }
                if !laws.iter().any(|(_, sl)| sl.op == *f.as_ref()) {
                    continue;
                }
                let Ok(arg_sc) = ctx.scoped_term(arg) else {
                    continue;
                };
                let Some((law, law_pred_ty, law_elem_ty)) = laws.iter().find_map(|&(ix, ref sl)| {
                    (sl.op == *f.as_ref() && sl.pred_ty == arg_sc.core_type())
                        .then_some((ix, sl.pred_ty, sl.elem_ty))
                }) else {
                    continue;
                };
                let mut trial = rec.clone();
                let evidence = |value: &Term<G>, budget: &mut BudgetTracker| {
                    let (target, changed) = replace_subterm(goal.term(), choice, value, 0);
                    if !changed {
                        return None;
                    }
                    let mut ev_credit = 0usize;
                    for (ix, h) in ctx.hypotheses().iter().enumerate() {
                        if !budget.prepay(1, &mut ev_credit) {
                            return None;
                        }
                        if h.term() == &target {
                            return Some(hyp_ref(ctx, ix));
                        }
                    }
                    for (ix, p) in premises.iter().enumerate() {
                        if !budget.prepay(1, &mut ev_credit) {
                            return None;
                        }
                        if shadowed.contains(&ix) {
                            continue;
                        }
                        if p == &target {
                            return Some(FactRef::Premise(ix));
                        }
                    }
                    None
                };
                if let Some(pf) = prove(
                    ctx,
                    goal.term(),
                    choice,
                    law,
                    law_pred_ty,
                    law_elem_ty,
                    &mut trial,
                    evidence,
                    budget,
                ) {
                    return Some((pf, trial));
                }
                if trial.rejection().is_some() {
                    return None;
                }
            }
            Term::Eq(_, x, y) | Term::And(x, y) | Term::Or(x, y) | Term::Imp(x, y) => {
                stack.extend([x.as_ref(), y.as_ref()])
            }
            Term::Not(x) => stack.push(x),
            // Opening binders is handled by the surrounding HO reduction.
            _ => (),
        }
    }
    None
}
