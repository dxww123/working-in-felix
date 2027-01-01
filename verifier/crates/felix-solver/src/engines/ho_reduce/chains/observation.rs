//! A local name can have both a constructor definition and a pointwise law.
//! Match a supplied extensionality rule to the two constructors, then use
//! a supplied evaluation rule to connect its premise to the pointwise law.
//! The domain condition is an ordinary hypothesis and must match throughout.
use super::*;
use CoreType::Set;
use T::{App, Bound, Eq, Forall, Imp, Lam};

impl<G: Clone + Ord> Chain<'_, G> {
    pub(super) fn observation(
        &mut self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, name, target) = goal else {
            return None;
        };
        if !matches!(name.as_ref(), Bound(_))
            || !matches!(target.as_ref(),App(_,f) if matches!(f.as_ref(),Lam(..)))
        {
            return None;
        }
        for (index, h) in ctx.hypotheses().iter().enumerate() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let Eq(Set, a, value) = h.term() else {
                continue;
            };
            if a != name || value.application_spine().0 != target.application_spine().0 {
                continue;
            }
            let conclusion = Eq(Set, value.clone(), target.clone());
            for rule in &self.laws {
                if !self.budget.consume_work(1) {
                    return None;
                }
                if rule.steps != rule.arity + 1 {
                    continue;
                }
                let mut slots = vec![None; rule.arity];
                if !match_pattern(rule.output, &conclusion, rule.arity, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let ext = trial.use_premise_in(ctx, rule.index).ok()?;
                let Some(proof) = backchain::apply_with(
                    ctx,
                    ext,
                    rule.steps,
                    args.into_iter(),
                    &mut trial,
                    |t, r| pointwise(ctx, t, index, &self.laws, self.budget, r),
                ) else {
                    continue;
                };
                let def = trial.use_hypothesis_in(ctx, index).ok()?;
                let result = trial.prove_trans_in(ctx, def, proof).ok()?;
                *rec = trial;
                return Some(result);
            }
        }
        None
    }
}

fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    index: usize,
    laws: &[Law<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(ty, body) = goal else {
        return None;
    };
    let Imp(guard, eq) = body.as_ref() else {
        return None;
    };
    let Eq(result_ty, from, to) = eq.as_ref() else {
        return None;
    };
    let scope = ctx.extend_binder(ty.clone());
    let condition = scope.scoped_term(guard).ok()?;
    let child = scope.extend_hypothesis(condition.clone());
    let def = rec.use_hypothesis_in(&child, index + 1).ok()?;
    let Eq(_, name, object) = def.statement().term() else {
        return None;
    };
    let target = beta_norm_checked(to, budget)?;
    for (i, h) in child.hypotheses().iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        let Forall(t, b) = h.term() else {
            continue;
        };
        let Imp(input, out) = b.as_ref() else {
            continue;
        };
        let Eq(_, observed, result) = out.as_ref() else {
            continue;
        };
        if t != ty
            || felix_core::instantiate_canonical(&Bound(0), input) != **guard
            || felix_core::instantiate_canonical(&Bound(0), result) != target
        {
            continue;
        }
        let observed = felix_core::instantiate_canonical(&Bound(0), observed);
        let (expanded, changed) = replace_subterm(&observed, name, object, 0);
        if !changed || term_size_bounded(&expanded, 1024) > 1024 {
            continue;
        }
        let evaluation = Eq(result_ty.clone(), expanded.clone().into(), from.clone());
        for law in laws {
            if !budget.consume_work(1) {
                return None;
            }
            let mut trial = rec.clone();
            let Some(evaluated) =
                law.instantiate(&child, law.output, &evaluation, budget, &mut trial)
            else {
                continue;
            };
            let source = trial.use_hypothesis_in(&child, i).ok()?;
            let at = trial
                .prove_forall_elim(source, child.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let permission = trial.use_hypothesis_in(&child, 0).ok()?;
            let fact = trial.prove_imp_elim(at, permission).ok()?;
            let via = child
                .scoped_term(&Eq(result_ty.clone(), expanded.into(), to.clone()))
                .ok()?;
            let predicate = build_leibniz_pred(fact.statement().term(), name)?;
            let replaced = trial
                .prove_subst_eq_in(&child, fact, def.clone(), &predicate, via.term())
                .ok()?;
            let eval = trial
                .prove_convert_in(&child, evaluated, &child.scoped_term(&evaluation).ok()?)
                .ok()?;
            let inverse = trial.prove_symm_in(&child, eval).ok()?;
            let equality = trial.prove_trans_in(&child, inverse, replaced).ok()?;
            let discharged = trial.prove_imp_intro(condition, equality).ok()?;
            let proof = trial
                .prove_forall_intro_in(ctx, ty.clone(), discharged)
                .ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    None
}
