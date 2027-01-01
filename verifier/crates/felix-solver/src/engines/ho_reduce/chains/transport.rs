//! Lift an equation about higher-order constructors through a common
//! application context. Constructors like domain-restricted maps need
//! their own law. No function extensionality is assumed.
use super::*;
use CoreType::Set;
use T::{App, Eq};

#[cfg(test)]
mod tests;

impl<G: Clone + Ord> Chain<'_, G> {
    pub(super) fn transport(
        &mut self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, l, r) = goal else {
            return None;
        };
        if !term_has_ho_syntactic(l) && !term_has_ho_syntactic(r) {
            return None;
        }
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let Eq(Set, a, b) = h.term() else {
                continue;
            };
            let (old, new) = if a == l {
                (b, r)
            } else if b == r {
                (a, l)
            } else {
                continue;
            };
            if old == new || !term_has_ho_syntactic(old) || !term_has_ho_syntactic(new) {
                continue;
            }
            let mut trial = rec.clone();
            let Some((eq, needle)) = self.congruence(ctx, old, new, &mut trial) else {
                continue;
            };
            let pred = build_leibniz_pred(goal, needle)?;
            let known = trial.use_hypothesis_in(ctx, i).ok()?;
            if let Ok(pf) = trial.prove_subst_eq_in(ctx, known, eq, &pred, goal) {
                *rec = trial;
                return Some(pf);
            }
        }
        None
    }

    fn congruence<'t>(
        &mut self,
        ctx: &ProofContext<G>,
        mut old: &'t T<G>,
        mut new: &'t T<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<(BuiltProof<G>, &'t T<G>)> {
        while let (App(f, x), App(g, y)) = (old, new) {
            if !self.budget.consume_work(1) {
                return None;
            }
            if f == g && matches!(x.as_ref(), T::Lam(..)) && matches!(y.as_ref(), T::Lam(..)) {
                for law in &self.laws {
                    let Eq(Set, left, _) = law.output else {
                        continue;
                    };
                    if left.application_spine().0 != old.application_spine().0 {
                        continue;
                    }
                    for reverse in [false, true] {
                        if !self.budget.consume_work(1) {
                            return None;
                        }
                        let (from, to) = if reverse { (new, old) } else { (old, new) };
                        let equation = T::eq_term(Set, from.clone(), to.clone());
                        let Some(mut eq) =
                            law.instantiate(ctx, law.output, &equation, self.budget, rec)
                        else {
                            continue;
                        };
                        if reverse {
                            eq = rec.prove_symm_in(ctx, eq).ok()?;
                        }
                        return Some((eq, new));
                    }
                }
            }
            (old, new) = if f == g {
                (x, y)
            } else if x == y {
                (f, g)
            } else {
                return None;
            };
        }
        None
    }
}
