//! Match conjunctive or classified outputs through local names. Both paths
//! use the same proof of equality when replacing a composite by its name.
use super::*;
use Term::{And, App, Bound, Eq};

impl<G: Clone + Ord> Local<'_, G> {
    /// An output can name a composite expression whose arguments in turn
    /// have local names. Match the expression, but retain the original
    /// target: every alias must be justified after applying the rule.
    pub(in super::super) fn match_output(
        &self,
        pattern: &Term<G>,
        target: &Term<G>,
        slots: &mut [Option<Term<G>>],
        budget: &mut BudgetTracker,
        depth: usize,
    ) -> bool {
        if depth == 0 || !budget.consume_work(1) {
            return false;
        }
        match (pattern, target) {
            (Bound(i), _) if *i >= slots.len() => {
                self.compatible(&Bound(i - slots.len()), target, depth)
            }
            (And(a, b), And(x, y)) | (App(a, b), App(x, y)) => {
                self.match_output(a, x, slots, budget, depth - 1)
                    && self.match_output(b, y, slots, budget, depth - 1)
            }
            (App(..), Bound(_) | Term::Global(_)) => {
                let Some(aliases) = self.equations.get(target) else {
                    return false;
                };
                for (value, _, _) in aliases {
                    if !matches!(value, App(..)) || !budget.consume_work(1) {
                        continue;
                    }
                    let mut next = slots.to_vec();
                    if self.matches(pattern, value, &mut next, MAX_DEPTH) || {
                        next.clone_from_slice(slots);
                        self.match_output(pattern, value, &mut next, budget, depth - 1)
                    } {
                        slots.clone_from_slice(&next);
                        return true;
                    }
                }
                false
            }
            _ => self.matches(pattern, target, slots, depth),
        }
    }

    pub(in super::super) fn by_components(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if self.compatible(a, b, MAX_DEPTH) {
            return self.congruence(a, b, rec);
        }
        if let Some(eq) = self.bridge_alias(a, b, rec) {
            return Some(eq);
        }
        if let Some(eq) = self.direct(a, rec) {
            let Eq(_, _, mid) = eq.statement().term() else {
                return None;
            };
            let tail = self.by_components(mid, b, budget, rec, depth - 1)?;
            return rec.prove_trans_in(self.ctx, eq, tail).ok();
        }
        let (App(f, x), App(g, y)) = (a, b) else {
            return None;
        };
        let fp = self.by_components(f, g, budget, rec, depth - 1)?;
        let xp = self.by_components(x, y, budget, rec, depth - 1)?;
        rec.prove_cong_app(fp, xp).ok()
    }
}
