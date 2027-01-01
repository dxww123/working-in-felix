//! Use one quantified equality at a time as a change of representation.
//! The same law must be valid at every occurrence that changes sides.
use super::*;
use CoreType::{Prop, Set};
use Term::{App, Eq, Forall, Imp, Or};

pub(super) fn relevant<G: Clone + Ord>(ctx: &ProofContext<G>, goal: &Term<G>) -> bool {
    let Eq(Set, a, _) = conclusion(goal).2 else {
        return false;
    };
    let head = a.application_spine().0;
    ctx.hypotheses().iter().take(MAX_POOL_FACTS).any(|h| {
        let (n, steps, t) = conclusion(h.term());
        let Eq(Set, l, r) = t else {
            return false;
        };
        n > 0
            && n <= MAX_DEPTH
            && steps > n
            && steps <= 2 * MAX_DEPTH
            && matches!((l.as_ref(), r.as_ref()), (App(..), App(..)))
            && (head == l.application_spine().0 || head == r.application_spine().0)
            && prop_term_size_bounded(l, 256) < prop_term_size_bounded(r, 256)
    })
}

pub(super) fn solve<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::projected(ctx, budget)?;
    for (i, h) in ctx.hypotheses().iter().enumerate().take(MAX_POOL_FACTS) {
        let (n, steps, t) = conclusion(h.term());
        let Eq(Set, l, r) = t else {
            continue;
        };
        let left = prop_term_size_bounded(l, 256);
        let right = prop_term_size_bounded(r, 256);
        if n == 0
            || n > MAX_DEPTH
            || steps <= n
            || steps > 2 * MAX_DEPTH
            || left >= right
            || right > 256
            || !matches!((l.as_ref(), r.as_ref()), (App(..), App(..)))
        {
            continue;
        }
        for (from, reverse) in [(l, false), (r, true)] {
            if from.application_spine().0 != a.application_spine().0 {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let rule = Conversion {
                index: i,
                n,
                steps,
                from,
                reverse,
            };
            let mut trial = rec.clone();
            if let Some(proof) = rule.connect(&mut local, a, b, budget, &mut trial) {
                *rec = trial;
                return Some(proof);
            }
            local.discard_cache();
        }
    }
    None
}

struct Conversion<'a, G> {
    index: usize,
    n: usize,
    steps: usize,
    from: &'a Term<G>,
    reverse: bool,
}

impl<G: Clone + Ord> Conversion<'_, G> {
    fn connect(
        &self,
        local: &mut Local<'_, G>,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = local.ctx;
        let first = self.change(local, a, budget, rec)?;
        let Eq(_, _, x) = first.statement().term() else {
            return None;
        };
        let last = self.under(local, b, budget, rec, MAX_DEPTH)?;
        let Eq(_, _, y) = last.statement().term() else {
            return None;
        };
        let target = Eq(Set, x.clone(), y.clone());
        let proof = local
            .guard(&target, budget, rec, MAX_DEPTH)
            .or_else(|| apply(local, &target, budget, rec))?;
        let first = rec.prove_trans_in(ctx, first, proof).ok()?;
        let last = rec.prove_symm_in(ctx, last).ok()?;
        rec.prove_trans_in(ctx, first, last).ok()
    }

    fn under(
        &self,
        local: &mut Local<'_, G>,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let App(f, x) = t {
            if let Some(step) = self.change(local, t, budget, rec) {
                return Some(step);
            }
            let func = self.under(local, f, budget, rec, depth - 1)?;
            let arg = self.under(local, x, budget, rec, depth - 1)?;
            rec.prove_cong_app(func, arg).ok()
        } else {
            rec.prove_refl(&local.ctx.scoped_term(t).ok()?).ok()
        }
    }

    fn change(
        &self,
        local: &mut Local<'_, G>,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let mut slots = vec![None; self.n];
        if !match_pattern(self.from, t, self.n, 0, &mut slots) {
            return None;
        }
        let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
        let ctx = local.ctx;
        let source = rec.use_hypothesis_in(ctx, self.index).ok()?;
        let step =
            backchain::apply_with(ctx, source, self.steps, args.into_iter(), rec, |g, r| {
                local
                    .known(g, r)
                    .or_else(|| by_cases(local, g, budget, r))
                    .or_else(|| local.input(g, budget, r, MAX_DEPTH))
            })?;
        if self.reverse {
            rec.prove_symm_in(ctx, step).ok()
        } else {
            Some(step)
        }
    }
}

/// If a guard depends on an element of an explicitly enumerated set,
/// split that guard alone. The cost is additive across different parameters.
fn by_cases<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, h) in ctx.hypotheses().iter().enumerate().take(MAX_POOL_FACTS) {
        let Forall(Set, body) = h.term() else {
            continue;
        };
        let (Eq(Prop, p, q) | Imp(p, q)) = body.as_ref() else {
            continue;
        };
        if !matches!(q.as_ref(), Or(..)) {
            continue;
        }
        for (j, input) in ctx.hypotheses().iter().enumerate().take(MAX_DEPTH) {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slot = [None];
            if !match_pattern(p, input.term(), 1, 0, &mut slot) {
                continue;
            }
            let [Some(t)] = slot else {
                continue;
            };
            let (_, occurs) =
                crate::engines::patterns::substitution::replace_subterm(goal, &t, &t, 0);
            if !occurs {
                continue;
            }
            let law = rec.use_hypothesis_in(ctx, i).ok()?;
            let instantiated = rec.prove_forall_elim(law, ctx.scoped_term(&t).ok()?).ok()?;
            let given = rec.use_hypothesis_in(ctx, j).ok()?;
            let choice = if matches!(body.as_ref(), Imp(..)) {
                rec.prove_imp_elim(instantiated, given)
            } else {
                rec.prove_eq_mp(instantiated, given)
            }
            .ok()?;
            if let Some(result) = finite::branches(ctx, choice, &t, goal, budget, rec, MAX_DEPTH) {
                return Some(result);
            }
        }
    }
    None
}
