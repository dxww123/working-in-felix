//! Recover the conjunction defining a locally named choice. Match a
//! candidate witness from one conjunct, then prove the entire predicate.
//! Only a supplied selection law can transfer it to the selected value.
use super::*;
use CoreType::Set;
use Term::{And, App, Eq, Lam, LogicalSelect};
#[cfg(test)]
mod tests;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> Option<usize> {
    if !matches!(p.goal.term(), And(..)) || p.ctx.hypotheses().len() > 96 {
        return None;
    }
    let mut expected = None;
    p.premises.iter().take(MAX_RULES).position(|pr| {
        let Term::Forall(CoreType::Arrow(x, y), _) = pr.fact.term() else {
            return false;
        };
        if x.as_ref() != &Set || y.as_ref() != &CoreType::Prop {
            return false;
        }
        let law = expected.get_or_insert_with(|| {
            felix_core::logical_selection_witness(Set).eliminate_void::<G>()
        });
        pr.fact.term() == law.term()
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    slot: usize,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + slot + 1)
        .then_some(())?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(Set, l, c) = h.term() else { continue };
        for (name, choice, rev) in [(l, c, true), (c, l, false)] {
            let App(op, pred) = choice.as_ref() else {
                continue;
            };
            let (LogicalSelect(Set), Lam(Set, body)) = (op.as_ref(), pred.as_ref()) else {
                continue;
            };
            if !matches!(body.as_ref(), And(..)) {
                continue;
            }
            let size = prop_term_size_bounded(body, 512);
            if size >= 512 || !b.consume_work(size.div_ceil(16)) {
                return None;
            }
            if &felix_core::instantiate_canonical(name, body) != p.goal.term() {
                continue;
            }
            let mut local = Local::projected(ctx, b)?;
            let Some((value, proof)) = local.witness_for_choice(body, b, r) else {
                continue;
            };
            b.consume_work(8).then_some(())?;
            let predicate = ctx.scoped_term(pred).ok()?;
            let law = r.use_premise_in(ctx, slot).ok()?;
            let law = r.prove_forall_elim(law, predicate.clone()).ok()?;
            let law = r
                .prove_forall_elim(law, ctx.scoped_term(&value).ok()?)
                .ok()?;
            let Term::Imp(guard, _) = law.statement().term() else {
                return None;
            };
            let known = r
                .prove_convert_in(ctx, proof, &ctx.scoped_term(guard).ok()?)
                .ok()?;
            let selected = r.prove_imp_elim(law, known).ok()?;
            let mut eq = r.use_hypothesis_in(ctx, i).ok()?;
            if rev {
                eq = r.prove_symm_in(ctx, eq).ok()?;
            }
            let refl = r.prove_refl(&predicate).ok()?;
            let change = r.prove_cong_app(refl, eq).ok()?;
            let named = r.prove_eq_mp(change, selected).ok()?;
            return r.prove_convert_in(ctx, named, p.goal).ok();
        }
    }
    None
}

impl<G: Clone + Ord> Local<'_, G> {
    fn witness_for_choice(
        &mut self,
        body: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<(Term<G>, BuiltProof<G>)> {
        let mut tried = BTreeSet::new();
        for part in backchain::conjuncts(body)? {
            for id in 0..self.pool.facts.len() {
                let fact = &self.pool.facts[id].term;
                if std::mem::discriminant(part) != std::mem::discriminant(fact) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = [None];
                if !matching::match_trigger(part, fact, &mut slots, b)? {
                    continue;
                }
                let Some(value) = slots[0].take() else {
                    continue;
                };
                if !tried.insert(value.clone()) {
                    continue;
                }
                let instance = felix_core::instantiate_canonical(&value, body);
                let mark = r.checkpoint();
                if let Some(pf) = self.choice_conjuncts(&instance, b, r, MAX_DEPTH) {
                    return Some((value, pf));
                }
                self.discard_cache();
                r.rollback(mark);
            }
        }
        None
    }
    fn choice_conjuncts(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let And(l, c) = t {
            let a = self.choice_conjuncts(l, b, r, depth - 1)?;
            let y = self.choice_conjuncts(c, b, r, depth - 1)?;
            return r.prove_and_intro(a, y).ok();
        }
        self.known(t, r)
    }
}
