//! Match the inputs of an existential theorem against rigid local facts.
//! This also handles an output that binds auxiliary witnesses not present
//! in the goal. The output itself is used only after checking all guards.
use super::*;

pub(super) fn nested<G>(t: &Term<G>) -> bool {
    let Term::Exists(_, b) = t else {
        return false;
    };
    matches!(b.as_ref(),Term::And(_,r) if matches!(r.as_ref(),Term::Exists(..)))
}

pub(super) fn bind<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut rule: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    let facts = joint::atoms(ctx);
    while let Term::Forall(_, b) = rule {
        rule = b;
    }
    while let Term::Imp(g, b) = rule {
        rule = b;
        for &h in &facts {
            if std::mem::discriminant(g.as_ref()) != std::mem::discriminant(h) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut next = slots.to_vec();
            if match_pattern(g, h, slots.len(), 0, &mut next) {
                slots.clone_from_slice(&next);
                break;
            }
        }
        if slots.iter().all(Option::is_some) {
            return Some(());
        }
    }
    None
}
