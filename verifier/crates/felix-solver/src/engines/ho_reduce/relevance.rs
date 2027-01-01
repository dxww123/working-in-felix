use super::*;
use crate::relevance::symbols;

/// Compute HO-side SInE BFS levels (`0` = goal/hyps, `1..=5` = connected premises,
/// `255` = disconnected distractor). `EqDef` premises are triggered ONLY by their LHS
/// defined head symbol so hundreds of unrelated `df_i = λ...` definitions never starve
/// unfolding, instantiation, or `by_ty` candidate tables!
pub(super) fn compute_ho_sine_levels_with_seeds<G: Clone + Ord>(
    work_ctx: &ProofContext<G>,
    work_goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    skip_premises: &[bool],
    defs: &[EqDef<G>],
    budget: &mut BudgetTracker,
) -> Result<(Vec<u8>, bool), IncompleteReason> {
    let mut def_head_by_prem: BTreeMap<usize, symbols::Symbol<G>> = BTreeMap::new();
    for d in defs {
        // Keep guarded equivalences/equations indexed on all their rare symbols in SInE so
        // symmetric guarded theorems remain reachable when only the RHS symbol appears in the goal.
        if d.is_guarded() {
            continue;
        }
        if let FactRef::Premise(ix) = d.source {
            if skip_premises.get(ix).copied().unwrap_or(false) {
                continue;
            }
            if let Some(sym) = symbols::head(&d.head) {
                def_head_by_prem.insert(ix, sym);
            }
        }
    }

    let mut credit = 0;
    symbols::levels_with_skip_info(
        work_ctx,
        work_goal,
        embedded_premises.iter(),
        skip_premises,
        def_head_by_prem,
        || budget.prepay(1, &mut credit).then_some(()),
    )
    .ok_or(IncompleteReason::BudgetExhausted)
}

pub(super) fn compute_ho_sine_levels<G: Clone + Ord>(
    work_ctx: &ProofContext<G>,
    work_goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    skip_premises: &[bool],
    defs: &[EqDef<G>],
    budget: &mut BudgetTracker,
) -> Result<Vec<u8>, IncompleteReason> {
    compute_ho_sine_levels_with_seeds(
        work_ctx,
        work_goal,
        embedded_premises,
        skip_premises,
        defs,
        budget,
    )
    .map(|(levels, _)| levels)
}

#[inline]
pub(super) fn fact_sine_level(src: FactRef, prem_levels: &[u8]) -> u8 {
    match src {
        FactRef::HypFromBottom(_) => 0,
        FactRef::Premise(ix) => prem_levels.get(ix).copied().unwrap_or(0),
    }
}
