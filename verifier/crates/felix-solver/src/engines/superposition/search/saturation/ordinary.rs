//! Ordinary saturation retains the set-of-support input policy and can
//! reclaim a bounded number of heavy passive clauses in tier two.
use super::{
    run, Branch, BudgetTracker, ClauseArena, ClauseId, Derived, End, Pass, Policy, RawInputClause,
    SaturationOutcome, StrategySpec, SymMeta,
};
use crate::engines::superposition::search::SeenTable;

pub(in crate::engines::superposition) fn saturate_pass(
    inputs: &[RawInputClause],
    base: &[usize],
    aliases: &[RawInputClause],
    strategy: StrategySpec,
    table: &SymMeta,
    budget: &mut BudgetTracker,
    cap: usize,
) -> SaturationOutcome {
    run(
        Plain::default(),
        inputs,
        base,
        aliases,
        strategy,
        table,
        budget,
        cap,
    )
}

#[derive(Default)]
struct Plain {
    seen: SeenTable,
    evictions: usize,
}

impl Policy for Plain {
    const AVATAR: bool = false;
    fn remember(&mut self, id: ClauseId, arena: &ClauseArena) -> bool {
        self.seen.insert(id, arena)
    }
    fn forget(&mut self, id: ClauseId, arena: &ClauseArena) {
        self.seen.remove(id, arena);
    }
    fn eligible(&self, _: ClauseId, _: ClauseId) -> bool {
        true
    }

    fn reserve(&mut self, pass: &mut Pass<'_>) {
        let max_evictions = if pass.is_deep() { 12 } else { 3 };
        if pass.policy.tier2
            && self.evictions < max_evictions
            && pass.live.residence.evict(&mut self.seen, &pass.arena)
        {
            self.evictions += 1;
            pass.complete = false;
        }
    }

    fn infer(&mut self, pass: &mut Pass<'_>, id: ClauseId, age: u32) -> Result<Derived, End> {
        pass.infer::<Self>(
            id,
            age,
            Branch {
                eligible: |_| true,
                valid: |_| true,
                forget: |old, arena: &ClauseArena| self.forget(old, arena),
            },
        )
    }
}
