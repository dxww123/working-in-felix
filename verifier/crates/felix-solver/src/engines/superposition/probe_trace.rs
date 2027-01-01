//! Observations for specialized probes that do not select given clauses.
//! Keep the reported work separate from the budget delta. In particular,
//! a probe may charge preparation and return no search outcome at all.
use super::{BudgetTracker, GroundCdclOutcome, SaturationOutcome};
use crate::workload::clauses::{self, Probe};
#[cfg(test)]
mod tests;

pub(super) struct Start {
    name: &'static str,
    input_count: usize,
    before: usize,
    cap: Option<usize>,
}

impl Start {
    pub(super) fn new(
        name: &'static str,
        input_count: usize,
        budget: &BudgetTracker,
        cap: Option<usize>,
    ) -> Self {
        Self {
            name,
            input_count,
            before: budget.remaining_work(),
            cap,
        }
    }

    pub(super) fn finish(self, budget: &BudgetTracker, result: &impl Outcome) {
        if clauses::sampling().is_none() {
            return;
        }
        let (status, counts) = result.summary();
        clauses::record_probe(Probe {
            index: 0,
            after_strategies: 0,
            engine: self.name,
            tier: usize::from(budget.tier()),
            input_count: self.input_count,
            remaining_before: self.before,
            remaining_after: budget.remaining_work(),
            cap: self.cap,
            result: status,
            reported: counts.map(|c| c.0),
            generated: counts.map(|c| c.1),
        });
    }
}

type Summary = (&'static str, Option<(usize, usize)>);

pub(super) trait Outcome {
    fn summary(&self) -> Summary;
}

impl Outcome for SaturationOutcome {
    fn summary(&self) -> Summary {
        let result = match self {
            Self::Refuted { .. } => "refutation_candidate",
            Self::Saturated { complete: true, .. } => "saturated",
            Self::Saturated {
                complete: false, ..
            } => "partial",
            Self::BudgetExhausted { .. } => "budget",
            Self::ClauseLimit { .. } => "clause_limit",
        };
        (result, Some(self.counts()))
    }
}

impl Outcome for Option<SaturationOutcome> {
    fn summary(&self) -> Summary {
        self.as_ref()
            .map_or(("no_candidate", None), Outcome::summary)
    }
}

impl Outcome for GroundCdclOutcome {
    fn summary(&self) -> Summary {
        match self {
            Self::Refuted(r) => r.summary(),
            Self::CompleteSat {
                work_used,
                clauses_generated,
            } => ("ground_sat", Some((*work_used, *clauses_generated))),
            Self::Unknown {
                work_used,
                clauses_generated,
            } => ("unknown", Some((*work_used, *clauses_generated))),
        }
    }
}
