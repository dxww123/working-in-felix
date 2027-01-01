//! Telemetry, work accounting, and failure diagnostics for `felix-solver`.

use std::collections::BTreeMap;
use std::fmt;
use std::time::Duration;

/// A terminal failure. A different tactic cannot repair an invalid proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum RejectionReason {
    Kernel,
    Premise,
    GoalMismatch,
}

/// Reason why the in-process solver declined or failed to close an obligation.
///
/// An incomplete search cannot authorize the goal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum IncompleteReason {
    /// Solver was disabled in configuration.
    Disabled,
    /// Problem contains constructs outside the active engines' fragment.
    UnsupportedFragment,
    /// Deterministic search work budget was exhausted.
    BudgetExhausted,
    /// Internal search reached its clause/term memory cap.
    ClauseLimit,
    /// A candidate exceeded a reconstruction limit or could not be rebuilt.
    ReconstructionLimit,
    /// Reject this request, including any remaining fallback attempts.
    Rejected(RejectionReason),
    /// Active engines saturated without deriving a refutation/proof.
    Saturated,
}

impl IncompleteReason {
    pub const fn is_rejected(self) -> bool {
        matches!(self, Self::Rejected(_))
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::UnsupportedFragment => "unsupported",
            Self::BudgetExhausted => "budget",
            Self::ClauseLimit => "clause_limit",
            Self::ReconstructionLimit => "reconstruct_limit",
            Self::Rejected(RejectionReason::Kernel) => "kernel_rejected",
            Self::Rejected(RejectionReason::Premise) => "invalid_premise",
            Self::Rejected(RejectionReason::GoalMismatch) => "goal_mismatch",
            Self::Saturated => "saturated",
        }
    }
}

/// Per-call resource and timing telemetry returned by `solve`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SolveStats {
    pub work_used: usize,
    pub clauses_generated: usize,
    pub proof_nodes: usize,
    pub elapsed: Duration,
}

/// Aggregated telemetry across many obligations (e.g. one module or a whole run).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SolverTelemetry {
    pub calls: usize,
    pub proved: usize,
    pub proved_by_engine: BTreeMap<&'static str, usize>,
    pub incomplete_by_reason: BTreeMap<IncompleteReason, usize>,
    pub total_work: usize,
    pub total_clauses_generated: usize,
    pub total_proof_nodes: usize,
    pub total_elapsed: Duration,
}

impl SolverTelemetry {
    fn record_cost(&mut self, stats: SolveStats) {
        self.calls += 1;
        self.total_work = self.total_work.saturating_add(stats.work_used);
        self.total_clauses_generated = self
            .total_clauses_generated
            .saturating_add(stats.clauses_generated);
        self.total_elapsed = self.total_elapsed.saturating_add(stats.elapsed);
    }

    pub fn record_proved(&mut self, engine: &'static str, stats: SolveStats) {
        self.record_cost(stats);
        self.proved += 1;
        *self.proved_by_engine.entry(engine).or_insert(0) += 1;
        self.total_proof_nodes = self.total_proof_nodes.saturating_add(stats.proof_nodes);
    }

    pub fn record_incomplete(&mut self, reason: IncompleteReason, stats: SolveStats) {
        self.record_cost(stats);
        *self.incomplete_by_reason.entry(reason).or_insert(0) += 1;
    }

    pub fn merge(&mut self, other: &Self) {
        self.calls = self.calls.saturating_add(other.calls);
        self.proved = self.proved.saturating_add(other.proved);
        for (&engine, &count) in &other.proved_by_engine {
            *self.proved_by_engine.entry(engine).or_insert(0) += count;
        }
        for (&reason, &count) in &other.incomplete_by_reason {
            *self.incomplete_by_reason.entry(reason).or_insert(0) += count;
        }
        self.total_work = self.total_work.saturating_add(other.total_work);
        self.total_clauses_generated = self
            .total_clauses_generated
            .saturating_add(other.total_clauses_generated);
        self.total_proof_nodes = self
            .total_proof_nodes
            .saturating_add(other.total_proof_nodes);
        self.total_elapsed = self.total_elapsed.saturating_add(other.total_elapsed);
    }

    pub fn hit_rate_percent(&self) -> f64 {
        if self.calls == 0 {
            0.0
        } else {
            (self.proved as f64) * 100.0 / (self.calls as f64)
        }
    }
}

impl fmt::Display for SolverTelemetry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "calls={} proved={} ({:.1}%) elapsed={:.1}ms work={} proof_nodes={} clauses={}",
            self.calls,
            self.proved,
            self.hit_rate_percent(),
            self.total_elapsed.as_secs_f64() * 1000.0,
            self.total_work,
            self.total_proof_nodes,
            self.total_clauses_generated,
        )?;
        if !self.proved_by_engine.is_empty() {
            write!(f, " engines={{")?;
            for (i, (eng, cnt)) in self.proved_by_engine.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{eng}:{cnt}")?;
            }
            write!(f, "}}")?;
        }
        if !self.incomplete_by_reason.is_empty() {
            write!(f, " incomplete={{")?;
            for (i, (reason, cnt)) in self.incomplete_by_reason.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}:{cnt}", reason.as_str())?;
            }
            write!(f, "}}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn telemetry_merges_all_costs_but_only_finished_proof_nodes() {
        let mut module = SolverTelemetry::default();
        module.record_proved(
            "direct",
            SolveStats {
                work_used: 17,
                clauses_generated: 4,
                proof_nodes: 9,
                elapsed: Duration::from_nanos(23),
            },
        );
        let mut total = SolverTelemetry::default();
        total.record_incomplete(
            IncompleteReason::BudgetExhausted,
            SolveStats {
                work_used: 13,
                clauses_generated: 5,
                proof_nodes: 3,
                elapsed: Duration::from_nanos(29),
            },
        );
        total.merge(&module);
        assert_eq!((total.calls, total.proved), (2, 1));
        assert_eq!(total.total_work, 30);
        assert_eq!(total.total_clauses_generated, 9);
        assert_eq!(total.total_elapsed, Duration::from_nanos(52));
        assert_eq!(total.total_proof_nodes, 9);
        assert!(total.to_string().contains("clauses=9"));
    }
}
