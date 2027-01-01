//! Pluggable proof-search engine pipeline for `felix-solver`.
//!
//! Engines run in ascending order of cost (cheapest first). Every engine is
//! untrusted search code that must produce a `felix_kernel::BuiltProof<G>`
//! through `ProofReconstructor`. Returning `EngineResult::Incomplete` cleanly
//! advances to the next engine or leaves the obligation unresolved.

pub mod congruence;
pub mod direct;
pub mod goal_split;
pub mod ho_reduce;
mod patterns;
pub(crate) mod positive;
pub mod prop_inst;
pub(crate) mod set_builders;
pub mod superposition;

use felix_kernel::BuiltProof;

use crate::{IncompleteReason, SolverBudget};

/// Allocate a fraction of a work budget without overflowing before division.
/// The numerator and denominator describe a share, never a budget increase.
pub(crate) fn share(value: usize, numerator: usize, denominator: u128) -> usize {
    debug_assert!(denominator != 0 && numerator as u128 <= denominator);
    ((value as u128 * numerator as u128) / denominator) as usize
}

pub(crate) fn percent(value: usize, pct: usize) -> usize {
    share(value, pct, 100)
}

#[test]
fn work_shares_keep_the_remainder_at_machine_limits() {
    for value in [
        0,
        1,
        99,
        100,
        101,
        usize::MAX / 2,
        usize::MAX - 1,
        usize::MAX,
    ] {
        for pct in 0..=100 {
            assert_eq!(
                percent(value, pct),
                value / 100 * pct + (value % 100) * pct / 100
            );
        }
        for leaves in [2, 5, usize::MAX] {
            let cap = share(value, 3, leaves as u128 * 2);
            assert!(cap <= value);
            assert_eq!(cap as u128, (value as u128 * 3 / 2) / leaves as u128);
        }
    }
}

/// Per-engine execution outcome.
#[derive(Debug)]
pub enum EngineResult<G> {
    Proved {
        proof: BuiltProof<G>,
        work_used: usize,
        clauses_generated: usize,
    },
    Incomplete {
        reason: IncompleteReason,
        work_used: usize,
        clauses_generated: usize,
    },
}

impl<G> EngineResult<G> {
    /// Charge the failed alternative as well as the selected proof.
    pub(crate) fn with_prior(mut self, work: usize, clauses: usize) -> Self {
        let (w, c) = match &mut self {
            Self::Proved {
                work_used,
                clauses_generated,
                ..
            }
            | Self::Incomplete {
                work_used,
                clauses_generated,
                ..
            } => (work_used, clauses_generated),
        };
        *w = w.saturating_add(work);
        *c = c.saturating_add(clauses);
        self
    }

    pub(crate) fn retry(self, next: impl FnOnce() -> Self) -> Self {
        match self {
            Self::Incomplete {
                reason,
                work_used,
                clauses_generated,
            } if !reason.is_rejected() => next().with_prior(work_used, clauses_generated),
            terminal => terminal,
        }
    }
}

/// A retry changes the order and extent of proof search only. All profiles
/// share the same reconstruction and replay checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SearchProfile {
    Standard,
    Compact,
    Opaque,
    Ground,
    Leaf,
    SetQuantifiers,
}

/// Shared mutable work budget passed across sequential engines in one `solve` call.
#[derive(Clone, Copy, Debug)]
pub struct BudgetTracker {
    remaining_work: usize,
    max_clauses: usize,
    tier: u8,
    pub(crate) profile: SearchProfile,
    /// Keep the alternative local search policy across subproblem slices.
    pub(crate) local_retry: bool,
    has_full_fallback: bool,
    generated: usize,
    rejected: Option<crate::RejectionReason>,
}

impl BudgetTracker {
    pub fn new(budget: SolverBudget) -> Self {
        Self {
            remaining_work: budget.max_work,
            max_clauses: budget.max_clauses,
            tier: 1,
            profile: SearchProfile::Standard,
            local_retry: false,
            has_full_fallback: false,
            generated: 0,
            rejected: None,
        }
    }

    pub fn new_tier2(budget: SolverBudget) -> Self {
        Self {
            tier: 2,
            ..Self::new(budget)
        }
    }

    pub fn new_tier3(budget: SolverBudget) -> Self {
        Self {
            tier: 3,
            ..Self::new(budget)
        }
    }

    /// A capped exploratory view is followed by a full search. Return
    /// unspent quota to that caller before trying optional semantic splits.
    pub(crate) fn reserve_full_fallback(&mut self) {
        self.has_full_fallback = true;
    }

    pub(crate) fn has_full_fallback(&self) -> bool {
        self.has_full_fallback
    }

    #[inline]
    pub fn is_tier2(&self) -> bool {
        self.tier >= 2
    }

    #[inline]
    pub fn is_tier3(&self) -> bool {
        self.tier >= 3
    }

    #[cfg(feature = "workload")]
    #[inline]
    pub(crate) fn tier(&self) -> u8 {
        self.tier
    }

    pub fn with_work_cap(&self, cap: usize) -> Self {
        Self {
            remaining_work: self.remaining_work.min(cap),
            generated: 0,
            ..*self
        }
    }

    pub(crate) fn compact_retry(&self, limits: SolverBudget) -> Self {
        let mut retry = self.with_tier1_cap(limits.max_work);
        retry.max_clauses = retry.max_clauses.min(limits.max_clauses);
        retry.profile = SearchProfile::Compact;
        retry
    }

    pub(crate) fn is_compact(&self) -> bool {
        self.profile == SearchProfile::Compact
    }

    pub(crate) fn limit_expansion(&self) -> bool {
        matches!(self.profile, SearchProfile::Compact | SearchProfile::Ground)
    }

    pub(crate) fn with_tier1_cap(&self, cap: usize) -> Self {
        Self {
            remaining_work: self.remaining_work.min(cap),
            tier: 1,
            generated: 0,
            ..*self
        }
    }

    pub(crate) fn rejection(&self) -> Option<IncompleteReason> {
        self.rejected.map(IncompleteReason::Rejected)
    }

    pub(crate) fn reject(&mut self, why: crate::RejectionReason) -> IncompleteReason {
        IncompleteReason::Rejected(*self.rejected.get_or_insert(why))
    }

    /// A local cap is borrowed from its parent. Only actual expenditure
    /// transfers back. Integrity errors always propagate, including on a miss.
    pub(crate) fn settle(&mut self, allowance: usize, child: &Self) -> usize {
        let spent = allowance.saturating_sub(child.remaining_work());
        self.deduct(spent);
        self.rejected = self.rejected.or(child.rejected);
        self.generated = self.generated.saturating_add(child.generated);
        spent
    }

    /// A nested engine may debit the tracker, report a charge, or both.
    /// Charge the larger value once. An overrun cannot authorize a proof
    /// or spend work reserved for subsequent alternatives.
    pub(crate) fn run_capped<G>(
        &mut self,
        cap: usize,
        run: impl FnOnce(&mut Self) -> EngineResult<G>,
    ) -> EngineResult<G> {
        let slice = self.with_work_cap(cap);
        self.run_slice(slice, run)
    }

    /// Like `run_capped`, but runs the nested probe in Tier-1 mode so small
    /// pure-logic entailment checks do not fragment across Tier-2 portfolios
    /// while preserving full work, clause, overrun, and rejection accounting.
    pub(crate) fn run_tier1_capped<G>(
        &mut self,
        cap: usize,
        run: impl FnOnce(&mut Self) -> EngineResult<G>,
    ) -> EngineResult<G> {
        let slice = self.with_tier1_cap(cap);
        self.run_slice(slice, run)
    }

    fn run_slice<G>(
        &mut self,
        mut slice: Self,
        run: impl FnOnce(&mut Self) -> EngineResult<G>,
    ) -> EngineResult<G> {
        if let Some(reason) = self.rejection() {
            return EngineResult::Incomplete {
                reason,
                work_used: 0,
                clauses_generated: 0,
            };
        }
        let available = slice.remaining_work();
        let mut outcome = run(&mut slice);
        if let EngineResult::Incomplete {
            reason: IncompleteReason::Rejected(why),
            ..
        } = &outcome
        {
            slice.reject(*why);
        }
        self.rejected = slice.rejected;
        let (reported, generated) = match &mut outcome {
            EngineResult::Proved {
                work_used,
                clauses_generated,
                ..
            }
            | EngineResult::Incomplete {
                work_used,
                clauses_generated,
                ..
            } => (work_used, clauses_generated),
        };
        // Subgoals may be hidden behind Option-returning proof tactics.
        // Their measured generation survives failure or rollback. A parent
        // reporting these same clauses must not charge them twice.
        *generated = (*generated).max(slice.generated);
        let generated = *generated;
        self.generated = self.generated.saturating_add(generated);
        let actual = available.saturating_sub(slice.remaining_work());
        let spent = actual.max((*reported).min(available));
        self.deduct(spent);
        if self.rejected.is_some() || *reported > available {
            return EngineResult::Incomplete {
                reason: self
                    .rejection()
                    .unwrap_or(IncompleteReason::BudgetExhausted),
                work_used: spent,
                clauses_generated: generated,
            };
        }
        *reported = spent;
        outcome
    }

    pub fn deduct(&mut self, units: usize) {
        self.remaining_work = self.remaining_work.saturating_sub(units);
    }

    pub fn remaining_work(&self) -> usize {
        self.remaining_work
    }

    pub fn max_clauses(&self) -> usize {
        self.max_clauses
    }

    /// Prepay a small block of constructor visits at a time. Credit belongs
    /// to a single preprocessing operation and cannot transfer between passes.
    pub(crate) fn prepay(&mut self, operations: usize, credit: &mut usize) -> bool {
        const BLOCK: usize = 32;
        if operations <= *credit {
            *credit -= operations;
        } else {
            let needed = operations - *credit;
            if !self.consume_work(needed.div_ceil(BLOCK)) {
                return false;
            }
            *credit = (BLOCK - needed % BLOCK) % BLOCK;
        }
        true
    }

    pub fn consume_work(&mut self, units: usize) -> bool {
        if units > self.remaining_work {
            self.remaining_work = 0;
            false
        } else {
            self.remaining_work -= units;
            true
        }
    }
}

#[test]
fn nested_engines_cannot_double_charge_or_overrun_their_share() {
    let mut parent = BudgetTracker::new(SolverBudget {
        max_work: 20,
        ..Default::default()
    });
    for (report, expected) in [(0, 3), (3, 3), (4, 4), (usize::MAX, 5)] {
        let before = parent.remaining_work();
        let result = parent.run_capped::<u32>(5, |child| {
            assert!(child.consume_work(3));
            EngineResult::Incomplete {
                reason: IncompleteReason::Saturated,
                work_used: report,
                clauses_generated: 1,
            }
        });
        let EngineResult::Incomplete {
            reason,
            work_used,
            clauses_generated,
        } = result
        else {
            panic!("unexpected proof")
        };
        assert_eq!(parent.remaining_work(), before - expected);
        assert_eq!(work_used, expected);
        assert_eq!(reason == IncompleteReason::BudgetExhausted, report > 5);
        assert_eq!(clauses_generated, 1);
    }
}

#[test]
fn projected_clauses_survive_a_discarded_proof_without_double_charging() {
    let mut root = BudgetTracker::new_tier2(SolverBudget::default());
    let start = root.remaining_work();
    root.reserve_full_fallback();
    for reported in [0, 7] {
        let result: EngineResult<u32> = root.run_capped(100, |view| {
            assert!(view.has_full_fallback());
            let mut scratch = view.with_work_cap(60);
            let _: EngineResult<u32> = scratch.run_capped(40, |attempt| {
                assert!(attempt.consume_work(10));
                EngineResult::Incomplete {
                    work_used: 10,
                    clauses_generated: 7,
                    reason: IncompleteReason::BudgetExhausted,
                }
            });
            assert_eq!(view.settle(60, &scratch), 10);
            EngineResult::Incomplete {
                work_used: 0,
                clauses_generated: reported,
                reason: IncompleteReason::Saturated,
            }
        });
        assert!(matches!(
            result,
            EngineResult::Incomplete {
                work_used: 10,
                clauses_generated: 7,
                ..
            }
        ));
    }
    assert_eq!(root.generated, 14);
    assert_eq!(root.remaining_work(), start - 20);
}
