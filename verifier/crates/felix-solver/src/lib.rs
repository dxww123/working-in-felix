//! In-process, proof-producing automated theorem prover for `felix-verifier`.
//!
//! # Soundness contract (strictly outside TCB)
//!
//! `felix-solver` sits strictly **outside** the Trusted Computing Base:
//! - It depends only on `felix-core` and `felix-kernel` (pure `std`,
//!   `unsafe_code = "forbid"`).
//! - Every `SolveOutcome::Proved` carries a sealed `felix_kernel::BuiltProof<G>`
//!   constructed solely through checked `felix-kernel` proof combinators.
//! - Any search error, unsupported fragment, budget exhaustion, or proof
//!   reconstruction failure returns `SolveOutcome::Incomplete`. The caller
//!   must not publish a fact on the strength of a search verdict.

mod dag;
pub mod engines;
pub mod reconstruct;
mod relevance;
pub mod stats;

#[cfg(test)]
mod tests;

mod strategy;

#[cfg(any(feature = "guidance", feature = "workload"))]
mod clause_features;
#[cfg(feature = "guidance")]
pub mod guidance;

#[cfg(feature = "workload")]
pub mod workload;

use felix_core::{FoundationAxiomTag, FrozenCheckedCore, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

pub use crate::reconstruct::{ProofReconstructor, ReconstructError};
pub use crate::stats::{IncompleteReason, RejectionReason, SolveStats, SolverTelemetry};

/// Whether the obligation expects a direct theorem proof or a contradiction.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum SolverTaskMode {
    Theorem,
    Contradiction,
}

/// Provenance of a premise passed to the solver so proof reconstruction knows
/// whether to reference `felix_kernel::foundation_proof` or allocate an `ImportIx`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum PremiseSource {
    /// Ordinary checked/imported fact: if used, caller must push it into `auto_imports`.
    Imported,
    /// Built-in foundation axiom: emitted directly via `felix_kernel::foundation_proof`.
    Foundation(FoundationAxiomTag),
}

/// A single authorized closed premise visible to the in-process solver.
#[derive(Clone, Copy, Debug)]
pub struct SolverPremise<'a, G> {
    pub name: &'a str,
    pub fact: &'a FrozenCheckedCore<G>,
    pub source: PremiseSource,
}

/// Deterministic resource caps governing a single `solve` invocation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SolverBudget {
    /// Maximum deterministic search work units across all engines.
    pub max_work: usize,
    /// Maximum generated clauses/items retained during search.
    pub max_clauses: usize,
    /// Maximum reconstructed kernel proof steps per attempt.
    pub max_proof_nodes: usize,
}

impl Default for SolverBudget {
    fn default() -> Self {
        Self {
            max_work: 16_384,
            max_clauses: 2_048,
            max_proof_nodes: 8_192,
        }
    }
}

/// Configuration for Tier-2 escalation, triggered ONLY when the Tier-1
/// fast-path returns non-saturated `Incomplete`. Keeps Tier-1 latency at zero
/// overhead while unlocking deeper budgets, enhanced CNF, and diverse portfolios
/// on genuinely hard problems.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Tier2Config {
    pub enabled: bool,
    pub work_multiplier: usize,
    pub clause_multiplier: usize,
    pub proof_node_multiplier: usize,
}

impl Default for Tier2Config {
    fn default() -> Self {
        Self {
            enabled: true,
            work_multiplier: 16,
            clause_multiplier: 8,
            proof_node_multiplier: 40,
        }
    }
}

/// Configuration controlling whether and how `felix-solver` runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SolverConfig {
    /// The low-level API is opt-in. The verification driver enables it by default.
    pub enabled: bool,
    pub budget: SolverBudget,
    pub tier2: Tier2Config,
    pub enable_direct: bool,
    pub enable_congruence: bool,
    pub enable_prop_inst: bool,
    pub enable_superposition: bool,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            budget: SolverBudget::default(),
            tier2: Tier2Config::default(),
            enable_direct: true,
            enable_congruence: true,
            enable_prop_inst: true,
            enable_superposition: true,
        }
    }
}

impl SolverConfig {
    /// Enabled configuration with default deterministic budgets and all engines on.
    pub fn enabled_default() -> Self {
        Self {
            enabled: true,
            ..Self::default()
        }
    }

    /// Construct configuration from process environment variables:
    /// - `FELIX_INTERNAL_SOLVER=0` disables search (default: on)
    /// - `FELIX_SOLVER_MAX_WORK=<usize>` overrides `budget.max_work`
    /// - `FELIX_SOLVER_MAX_CLAUSES=<usize>` overrides `budget.max_clauses`
    /// - `FELIX_SOLVER_MAX_PROOF_NODES=<usize>` overrides `budget.max_proof_nodes`
    pub fn from_env() -> Self {
        let mut cfg = Self::enabled_default();
        if let Ok(raw) = std::env::var("FELIX_INTERNAL_SOLVER") {
            let trimmed = raw.trim().to_ascii_lowercase();
            cfg.enabled = matches!(trimmed.as_str(), "1" | "true" | "yes" | "on");
        }
        if let Ok(raw) = std::env::var("FELIX_SOLVER_MAX_WORK") {
            if let Ok(v) = raw.trim().parse::<usize>() {
                cfg.budget.max_work = v;
            }
        }
        if let Ok(raw) = std::env::var("FELIX_SOLVER_MAX_CLAUSES") {
            if let Ok(v) = raw.trim().parse::<usize>() {
                cfg.budget.max_clauses = v;
            }
        }
        if let Ok(raw) = std::env::var("FELIX_SOLVER_MAX_PROOF_NODES") {
            if let Ok(v) = raw.trim().parse::<usize>() {
                cfg.budget.max_proof_nodes = v;
            }
        }
        if let Ok(raw) = std::env::var("FELIX_SOLVER_TIER2") {
            let trimmed = raw.trim().to_ascii_lowercase();
            cfg.tier2.enabled = !matches!(trimmed.as_str(), "0" | "false" | "no" | "off");
        }
        if let Ok(raw) = std::env::var("FELIX_SOLVER_TIER2_WORK_MULT") {
            if let Ok(v) = raw.trim().parse::<usize>() {
                cfg.tier2.work_multiplier = v.max(1);
            }
        }
        cfg
    }
}

/// Complete input problem for a single in-process solve attempt.
#[derive(Clone, Copy, Debug)]
pub struct SolverProblem<'a, G> {
    pub ctx: &'a ProofContext<G>,
    pub goal: &'a ScopedCheckedCore<G>,
    pub premises: &'a [SolverPremise<'a, G>],
    pub task_mode: SolverTaskMode,
    /// Starting `ImportIx` slot for newly referenced `PremiseSource::Imported`
    /// premises (typically `auto_imports.len()` in `felix-checking`).
    pub import_base: usize,
}

/// Successful kernel-checked proof produced by `felix-solver`.
#[derive(Clone, Debug)]
pub struct SolvedProof<G> {
    /// Sealed proof ready for `felix-kernel` independent replay.
    pub proof: BuiltProof<G>,
    /// Ordered indices into `SolverProblem::premises` that were assigned
    /// `ImportIx(import_base + k)` and must be appended to `auto_imports`.
    pub used_premises: Vec<usize>,
    /// Name of the engine that closed the obligation.
    pub engine: &'static str,
    pub stats: SolveStats,
}

/// Outcome of a single `solve` call.
#[derive(Clone, Debug)]
pub enum SolveOutcome<G> {
    Proved(SolvedProof<G>),
    Incomplete {
        reason: IncompleteReason,
        stats: SolveStats,
    },
}

/// Attempt to discharge `problem` purely in-process with `felix-kernel` proof
/// reconstruction.
pub fn solve<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    config: &SolverConfig,
) -> SolveOutcome<G> {
    if problem.goal.core_type() != &felix_core::CoreType::Prop
        || problem
            .premises
            .iter()
            .any(|p| p.fact.core_type() != &felix_core::CoreType::Prop)
    {
        return SolveOutcome::Incomplete {
            reason: IncompleteReason::UnsupportedFragment,
            stats: SolveStats::default(),
        };
    }
    if !config.enabled {
        return SolveOutcome::Incomplete {
            reason: IncompleteReason::Disabled,
            stats: SolveStats::default(),
        };
    }

    strategy::run(problem, config)
}

/// Attach a versioned advisory policy to this call and its worker threads.
/// The normal solve path retains ownership of every budget and proof.
#[cfg(feature = "guidance")]
pub fn solve_guided<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    config: &SolverConfig,
    policy: &guidance::Guidance,
) -> SolveOutcome<G> {
    guidance::enter(policy, || solve(problem, config))
}
