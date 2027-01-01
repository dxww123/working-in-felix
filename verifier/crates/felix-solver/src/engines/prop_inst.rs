//! Phase 2 engine: Propositional natural deduction, unit propagation, and
//! bounded first-order quantifier instantiation (pattern/trigger matching).
//!
//! Capabilities:
//! - Goal decomposition: `Truth`, `∧`, `→`, `¬`, `∀`, `=_Prop` (via PropositionalExtensionality),
//!   `∨` (left/right + classical by-contradiction), `∃` (ground witness search).
//! - Lazy forward saturation inside each branch:
//!   - Conjunction splitting, double negation elimination, classical De Morgan
//!     (`¬(A ∨ B)`, `¬(A → B)`, `¬(A ∧ B)` + one side),
//!   - Unit propagation: Modus Ponens, Modus Tollens, Disjunctive Syllogism,
//!     biconditional (`=_Prop`) forward/backward propagation.
//! - Bounded quantifier instantiation (at most `MAX_INST_WAVES` per branch):
//!   - Pattern matching universal antecedents/biconditionals against known facts,
//!   - Backward trigger matching universal conclusions/biconditionals against the goal,
//!   - E-matching universal equalities against ground subterms,
//!   - Bounded small-domain instantiation for 1-variable local universals.
//! - Existential elimination (`∃` hypotheses) and bounded disjunction case splitting (`∨`).
//! - Uses `congruence::solve_with_lazy_extras` at leaves with equality facts.
//! - Every proof is reconstructed lazily on winning branches through `ProofReconstructor`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

use crate::engines::congruence;
use crate::engines::{BudgetTracker, EngineResult};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use crate::{IncompleteReason, SolverPremise, SolverProblem};

pub(super) mod backchain;
mod bounds;
mod definitions;
#[cfg(test)]
mod finite_tests;
mod instantiation;
mod matching;
mod nd;
mod orbit;
mod pool;
pub(super) mod projection;
mod reassociate;
mod saturation;
#[cfg(test)]
mod test_support;

use instantiation::collect_ground_terms;
use matching::{contains_bound_below, prop_term_size_bounded, strip_foralls, unshift_canonical};
pub(crate) use matching::{instantiate_many, match_pattern};
use pool::{FactOrigin, FactPool};

pub const ENGINE_NAME: &str = "prop_inst";

const MAX_ND_DEPTH: usize = 12;
const MAX_SPLITS: usize = 3;
const MAX_BWD_STEPS: usize = 3;
const MAX_POOL_FACTS: usize = 256;
const MAX_GROUND_TERMS: usize = 48;
const MAX_INST_WAVES: usize = 2;
const MAX_INSTS_PER_WAVE: usize = 48;

pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    type Attempt<G> = fn(
        &SolverProblem<'_, G>,
        &mut BudgetTracker,
        &mut ProofReconstructor<'_, G>,
        &mut usize,
    ) -> Option<BuiltProof<G>>;
    let focused: &[Attempt<G>] = match problem.goal.term() {
        CanonicalTerm::Exists(..) => &[
            projection::via_witness_alias,
            bounds::try_prove,
            definitions::try_prove,
            projection::try_prove,
        ],
        CanonicalTerm::Eq(CoreType::Set, ..) => &[
            projection::mapped_product::try_prove,
            orbit::try_prove,
            reassociate::try_prove,
        ],
        CanonicalTerm::Eq(CoreType::Prop, ..) => &[
            reassociate::transport::try_prove,
            projection::lifting::try_prove,
        ],
        _ => &[backchain::try_prove, projection::try_prove],
    };
    let common: [Attempt<G>; 3] = [
        projection::via_operands,
        reassociate::factor::conjunction,
        nd::prove,
    ];
    let previous = budget.generated;
    let mut work_used = 0;
    let mut rejection = budget.rejection().or_else(|| reconstructor.rejection());
    for attempt in focused.iter().chain(&common) {
        if rejection.is_some() {
            break;
        }
        let mark = reconstructor.checkpoint();
        let proof = attempt(problem, budget, reconstructor, &mut work_used);
        // Rejection from any branch, even a cloned reconstructor, takes
        // precedence over a candidate proof or an ordinary search miss.
        rejection = budget.rejection().or_else(|| reconstructor.rejection());
        if rejection.is_none() {
            if let Some(proof) = proof {
                return EngineResult::Proved {
                    proof,
                    work_used,
                    clauses_generated: budget.generated - previous,
                };
            }
        }
        reconstructor.rollback(mark);
    }
    let reason = match rejection {
        Some(IncompleteReason::Rejected(why)) => budget.reject(why),
        _ if budget.remaining_work() == 0 => IncompleteReason::BudgetExhausted,
        _ => IncompleteReason::Saturated,
    };
    EngineResult::Incomplete {
        reason,
        work_used,
        clauses_generated: budget.generated - previous,
    }
}
