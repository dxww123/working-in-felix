//! Run one serialized native invocation. A projected premise sequence is
//! the entire authorization table for this call. There is no implicit
//! expansion to a second table when this one fails.
use super::*;
pub use felix_solver::workload::Strategy;
use std::{borrow::Cow, collections::BTreeSet};

mod check;
pub use check::{check, ReplayedDependencies, MAX_PROOF_BYTES, MAX_SLOTS, MAX_SPECIMEN_BYTES};
#[cfg(test)]
mod tests;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Config {
    pub strategy: Strategy,
    /// Run the first advised action at the actual deployment cap.
    #[cfg(feature = "guidance")]
    pub deployment: bool,
    #[cfg(feature = "guidance")]
    pub allocation: Option<usize>,
    /// Ordered, distinct, zero-based original premise indices. None means
    /// all premises. An explicitly empty list means no premises.
    pub slots: Option<Vec<usize>>,
    /// Overrides apply to the recorded first-tier policy. In the default
    /// portfolio, an enabled second tier uses the recorded multipliers.
    pub max_work: Option<usize>,
    pub max_clauses: Option<usize>,
    pub max_proof_nodes: Option<usize>,
    pub disable_tier2: bool,
    pub disable_direct: bool,
    pub disable_congruence: bool,
    pub disable_prop_inst: bool,
    pub disable_superposition: bool,
}

#[derive(Debug)]
pub struct Measurement {
    pub policy: SolverConfig,
    pub slots: Vec<usize>,
    pub outcome: Outcome,
    /// Time spent inside the independent kernel replay, excluding search,
    /// dependency inspection, certificate encoding and input decoding.
    pub replay: Duration,
    pub evidence: Option<Evidence>,
}

#[derive(Debug)]
pub struct Evidence {
    /// Ordered solver import assignments in original specimen coordinates.
    /// The proof need not reference every assigned import.
    pub used_premises: Vec<usize>,
    /// Exact proof leaves. Import indices include the specimen's prefix.
    pub dependencies: ProofDependencies,
    /// Sorted original premise slots actually needed, including a single
    /// authorization for each non-logical foundation tag. Equal tags share
    /// authorization. The first in the requested order is the witness.
    pub premise_dependencies: Vec<usize>,
    /// An ordinary, independently replayable DAG certificate. Global IDs
    /// are local to the specimen. This is not a checker admission receipt.
    pub proof: Vec<u8>,
}

impl Config {
    fn policy(&self, mut policy: SolverConfig) -> Result<SolverConfig, String> {
        let budget = &mut policy.budget;
        budget.max_work = self.max_work.unwrap_or(budget.max_work);
        budget.max_clauses = self.max_clauses.unwrap_or(budget.max_clauses);
        budget.max_proof_nodes = self.max_proof_nodes.unwrap_or(budget.max_proof_nodes);
        #[cfg(feature = "guidance")]
        let deployment = self.deployment;
        #[cfg(not(feature = "guidance"))]
        let deployment = false;
        #[cfg(feature = "guidance")]
        if !deployment && self.allocation.is_some() {
            return Err("an allocation requires deployment mode".into());
        }
        if deployment && (self.strategy == Strategy::Default || self.slots.is_some()) {
            return Err("deployment requires a named first action on the full view".into());
        }
        if deployment || self.strategy == Strategy::Default {
            policy.enable_direct &= !self.disable_direct;
            policy.enable_congruence &= !self.disable_congruence;
            policy.enable_prop_inst &= !self.disable_prop_inst;
            policy.enable_superposition &= !self.disable_superposition;
            policy.tier2.enabled &= !self.disable_tier2;
        } else {
            if self.disable_direct
                || self.disable_congruence
                || self.disable_prop_inst
                || self.disable_superposition
            {
                return Err("engine exclusions require the default strategy".into());
            }
            policy.tier2.enabled = false;
            policy.enable_direct = self.strategy == Strategy::Direct;
            policy.enable_congruence = self.strategy == Strategy::Congruence;
            policy.enable_prop_inst = self.strategy == Strategy::PropInst;
            policy.enable_superposition = self.strategy == Strategy::Superposition;
        }
        codec::validate_policy(&policy)?;
        Ok(policy)
    }
}

/// The same checked bijection is used when producing an experiment and
/// when verifying an archived proof independently of the search engine.
struct View<'a> {
    premises: Vec<SolverPremise<'a, GlobalId>>,
    positions: Vec<Option<usize>>,
}

impl<'a> View<'a> {
    fn select(input: &'a NativeProbe, slots: &[usize]) -> Result<Self, String> {
        if slots.len() > input.premise_count() {
            return Err("oversized premise selection".into());
        }
        let mut positions = vec![None; input.premise_count()];
        let mut premises = Vec::with_capacity(slots.len());
        for (index, &slot) in slots.iter().enumerate() {
            if slot >= positions.len() || positions[slot].replace(index).is_some() {
                return Err(format!("invalid or duplicate premise selection {slot}"));
            }
            premises.push(input.premises[slot].borrowed());
        }
        Ok(Self {
            premises,
            positions,
        })
    }
}

fn original_dependencies(
    problem: &SolverProblem<'_, GlobalId>,
    slots: &[usize],
    assigned: &[usize],
    usage: &ProofDependencies,
) -> Result<Vec<usize>, String> {
    let mut needed = BTreeSet::new();
    for ix in &usage.imports {
        let original =
            ix.0.checked_sub(problem.import_base)
                .and_then(|offset| assigned.get(offset))
                .ok_or("import outside experiment assignments")?;
        needed.insert(*original);
    }
    for &tag in &usage.foundations {
        if !crate::certificates::logical_foundation(tag) {
            let original = problem
                .premises
                .iter()
                .position(|premise| premise.source == PremiseSource::Foundation(tag))
                .and_then(|index| slots.get(index))
                .ok_or("missing experiment foundation authorization")?;
            needed.insert(*original);
        }
    }
    Ok(needed.into_iter().collect())
}

pub fn run(data: &[u8], config: &Config) -> Result<Measurement, String> {
    let input = codec::decode(data)?;
    let policy = config.policy(input.policy)?;
    let slots: Cow<'_, [usize]> = match &config.slots {
        Some(slots) => Cow::Borrowed(slots),
        None => Cow::Owned((0..input.premise_count()).collect()),
    };
    let view = View::select(&input, &slots)?;
    let problem = input.problem(&view.premises);
    let ordinary = || felix_solver::workload::run_engine(&problem, &policy, config.strategy);
    #[cfg(feature = "guidance")]
    let result = if config.deployment {
        felix_solver::workload::run_deployment(
            &problem,
            &policy,
            config.strategy,
            config.allocation,
        )?
    } else {
        ordinary()
    };
    #[cfg(not(feature = "guidance"))]
    let result = ordinary();
    let mut replay = Duration::ZERO;
    let mut evidence = None;
    let outcome = input.verify(
        &problem,
        result,
        |solved, imports, dependencies, elapsed| {
            replay = elapsed;
            let used_premises = solved
                .used_premises
                .iter()
                .map(|&index| {
                    slots
                        .get(index)
                        .copied()
                        .ok_or("invalid experiment import assignment")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let premise_dependencies =
                original_dependencies(&problem, &slots, &used_premises, &dependencies)?;
            evidence = Some(Evidence {
                used_premises,
                dependencies,
                premise_dependencies,
                proof: input.proof_bytes(solved, imports)?,
            });
            Ok(())
        },
    )?;
    Ok(Measurement {
        policy,
        slots: slots.into_owned(),
        outcome,
        replay,
        evidence,
    })
}
