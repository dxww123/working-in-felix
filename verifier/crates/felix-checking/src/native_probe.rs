//! Isolated, diagnostic-only reproductions of native solver calls.
//! Files are written only on explicit opt-in. No verifier reads these files,
//! and a probe run cannot install facts or emit a trusted module artifact.

use std::{
    fs::{self, File},
    io::{Read, Write},
    path::Path,
    time::{Duration, Instant},
};

use crate::GlobalId;
use felix_core::{DecoderLimits, FrozenCheckedCore, ScopedCheckedCore};
use felix_kernel::{certificate::ProofDependencies, replay_derivation, ProofContext};
use felix_solver::{
    IncompleteReason, PremiseSource, SolveOutcome, SolveStats, SolverConfig, SolverPremise,
    SolverProblem, SolverTaskMode,
};
use felix_store::ContentHash;

pub(crate) mod codec;
#[cfg(feature = "workload")]
pub mod experiment;
#[cfg(test)]
mod tests;

const LIMITS: DecoderLimits = DecoderLimits {
    maximum_depth: 2048,
    ..DecoderLimits::standard()
};
const FILE_LIMIT: u64 = 32 << 20;

#[derive(Debug)]
struct Premise {
    name: String,
    source: PremiseSource,
    fact: FrozenCheckedCore<GlobalId>,
}

impl Premise {
    fn borrowed(&self) -> SolverPremise<'_, GlobalId> {
        SolverPremise {
            name: &self.name,
            source: self.source,
            fact: &self.fact,
        }
    }
}

/// All references are local to this experiment, including its global typing.
#[derive(Debug)]
pub struct NativeProbe {
    pub marker: String,
    pub location: String,
    pub reason: String,
    pub policy: SolverConfig,
    pub direct_count: usize,
    ctx: ProofContext<GlobalId>,
    goal: ScopedCheckedCore<GlobalId>,
    prefix: Vec<FrozenCheckedCore<GlobalId>>,
    premises: Vec<Premise>,
    mode: SolverTaskMode,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Selection {
    Original,
    Direct,
    Full,
}

#[derive(Debug)]
pub enum Outcome {
    Incomplete {
        reason: IncompleteReason,
        stats: SolveStats,
    },
    Replayed {
        engine: &'static str,
        stats: SolveStats,
        nodes: usize,
        dependencies: usize,
    },
}

impl NativeProbe {
    pub fn read(path: &Path) -> Result<Self, String> {
        let file = File::open(path).map_err(|e| e.to_string())?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if !metadata.is_file() || metadata.len() > FILE_LIMIT {
            return Err("invalid native specimen size".into());
        }
        let mut data = Vec::new();
        file.take(FILE_LIMIT + 1)
            .read_to_end(&mut data)
            .map_err(|e| e.to_string())?;
        codec::decode(&data)
    }

    pub fn premise_count(&self) -> usize {
        self.premises.len()
    }
    pub fn import_base(&self) -> usize {
        self.prefix.len()
    }
    pub fn hypothesis_count(&self) -> usize {
        self.ctx.hypotheses().len()
    }
    pub fn binder_count(&self) -> usize {
        self.ctx.types().len()
    }
    pub fn mode(&self) -> SolverTaskMode {
        self.mode
    }

    /// Repeat the checker’s direct-then-expanded search, or isolate one pass.
    pub fn run(&self, selection: Selection, policy: SolverConfig) -> Result<Outcome, String> {
        self.evaluate(selection, policy, |_, _, _, _| Ok(()))
    }

    fn problem<'a>(
        &'a self,
        premises: &'a [SolverPremise<'a, GlobalId>],
    ) -> SolverProblem<'a, GlobalId> {
        SolverProblem {
            ctx: &self.ctx,
            goal: &self.goal,
            task_mode: self.mode,
            premises,
            import_base: self.prefix.len(),
        }
    }

    fn evaluate(
        &self,
        selection: Selection,
        policy: SolverConfig,
        observe: impl FnOnce(
            &felix_solver::SolvedProof<GlobalId>,
            Vec<FrozenCheckedCore<GlobalId>>,
            ProofDependencies,
            Duration,
        ) -> Result<(), String>,
    ) -> Result<Outcome, String> {
        let premises: Vec<_> = self.premises.iter().map(Premise::borrowed).collect();
        let selected_count = if selection == Selection::Full {
            premises.len()
        } else {
            self.direct_count
        };
        if selected_count > premises.len() {
            return Err("invalid direct count".into());
        }
        let mut problem = self.problem(&premises[..selected_count]);
        let mut outcome = felix_solver::solve(&problem, &policy);
        if selection == Selection::Original && selected_count < premises.len() {
            outcome = crate::certificates::retry_incomplete(outcome, || {
                problem.premises = &premises;
                felix_solver::solve(&problem, &policy)
            });
        }
        self.verify(&problem, outcome, observe)
    }

    /// Admission is relative to the actual search view. Do not authorize
    /// additional foundation facts from the original, unfiltered table.
    fn verify(
        &self,
        problem: &SolverProblem<'_, GlobalId>,
        outcome: SolveOutcome<GlobalId>,
        observe: impl FnOnce(
            &felix_solver::SolvedProof<GlobalId>,
            Vec<FrozenCheckedCore<GlobalId>>,
            ProofDependencies,
            Duration,
        ) -> Result<(), String>,
    ) -> Result<Outcome, String> {
        let solved = match outcome {
            SolveOutcome::Incomplete { reason, stats } => {
                if reason.is_rejected() {
                    return Err(format!("solver rejected a proof: {reason:?}"));
                }
                return Ok(Outcome::Incomplete { reason, stats });
            }
            SolveOutcome::Proved(proof) => proof,
        };
        let imports =
            crate::certificates::current_imports(problem, &self.prefix, &solved.used_premises)
                .ok_or("solver emitted invalid import slots")?;
        let proof = solved.proof.derivation();
        let usage = felix_kernel::certificate::inspect_dependencies(proof)
            .map_err(|_| "proof inspection budget")?;
        crate::certificates::admission::validate_dependencies(
            &usage,
            self.prefix.len(),
            imports.len(),
            problem.premises.iter().map(|p| p.source),
        )?;
        let start = Instant::now();
        let actual = replay_derivation(
            self.ctx.foundation(),
            self.ctx.global_typing(),
            &imports,
            self.ctx.types(),
            self.ctx.hypotheses(),
            proof,
        )
        .map_err(|e| format!("kernel replay failed: {e:?}"))?;
        let replay = start.elapsed();
        if actual != self.goal || solved.proof.statement() != &self.goal {
            return Err("solver goal mismatch".into());
        }
        let outcome = Outcome::Replayed {
            engine: solved.engine,
            stats: solved.stats,
            nodes: usage.nodes,
            dependencies: usage.imports.len(),
        };
        observe(&solved, imports, usage, replay)?;
        Ok(outcome)
    }

    #[cfg(feature = "workload")]
    fn proof_bytes(
        &self,
        solved: &felix_solver::SolvedProof<GlobalId>,
        imports: Vec<FrozenCheckedCore<GlobalId>>,
    ) -> Result<Vec<u8>, String> {
        use felix_kernel::certificate::{self, ProofRecord};
        let record = ProofRecord {
            imports,
            derivation: solved.proof.derivation().clone(),
            context: self.ctx.types().clone(),
            hypotheses: self.ctx.hypotheses().to_vec(),
            goal: self.goal.clone(),
        };
        certificate::encode(&[record], |g| Some(g.0.to_le_bytes().to_vec()), LIMITS)
            .map_err(|e| e.to_string())
    }
}

/// Reproduce exactly one recorded call (even a failed first attempt).
/// Return only measurements and a commitment to its replayed derivation.
#[cfg(feature = "workload")]
pub fn measure(data: &[u8]) -> Result<(Outcome, Option<ContentHash>), String> {
    let input = codec::decode(data)?;
    let mut digest = None;
    let outcome = input.evaluate(Selection::Full, input.policy, |solved, imports, _, _| {
        let bytes = input.proof_bytes(solved, imports)?;
        digest = Some(ContentHash::sha256(&bytes));
        Ok(())
    })?;
    Ok((outcome, digest))
}

pub(crate) struct Destination<'a> {
    pub dir: &'a Path,
    pub marker: &'a str,
    pub location: Option<&'a felix_syntax::Location>,
}

pub(crate) fn dump_failed(
    Destination {
        dir,
        marker,
        location,
    }: Destination<'_>,
    problem: &SolverProblem<'_, GlobalId>,
    direct_count: usize,
    prefix: &[FrozenCheckedCore<GlobalId>],
    policy: &crate::VerificationPolicy,
    reason: IncompleteReason,
) {
    let result = (|| -> Result<(), String> {
        #[cfg(feature = "guidance")]
        if policy.guidance().is_some() {
            return Err("native probe format cannot represent a guided search".into());
        }
        let location = location.map(ToString::to_string).unwrap_or_default();
        let data = codec::encode(
            marker,
            &location,
            problem,
            direct_count,
            prefix,
            &policy.config,
            reason.as_str(),
        )?;
        let slug: String = marker
            .chars()
            .take(48)
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        let hash = ContentHash::sha256(&data).to_hex();
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let path = dir.join(format!("probe_{slug}_{hash}.native"));
        let mut file = match File::create_new(path) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => return Ok(()),
            Err(error) => return Err(error.to_string()),
        };
        file.write_all(&data).map_err(|e| e.to_string())
    })();
    if let Err(error) = result {
        let _ = writeln!(
            std::io::stderr(),
            "native diagnostic export failed for {marker:?}: {error:?}"
        );
    }
}
