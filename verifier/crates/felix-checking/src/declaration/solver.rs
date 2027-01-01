//! Translate the current step's authorized premises for the untrusted solver.
//! Only the kernel's replayed derivation determines which dependencies were used.
use super::*;
use crate::certificates::{admission, Solution};
use felix_solver::{PremiseSource, SolverPremise};

mod sealing;

#[cfg(test)]
#[path = "solver_tests.rs"]
mod tests;

#[derive(Clone, Debug)]
pub(super) enum Origin {
    Imported,
    Foundation(FoundationAxiomTag),
    LogicalSelection(CoreType),
}

#[derive(Clone, Debug)]
pub(super) struct Premise {
    pub(super) name: String,
    pub(super) fact: FrozenCheckedCore<GlobalId>,
    pub(super) origin: Origin,
}

impl Premise {
    pub(super) fn imported((name, fact): (String, FrozenCheckedCore<GlobalId>)) -> Self {
        Self {
            name,
            fact,
            origin: Origin::Imported,
        }
    }

    pub(super) fn foundation(ctx: &CheckedFoundation, tag: FoundationAxiomTag) -> Self {
        Self {
            name: crate::tptp::aux_foundation_name(tag),
            fact: ctx.axiom_frozen(tag).eliminate_void(),
            origin: Origin::Foundation(tag),
        }
    }

    pub(super) fn selection(index: usize, ty: CoreType) -> Self {
        Self {
            name: crate::tptp::aux_selection_name(index),
            fact: felix_core::logical_selection_witness(ty.clone()).eliminate_void(),
            origin: Origin::LogicalSelection(ty),
        }
    }

    pub(super) fn into_diagnostic(self) -> (String, FrozenCheckedCore<GlobalId>) {
        (self.name, self.fact)
    }

    fn as_solver_premise(&self) -> SolverPremise<'_, GlobalId> {
        SolverPremise {
            name: &self.name,
            fact: &self.fact,
            source: match self.origin {
                Origin::Foundation(tag) => PremiseSource::Foundation(tag),
                Origin::Imported | Origin::LogicalSelection(_) => PremiseSource::Imported,
            },
        }
    }

    fn authorized_import(&self) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
        match &self.origin {
            Origin::Imported => Ok(self.fact.clone()),
            Origin::Foundation(_) => Err(invalid("foundation fact supplied as an import")),
            Origin::LogicalSelection(ty) => {
                // This is the same trusted core principle used by ReplacePred.
                // Reconstruct it locally. A solver-supplied term cannot authorize it.
                let witness = felix_core::logical_selection_witness(ty.clone()).eliminate_void();
                if witness != self.fact {
                    return Err(invalid("logical selection witness mismatch"));
                }
                Ok(witness)
            }
        }
    }
}

fn invalid(detail: &str) -> CheckingError {
    CheckingError::KernelReplayFailed(format!("solver proof: {detail}"))
}

/// A kernel-referenced premise. Sealing closes over the original proof
/// dependencies, so its fresh import must not inherit any original slot ID.
#[derive(Debug)]
pub(super) struct UsedPremise<'p> {
    pub(super) slot: Option<felix_kernel::ImportIx>,
    pub(super) premise: &'p Premise,
}

type SolverResult<'p> = Option<(BuiltProof<GlobalId>, &'static str, Vec<UsedPremise<'p>>)>;

#[derive(Clone, Copy)]
pub(super) enum Attempt<'a> {
    CachedOnly,
    Search(&'a str),
}

impl ModuleDriver {
    pub(super) fn try_discharge_with_internal_solver<'p>(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        premises: &'p [Premise],
        direct_count: usize,
        auto_imports: &mut Vec<FrozenCheckedCore<GlobalId>>,
        attempt: Attempt<'_>,
    ) -> Result<SolverResult<'p>, CheckingError> {
        if !self.internal_solver.config.enabled {
            if matches!(attempt, Attempt::Search(_)) {
                self.proof_trace.last_solver_incomplete = SolverIncompleteDetail::from_incomplete(
                    felix_solver::IncompleteReason::Disabled,
                    felix_solver::SolveStats::default(),
                    premises.len(),
                );
            }
            return Ok(None);
        }
        let solver_premises: Vec<_> = premises.iter().map(Premise::as_solver_premise).collect();
        let problem = felix_solver::SolverProblem {
            ctx,
            goal,
            premises: &solver_premises,
            task_mode: if self.in_contradiction_scope {
                felix_solver::SolverTaskMode::Contradiction
            } else {
                felix_solver::SolverTaskMode::Theorem
            },
            import_base: auto_imports.len(),
        };
        let outcome = match attempt {
            Attempt::CachedOnly => match self.certificates.replay_next(&problem, auto_imports) {
                Some(solution) => Ok(solution),
                None => return Ok(None),
            },
            Attempt::Search(_) => {
                self.certificates
                    .solve(&problem, &self.internal_solver, auto_imports, direct_count)
            }
        };
        #[cfg(feature = "workload")]
        let observe = |driver: &mut Self,
                       imports: &[FrozenCheckedCore<GlobalId>],
                       solution: Option<&felix_solver::SolvedProof<GlobalId>>,
                       admission,
                       admitted: Option<&BuiltProof<GlobalId>>| {
            if let Attempt::Search(marker) = attempt {
                if crate::workload::enabled(&driver.internal_solver) {
                    driver
                        .certificates
                        .survey
                        .record(crate::workload::Observation {
                            closure: &driver.closure,
                            marker,
                            location: driver.last_block_location.as_ref(),
                            problem: &problem,
                            direct: direct_count,
                            config: &driver.internal_solver.config,
                            imports,
                            origins: premises
                                .iter()
                                .map(|p| match p.origin {
                                    Origin::Imported => b'i',
                                    Origin::Foundation(_) => b'f',
                                    Origin::LogicalSelection(_) => b's',
                                })
                                .collect(),
                            solution,
                            admission,
                            admitted,
                        });
                }
            }
        };
        match outcome {
            Err((reason, stats)) => {
                #[cfg(feature = "workload")]
                observe(self, auto_imports, None, std::time::Duration::ZERO, None);
                if reason.is_rejected() {
                    self.internal_solver_telemetry
                        .record_incomplete(reason, stats);
                    return Err(invalid(reason.as_str()));
                }
                let Attempt::Search(marker) = attempt else {
                    return Ok(None);
                };
                if let Some(dir) = self.native_dump_dir.as_deref() {
                    crate::native_probe::dump_failed(
                        crate::native_probe::Destination {
                            dir,
                            marker,
                            location: self.last_block_location.as_ref(),
                        },
                        &problem,
                        direct_count,
                        auto_imports,
                        &self.internal_solver,
                        reason,
                    );
                }
                self.internal_solver_telemetry
                    .record_incomplete(reason, stats);
                self.proof_trace.last_solver_incomplete =
                    SolverIncompleteDetail::from_incomplete(reason, stats, premises.len());
                Ok(None)
            }
            Ok(solution) => {
                self.proof_trace.last_solver_incomplete = None;
                let solved = solution.solved();
                let (engine, stats) = (solved.engine, solved.stats);
                #[cfg(feature = "workload")]
                let start = std::time::Instant::now();
                let admission =
                    self.admit_solver_proof(ctx, goal, premises, auto_imports, &solution);
                #[cfg(feature = "workload")]
                observe(
                    self,
                    auto_imports,
                    Some(solved),
                    start.elapsed(),
                    admission.as_ref().ok().map(|(built, _)| built),
                );
                let (built, used) = admission?;
                crate::proof_archive::local::record_solver_route();
                self.certificates.record_admitted(
                    &problem,
                    &auto_imports[..problem.import_base],
                    &solution,
                );
                self.internal_solver_telemetry.record_proved(engine, stats);
                Ok(Some((built, engine, used)))
            }
        }
    }

    fn admit_solver_proof<'p>(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        premises: &'p [Premise],
        auto_imports: &mut Vec<FrozenCheckedCore<GlobalId>>,
        solution: &Solution<'_>,
    ) -> Result<(BuiltProof<GlobalId>, Vec<UsedPremise<'p>>), CheckingError> {
        let solved = solution.solved();
        let base = auto_imports.len();
        admission::validate_slots(base, premises.len(), &solved.used_premises, |i| {
            premises[i].as_solver_premise().source
        })
        .map_err(invalid)?;
        let imported = solved
            .used_premises
            .iter()
            .map(|&i| premises[i].authorized_import())
            .collect::<Result<Vec<_>, _>>()?;
        let fresh;
        let usage = match solution {
            Solution::Fresh(_) => {
                fresh = felix_kernel::certificate::inspect_dependencies(solved.proof.derivation())
                    .map_err(|_| invalid("proof inspection budget"))?;
                &fresh
            }
            Solution::Replayed(receipt) => receipt.usage(),
        };
        admission::validate_dependencies(
            usage,
            base,
            base + imported.len(),
            premises.iter().map(|p| p.as_solver_premise().source),
        )
        .map_err(invalid)?;
        auto_imports.extend(imported);
        let result = (|| {
            // Both paths require kernel replay. A cache hit carries the result
            // of that replay and borrows precisely this obligation's inputs.
            match solution {
                Solution::Fresh(_) => {
                    replay::scoped_solver(ctx, auto_imports, &solved.proof, goal)?
                }
                Solution::Replayed(receipt) => {
                    if !receipt.matches(ctx, goal, base, |i| premises.get(i).map(|p| &p.fact)) {
                        return Err(invalid("replay receipt from a different obligation"));
                    }
                    replay::check_statement(ctx, solved.proof.statement(), goal)?;
                }
            }
            let sealed =
                self.try_seal_internal_solver_proof(ctx, goal, usage, auto_imports, base)?;
            // Keep the inspected slot and its actual source together. This
            // also avoids traversing the proof again for provenance.
            let mut dependencies = Vec::with_capacity(usage.imports.len());
            for &ix in &usage.imports {
                let premise = &premises[solved.used_premises[ix.0 - base]];
                dependencies.push(UsedPremise {
                    slot: sealed.is_none().then_some(ix),
                    premise,
                });
                if matches!(premise.origin, Origin::Imported) {
                    self.note_premise_used(&premise.name, &premise.fact);
                }
            }
            Ok((sealed.unwrap_or_else(|| solved.proof.clone()), dependencies))
        })();
        if result.is_err() {
            auto_imports.truncate(base);
        }
        result
    }
}
