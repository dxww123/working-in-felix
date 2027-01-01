//! Opt-in observations of real search calls. No verifier consumes this file.
//! Records are length-prefixed fields so names, source paths, native specimens
//! and TPTP text can be kept verbatim in one append-only stream.
use crate::{GlobalId, ObjectClosure, VerificationPolicy};
use felix_core::{CanonicalTerm, DecoderLimits, FrozenCheckedCore};
use felix_kernel::certificate::{self, ProofRecord};
use felix_provers::VampireTaskMode;
use felix_solver::{SolveOutcome, SolvedProof, SolverConfig, SolverProblem, SolverTaskMode};
use felix_syntax::{Location, Marker};
use std::cell::Cell;
use std::fs::File;
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Duration;

static OUTPUT: OnceLock<Option<Mutex<File>>> = OnceLock::new();
static NEXT: AtomicU64 = AtomicU64::new(1);
thread_local! {
    static CURRENT: Cell<u64> = const { Cell::new(0) };
}

fn error(detail: impl std::fmt::Display) {
    let _ = writeln!(std::io::stderr(), "FELIX_WORKLOAD_ERROR: {detail}");
}

/// FLXWRK01 has no model identity. Never open its sink or append even a
/// partial module for a guided policy. The warning belongs to the recorder
/// only and cannot change the verification result or the chosen solver.
pub(crate) fn enabled(_policy: &VerificationPolicy) -> bool {
    #[cfg(feature = "guidance")]
    if _policy.guidance().is_some() {
        static WARNING: std::sync::Once = std::sync::Once::new();
        WARNING.call_once(|| {
            if std::env::var_os("FELIX_WORKLOAD_FILE").is_some_and(|s| !s.is_empty()) {
                error("FLXWRK01 cannot record guided searches, guided modules excluded");
            }
        });
        return false;
    }
    OUTPUT
        .get_or_init(|| {
            let path = std::env::var_os("FELIX_WORKLOAD_FILE").filter(|s| !s.is_empty())?;
            let mut file = File::create_new(path).map_err(error).ok()?;
            file.write_all(b"FLXWRK01").map_err(error).ok()?;
            Some(Mutex::new(file))
        })
        .is_some()
}

#[derive(Default)]
struct Frame(Vec<u8>);

impl Frame {
    fn field(&mut self, value: impl AsRef<[u8]>) {
        let bytes = value.as_ref();
        self.0
            .extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        self.0.extend_from_slice(bytes);
    }

    fn submit(self) {
        let Some(Some(output)) = OUTPUT.get() else {
            return;
        };
        let Ok(mut file) = output.lock() else {
            return error("lost observation lock");
        };
        if let Err(e) = file
            .write_all(&(self.0.len() as u64).to_le_bytes())
            .and_then(|()| file.write_all(&self.0))
        {
            error(e);
        }
    }
}

fn location(loc: Option<&Location>) -> String {
    loc.map(ToString::to_string).unwrap_or_default()
}

/// A scoped identifier distinguishes repeated steps at the same block and
/// preserves nested discharge, even when an alternative exits early.
pub(crate) struct Step {
    parent: u64,
    frame: Frame,
    path: &'static str,
    preparation: Duration,
}

impl Step {
    pub(crate) fn begin(
        policy: &VerificationPolicy,
        module: u32,
        marker: &str,
        loc: Option<&Location>,
        origin: &str,
        refs: Option<&[Marker]>,
        anchor: impl FnOnce() -> crate::ProofDiagnostic,
    ) -> Self {
        let mut frame = Frame::default();
        let mut parent = 0;
        if enabled(policy) {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            parent = CURRENT.replace(id);
            frame.field(format!(
                "located {id} {parent} {module} {}",
                u8::from(refs.is_some())
            ));
            frame.field(marker);
            frame.field(location(loc));
            frame.field(origin);
            let step = anchor();
            frame.field(location(step.location.as_ref()));
            frame.field(step.step_path.join("/"));
            frame.field(step.subgoal.to_string());
            for reference in refs.unwrap_or_default() {
                frame.field(&reference.0);
            }
        }
        Self {
            parent,
            frame,
            path: "unresolved",
            preparation: Duration::ZERO,
        }
    }

    pub(crate) fn path(&mut self, path: &'static str) {
        self.path = path;
    }

    pub(crate) fn charge(&mut self, time: Duration) {
        self.preparation += time;
    }
}

impl Drop for Step {
    fn drop(&mut self) {
        if !self.frame.0.is_empty() {
            CURRENT.set(self.parent);
            self.frame
                .field(format!("{} {}", self.path, self.preparation.as_nanos()));
            std::mem::take(&mut self.frame).submit();
        }
    }
}

#[derive(Debug, Clone)]
struct Call {
    size: usize,
    result: &'static str,
    stats: felix_solver::SolveStats,
    trace: felix_solver::workload::Trace,
}

/// Lives with the module's proof journal. Cloning or rolling back that journal
/// also rolls back its selected records, without erasing costs already incurred.
#[derive(Default, Clone, Debug)]
pub(crate) struct Survey {
    pending: Vec<Call>,
    retained: Vec<u64>,
}

pub(crate) struct Observation<'a> {
    pub closure: &'a ObjectClosure,
    pub marker: &'a str,
    pub location: Option<&'a Location>,
    pub problem: &'a SolverProblem<'a, GlobalId>,
    pub direct: usize,
    pub config: &'a SolverConfig,
    pub imports: &'a [FrozenCheckedCore<GlobalId>],
    pub origins: Vec<u8>,
    pub solution: Option<&'a SolvedProof<GlobalId>>,
    pub admission: Duration,
    pub admitted: Option<&'a felix_kernel::BuiltProof<GlobalId>>,
}

impl Survey {
    pub(crate) fn search(
        &mut self,
        size: usize,
        search: impl FnOnce() -> SolveOutcome<GlobalId>,
    ) -> SolveOutcome<GlobalId> {
        let (outcome, trace) = felix_solver::workload::observe(search);
        let (result, stats) = match &outcome {
            SolveOutcome::Proved(p) => (p.engine, p.stats),
            SolveOutcome::Incomplete { reason, stats } => (reason.as_str(), *stats),
        };
        self.pending.push(Call {
            size,
            result,
            stats,
            trace,
        });
        outcome
    }

    pub(crate) fn record(&mut self, observation: Observation<'_>) {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let calls = std::mem::take(&mut self.pending);
        if observation.admitted.is_some() && !calls.is_empty() {
            self.retained.push(id);
        }
        let count = calls.len();
        for (ordinal, call) in calls.into_iter().enumerate() {
            if let Err(e) = observation.write_call(id, ordinal, ordinal + 1 == count, call) {
                error(format_args!("obligation {id}/{ordinal}: {e}"));
            }
        }
    }

    pub(crate) fn finish(&self, loc: Option<&Location>, policy: &VerificationPolicy) {
        if !enabled(policy) {
            return;
        }
        if !self.pending.is_empty() {
            error("unsettled calls");
        }
        let mut frame = Frame::default();
        frame.field("module");
        frame.field(location(loc));
        frame.field(
            self.retained
                .iter()
                .flat_map(|i| i.to_le_bytes())
                .collect::<Vec<_>>(),
        );
        frame.submit();
    }
}

impl Observation<'_> {
    fn write_call(&self, id: u64, ordinal: usize, last: bool, call: Call) -> Result<(), String> {
        let problem = SolverProblem {
            premises: &self.problem.premises[..call.size],
            ..*self.problem
        };
        let mut frame = Frame::default();
        let stats = call.stats;
        let success = self.solution.filter(|_| self.admitted.is_some() && last);
        let admission = if success.is_some() {
            self.admission.as_nanos()
        } else {
            0
        };
        frame.field(format!(
            "call {id} {ordinal} {} {} {} {} {} {} {} {admission} {}",
            CURRENT.get(),
            call.result,
            stats.work_used,
            stats.clauses_generated,
            stats.proof_nodes,
            stats.elapsed.as_nanos(),
            u8::from(success.is_some()),
            self.problem.premises.len()
        ));
        frame.field(&self.origins[..call.size]);
        let profile = &call.trace;
        let mut trace = format!(
            "superposition_profile {} {} {} {} {}\n",
            profile.queue_peak,
            profile.clausify.as_nanos(),
            profile.reconstruct.as_nanos(),
            profile.candidates,
            profile.reconstruction_failures,
        );
        if let Some(built) = self.admitted.filter(|_| last) {
            // Count the exact proof returned to the caller after optional
            // sealing. Inspect only after admission and outside its timer.
            let used = certificate::inspect_dependencies(built.derivation())
                .map_err(|error| error.to_string())?;
            trace.push_str(&format!("admission_profile {}\n", used.nodes));
        }
        trace.extend(profile.passes.iter().map(|p| {
            format!(
                "{} {} {} {} {} {} {}\n",
                p.engine,
                p.result,
                p.remaining_before,
                p.remaining_after,
                p.reported,
                p.clauses,
                p.elapsed.as_nanos()
            )
        }));
        frame.field(trace);
        frame.field(crate::native_probe::codec::encode(
            self.marker,
            &location(self.location),
            &problem,
            self.direct,
            &self.imports[..problem.import_base],
            self.config,
            call.result,
        )?);
        if let Some(solved) = success {
            frame.field(
                solved
                    .used_premises
                    .iter()
                    .flat_map(|i| (*i as u64).to_le_bytes())
                    .collect::<Vec<_>>(),
            );
            // Admission can compress a replayed derivation to a single closed
            // lemma. Its slot is not an import of the original derivation.
            let imports = crate::certificates::current_imports(
                &problem,
                &self.imports[..problem.import_base],
                &solved.used_premises,
            )
            .ok_or("mismatched diagnostic import table")?;
            let record = ProofRecord {
                imports,
                derivation: solved.proof.derivation().clone(),
                context: problem.ctx.types().clone(),
                hypotheses: problem.ctx.hypotheses().to_vec(),
                goal: problem.goal.clone(),
            };
            let limits = DecoderLimits {
                maximum_depth: 2048,
                ..DecoderLimits::standard()
            };
            frame.field(
                certificate::encode(&[record], |g| Some(g.0.to_le_bytes().to_vec()), limits)
                    .map_err(|e| e.to_string())?,
            );
        } else {
            frame.field([]);
            frame.field([]);
        }
        self.project(&problem, &mut frame);
        frame.submit();
        Ok(())
    }

    fn project(&self, problem: &SolverProblem<'_, GlobalId>, frame: &mut Frame) {
        let mut binders = problem.ctx.types().to_vec();
        binders.reverse();
        let locals = problem.ctx.hypotheses().iter().collect::<Vec<_>>();
        let premises = problem
            .premises
            .iter()
            .map(|p| (p.name.to_owned(), p.fact.clone()))
            .collect::<Vec<_>>();
        let mode = if matches!(problem.task_mode, SolverTaskMode::Contradiction)
            || matches!(problem.goal.term(), CanonicalTerm::Falsum)
        {
            VampireTaskMode::Contradiction
        } else {
            VampireTaskMode::Theorem
        };
        // Use precisely the native premise table. Do not enqueue diagnostics,
        // introduce pending assumptions, or grant extra extensionality.
        let request = match crate::tptp::try_emit_scoped_tptp_problem_with_options(
            self.closure,
            &binders,
            &locals,
            &premises,
            problem.goal,
            mode,
            false,
        ) {
            Ok(r) => r,
            Err(reason) => {
                frame.field("unavailable");
                frame.field(reason);
                return;
            }
        };
        let mut current = Some(&request);
        while let Some(tier) = current {
            frame.field(format!("{:?} {:?}", tier.dialect, tier.mode));
            frame.field(&tier.problem_text);
            current = tier.fallback.as_deref();
        }
    }
}
