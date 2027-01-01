//! Preserve every pending proof obligation, even if a later declaration fails.
//! Diagnostic output is optional unless the user explicitly requested --dump.
use super::*;
use diagnostics::Record;

impl Verification<'_> {
    pub(super) fn require_complete(
        &self,
        index: usize,
        driver: &mut ModuleDriver,
        checked: Result<(), felix_checking::CheckingError>,
    ) -> Result<(), ModuleFailure> {
        let (requests, origins) = driver.drain_emitted_with_origins();
        if checked.is_ok() && requests.is_empty() {
            return Ok(());
        }
        let source = &self.sources[index].path;
        let escapes = driver.local_direct_escapes();
        let mut records = Vec::new();
        let mut problem = match checked {
            Err(error) => {
                records.push(Record::checking(
                    driver,
                    &error,
                    self.opts.output.suggest,
                    |id| {
                        self.sources
                            .get(id as usize)
                            .map(|s| clean_path_string(&s.path))
                    },
                ));
                ModuleFailure::checking(source, driver.last_block_location(), error, escapes)
            }
            Ok(()) => ModuleFailure {
                failure: Failure::Rejected,
                diagnostic: format!(
                    "{}: {} unresolved proof obligations",
                    source.display(),
                    requests.len()
                ),
                escapes,
            },
        };
        self.pending.fetch_add(requests.len(), Ordering::Relaxed);
        let dump = self
            .opts
            .dump_dir
            .as_deref()
            .or(self.opts.optional_dumps.failed.as_deref());
        for (n, (marker, request)) in requests.iter().enumerate() {
            let mut proof = origins.get(n).cloned().flatten().unwrap_or_default();
            if proof.declaration.is_empty() {
                proof.declaration.clone_from(marker);
            }
            use felix_checking::SolverIncompleteReason as R;
            let message = match proof.solver.map(|s| s.reason) {
                Some(R::Saturated) => {
                    format!("no kernel proof for {marker} (internal solver saturated)")
                }
                Some(R::Budget) => {
                    format!("no kernel proof for {marker} (internal solver work budget exhausted)")
                }
                Some(R::ClauseLimit) => {
                    format!("no kernel proof for {marker} (internal solver clause limit reached)")
                }
                Some(R::ReconstructLimit) => {
                    format!("no kernel proof for {marker} (proof reconstruction limit reached)")
                }
                Some(R::Unsupported) => {
                    format!("no kernel proof for {marker} (outside internal solver fragment)")
                }
                Some(R::Disabled) => {
                    format!("no kernel proof for {marker} (internal solver disabled)")
                }
                None => format!("no kernel proof for {marker}"),
            };
            records.push(Record {
                code: "SOLVER_INCOMPLETE",
                phase: "solver",
                message,
                proof,
                request: Some(n),
                prepared: proof_dump::tiers(request).count(),
                ..Default::default()
            });
            if let Some(dir) = dump {
                if let Err(e) = proof_dump::dump_request(dir, index, n, marker, request) {
                    let message = format!("dump for {marker} in {}: {e}", dir.display());
                    if self.opts.dump_dir.is_some() {
                        problem.failure = Failure::Failed;
                        records.push(Record {
                            code: "DUMP_ERROR",
                            phase: "dump",
                            message,
                            request: Some(n),
                            ..Default::default()
                        });
                    } else {
                        diagnostic!("warning: FELIX_DUMP_FAILED_DIR: {message}");
                    }
                }
            }
        }
        *self.diagnostics[index].lock().unwrap() = records;
        Err(problem)
    }
}
