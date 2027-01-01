//! Fold every module outcome before deciding authority and the exit code.
//! The same reporting path is used for fresh checks and both cache layers.
use super::*;
type Outcome = ModuleOutcome<CheckedModule, ModuleFailure>;
#[derive(Default)]
struct Totals {
    errors: usize,
    failure: Option<Failure>,
    facts: usize,
    escapes: Vec<(EscapeKind, Location)>,
    obligations: usize,
    completed: usize,
}

impl Verification<'_> {
    fn account(&self, results: &[Outcome], report: &mut diagnostics::Report) -> Totals {
        self.report_evidence(results, report);
        report.export_reads = self.disk.metrics.export_reads.load(Ordering::Relaxed);
        let mut counts = Totals::default();
        for (owner, result) in results.iter().enumerate() {
            match result {
                ModuleOutcome::Complete(module) => {
                    counts.completed += 1;
                    counts.facts += module.artifact.local_fact_count();
                    report.module_hits += u64::from(module.disk_hit);
                    counts.obligations += module.obligations;
                    counts.escapes.extend(module.artifact.direct_escapes());
                }
                ModuleOutcome::Failed(error) => {
                    counts.errors += 1;
                    error.failure.accumulate(&mut counts.failure);
                    counts.escapes.extend(error.escapes.iter().cloned());
                    let mut records = self.diagnostics[owner].lock().unwrap();
                    if self.evidence[owner].lock().unwrap().read_failure {
                        report.store_error(owner, false, error.diagnostic.clone());
                    } else if records.is_empty() {
                        report.error("MODULE_ERROR", "module", error.diagnostic.clone());
                    } else {
                        for record in records.drain(..) {
                            report.emit(owner, record);
                        }
                    }
                }
                ModuleOutcome::Blocked { dependency } => {
                    counts.errors += 1;
                    report.blocked += 1;
                    if report.blocked <= 3 || self.opts.output.full {
                        diagnostic!(
                            "{}: skipped after failed import {}",
                            clean_path_string(&self.sources[owner].path),
                            clean_path_string(&self.sources[*dependency].path)
                        );
                    }
                }
                ModuleOutcome::Cancelled => {
                    counts.errors += 1;
                }
                ModuleOutcome::Panicked => {
                    counts.errors += 1;
                    counts.failure = Some(Failure::Failed);
                    report.error(
                        "WORKER_PANIC",
                        "module",
                        format!(
                            "{}: checker worker panicked",
                            self.sources[owner].path.display()
                        ),
                    );
                }
            }
        }

        counts
    }
    pub(super) fn finish(
        &self,
        results: &[Outcome],
        report: &mut diagnostics::Report,
        scan_dur: Duration,
        parse_dur: Duration,
        check_dur: Duration,
        run_start: Instant,
    ) -> Result<AuthoritySummary, ExitCode> {
        let opts = self.opts;
        let n = self.sources.len();
        let Totals {
            errors,
            failure,
            facts,
            escapes,
            obligations,
            completed,
        } = self.account(results, report);
        let pending = self.pending.load(Ordering::Relaxed);
        report.obligations = Some(
            self.evidence
                .iter()
                .map(|e| e.lock().unwrap().coverage.obligations)
                .sum::<usize>()
                .max(obligations + pending),
        );
        report.pending = Some(pending);
        report.live = Some(0);
        report.checked_modules = completed;
        report.solver_searches = self.searches.load(Ordering::Relaxed);
        let authority = AuthoritySummary::from_escapes(&escapes);
        report.authority = Some(authority);
        let incomplete = errors > 0 || completed != n || pending != 0;
        report.verification_outcome = Some(if incomplete {
            if failure == Some(Failure::Rejected) {
                "rejected"
            } else {
                "failed"
            }
        } else if authority.is_clean() {
            "verified"
        } else {
            "completed_with_authority"
        });
        if opts.store_report {
            diagnostic!(
                "Source planning: {n} modules, store {}",
                if self.store.is_some() {
                    "enabled"
                } else {
                    "disabled"
                }
            );
            let checked = completed.saturating_sub(report.module_hits as usize);
            diagnostic!(
                "Proof certificates: {} hit(s), {} checked",
                report.certificate_hits,
                checked.saturating_sub(report.certificate_hits as usize)
            );
            diagnostic!("module_hits={} checked_modules={} dependency_replays={} builtin_replays={} replays={}",
                report.module_hits, checked, report.dependency_replays, report.builtin_replay_calls, report.replay_calls);
            diagnostic!("cache_mode={} export_reads={} certificate_reads={} published_modules={} superseded_modules={} cache_errors={} cache_write_errors={}",
                self.disk.mode.label(), report.export_reads, report.certificate_reads, report.published_modules, report.superseded_modules, report.cache_errors, report.cache_write_errors);
            diagnostic!("proof_hits={} proof_repairs={} solver_searches={} obvious_searches={} obvious_hits={}",
                report.proof_hits, report.proof_repairs, report.solver_searches, report.obvious_searches, report.obvious_hits);
            diagnostic!("Modules: {completed} complete, {} disk hits, {errors} failed or skipped; {} solver searches",
                report.module_hits, report.solver_searches);
        } else if self.disk.mode == CacheMode::Replay && !opts.output.json {
            diagnostic!(
                "Solver proofs replayed={}, repaired={}, search attempts={}. Obvious proofs replayed={}, search attempts={}.",
                report.proof_hits, report.proof_repairs, report.solver_searches,
                report.obvious_hits, report.obvious_searches
            );
        }
        if profile_enabled() {
            self.capacity.report();
            diagnostic!("[FELIX_PROFILE] cache restored={} rejected={} proof_hits={} searches={} replays={} nodes={}",report.certificate_hits,report.certificate_errors,report.proof_hits,report.solver_searches,report.replay_calls,report.replay_nodes);
            diagnostic!(
                "[FELIX_PROFILE] internal_solver {}",
                self.telemetry.lock().unwrap()
            );
        }
        if profile_enabled() || opts.store_report {
            self.disk.metrics.report();
            diagnostic!(
                "Timing (ms): scan={} lexicons={} verify={} total={}",
                scan_dur.as_millis(),
                parse_dur.as_millis(),
                check_dur.as_millis(),
                run_start.elapsed().as_millis()
            );
        }
        eprint!("{}", format_authorization_summary(&escapes));
        if report.cache_errors > 0 {
            if !incomplete && !opts.output.json {
                let status = if authority.is_clean() {
                    "All modules verified"
                } else {
                    "Verification completed with external authorizations"
                };
                diagnostic!(
                    "{status}. Cache updates reported {} error(s).",
                    report.cache_write_errors
                );
            }
            return Err(ExitCode::from(2));
        }
        if incomplete {
            return Err(failure.unwrap_or(Failure::Failed).exit());
        }
        let verdict = if authority.omitted > 0 {
            "completed with explicit proof gaps:"
        } else if authority.source_axioms > 0 {
            "completed with source axioms:"
        } else {
            "verified"
        };
        if authority.is_clean() {
            self.observations.save(self.sources, &self.policy.tag());
        }
        if !opts.output.json && !opts.output.is_trial() {
            println!("{verdict} {n} module(s), {facts} fact(s) ({obligations} solver obligations, 0 external authorizations)");
        }
        Ok(authority)
    }
}
