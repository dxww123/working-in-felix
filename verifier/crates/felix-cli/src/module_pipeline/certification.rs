//! Bridge the untrusted on-disk proof streams to a source-driven check. This
//! module cannot deserialize or construct a ModuleArtifact.
use super::*;
use felix_checking::{proof_archive, CheckingError};
use felix_store::ModuleCertificate;

#[cfg(test)]
static PANIC_DURING_CHECK: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Count process-wide laws once, independently of module order or scheduling.
pub(super) fn prewarm_kernel_bases(report: &mut diagnostics::Report) {
    let before = felix_kernel::replay_counters();
    ModuleDriver::prewarm_kernel_bases();
    let after = felix_kernel::replay_counters();
    let calls = after.0.saturating_sub(before.0);
    let nodes = after.1.saturating_sub(before.1);
    report.builtin_replay_calls += calls;
    report.builtin_replay_nodes += nodes;
    report.replay_calls += calls;
    report.replay_nodes += nodes;
}

/// Counts and the audit digest are diagnostics only. Full ledger requests
/// collect source-bound evidence independently of portable exports.
#[derive(Default)]
pub(super) struct Coverage {
    blocks: usize,
    generated: usize,
    pub(super) obligations: usize,
    transcript: Option<ContentHash>,
    declarations: Option<Arc<str>>,
}

// Prepare compact audit rows only for a requested verification ledger.
fn declaration_index(rows: &[proof_archive::DeclarationStart]) -> Arc<str> {
    let mut occurrences = HashMap::<&str, usize>::new();
    diagnostics::array(rows.iter().map(|row| {
        let occurrence = occurrences.entry(&row.marker).or_default();
        let line = format!(
            "[{},{},{},{},{}]",
            diagnostics::q(&row.marker),
            occurrence,
            row.block,
            row.solver,
            row.generated,
        );
        *occurrence += 1;
        line
    }))
    .into()
}

#[derive(Default)]
pub(super) struct Evidence {
    pub(super) coverage: Coverage,
    pub(super) prefix: prefix::Stats,
    calls: u64,
    nodes: u64,
    hits: usize,
    searches: usize,
    obvious_searches: usize,
    obvious_hits: usize,
    pub(super) publication: Option<disk::Publication>,
    pub(super) read_failure: bool,
    certificate_read: bool,
    repairs: usize,
    certificate_hit: bool,
    certificate_error: bool,
}

type Certification = (Result<(), CheckingError>, Option<ModuleCertificate>);

impl Verification<'_> {
    pub(super) fn certify(
        &self,
        index: usize,
        driver: &mut ModuleDriver,
        blocks: &[felix_syntax::Block],
        clean: bool,
        prefix: Option<&mut prefix::Run>,
    ) -> Result<Certification, ModuleFailure> {
        // The scheduler catches worker panics. Keep its reporting data usable
        // even if a proof search or certificate decoder unwinds.
        let mut stats = Evidence::default();
        let started = Instant::now();
        let outcome = self.certify_module(index, driver, blocks, clean, prefix, &mut stats);
        self.disk.metrics.check(started.elapsed());
        *self.evidence[index].lock().unwrap() = stats;
        outcome.map_err(|error| self.cache_read_failure(index, error))
    }

    fn certify_module(
        &self,
        index: usize,
        driver: &mut ModuleDriver,
        blocks: &[felix_syntax::Block],
        clean: bool,
        prefix: Option<&mut prefix::Run>,
        stats: &mut Evidence,
    ) -> Result<Certification, String> {
        let source = &self.sources[index];
        stats.coverage.blocks = blocks.len();
        let store = self.store.filter(|_| clean);
        let mut existing = if let Some(store) = store.filter(|_| {
            self.disk.mode.reads_certificates()
                && prefix.as_ref().is_none_or(|r| r.proofs.is_none())
        }) {
            stats.certificate_read = true;
            match store.read_proofs_with_status(&source.path_hash, &source.key) {
                Ok(Some((proofs, damaged))) => {
                    stats.certificate_error = damaged;
                    Some(proofs)
                }
                Ok(None) => None,
                Err(felix_store::StoreError::Io(error)) => return Err(error),
                Err(err) => {
                    stats.certificate_error = true;
                    diagnostic!(
                        "{}: unusable proof certificate: {err:?}",
                        source.path.display()
                    );
                    None
                }
            }
        } else {
            None
        };
        let record = store.is_some() || self.ledger;
        driver.configure_owned_proofs(
            self.names.clone(),
            record,
            existing.as_mut().map(|m| std::mem::take(&mut m.search)),
        );
        let before = felix_kernel::replay_counters();
        let before_searches = proof_archive::obvious_search_count();
        let check = || {
            #[cfg(test)]
            if PANIC_DURING_CHECK.swap(false, Ordering::Relaxed) {
                panic!("simulated failure during certificate recording");
            }
            let journal = prefix.map(|run| {
                if let Some(proofs) = run.proofs.take() {
                    driver.resume_proofs(proofs);
                }
                &mut run.journal
            });
            self.timeline.mark(index, Phase::Check);
            let result = driver.check_blocks_journaled(blocks, source.prelude, journal);
            self.timeline.mark(index, Phase::Finish);
            result
        };
        let (result, generated) = if record {
            let (result, journal) = proof_archive::with_owned_archive(
                self.names.clone(),
                existing.as_mut().map(|m| std::mem::take(&mut m.generated)),
                check,
            );
            (result, Some(journal))
        } else {
            (check(), None)
        };
        let after = felix_kernel::replay_counters();
        stats.obvious_searches =
            proof_archive::obvious_search_count().saturating_sub(before_searches);
        stats.calls = after.0.saturating_sub(before.0);
        stats.nodes = after.1.saturating_sub(before.1);
        let proofs = driver.take_proof_results();
        self.searches
            .fetch_add(proofs.searches as u64, Ordering::Relaxed);
        stats.hits = proofs.hits;
        stats.searches = proofs.searches;
        if self.disk.mode == CacheMode::Replay {
            stats.repairs = proofs.admitted;
        }
        if let Some(Ok(archive)) = &generated {
            stats.obvious_hits = archive.obvious_hits;
        }
        // Even if the last declaration failed, the journal can cut both
        // streams back to the last jointly committed declaration.
        let Some(generated) = generated else {
            return Ok((result, None));
        };
        let certificate = match (proofs.bytes, generated) {
            (Ok(search), Ok(archive)) => {
                stats.coverage.generated = archive.records;
                if self.ledger {
                    stats.coverage.transcript = Some(ContentHash::sha256(&archive.bytes));
                    stats.coverage.declarations = Some(declaration_index(&archive.declarations));
                }
                stats.certificate_hit = existing.is_some()
                    && !stats.certificate_error
                    && proofs.complete_hit
                    && archive.hit;
                store.is_some().then_some(ModuleCertificate {
                    search,
                    generated: archive.bytes,
                })
            }
            (Err(e), _) | (_, Err(e)) => {
                diagnostic!(
                    "{}: certificate encoding failed: {e}",
                    source.path.display()
                );
                stats.certificate_error = true;
                None
            }
        };
        Ok((result, certificate))
    }

    pub(super) fn report_evidence(
        &self,
        results: &[ModuleOutcome<CheckedModule, ModuleFailure>],
        report: &mut diagnostics::Report,
    ) {
        use diagnostics::{object, q};

        for (i, outcome) in results.iter().enumerate() {
            let stats = self.evidence[i].lock().unwrap();
            if i + 1 == self.sources.len() {
                report.declaration_cache = stats.prefix.entry;
                if self.opts.store_report {
                    stats.prefix.report();
                }
            }
            report.certificate_reads += u64::from(stats.certificate_read);
            report.proof_repairs += stats.repairs as u64;
            match &stats.publication {
                Some(disk::Publication::Published) => {
                    report.published_modules += u64::from(!stats.prefix.draft)
                }
                Some(disk::Publication::Superseded) => report.superseded_modules += 1,
                Some(disk::Publication::CleanupFailed(error)) => {
                    report.published_modules += u64::from(!stats.prefix.draft);
                    report.store_error(
                        i,
                        true,
                        format!(
                            "{}: module saved but cache cleanup failed: {error}",
                            self.sources[i].path.display()
                        ),
                    );
                }
                Some(disk::Publication::Failed(error)) => report.store_error(
                    i,
                    true,
                    format!(
                        "{}: cache publication failed: {error}",
                        self.sources[i].path.display()
                    ),
                ),
                None => (),
            }
            report.certificate_hits += u64::from(stats.certificate_hit);
            report.certificate_errors += u64::from(stats.certificate_error);
            report.proof_hits += stats.hits as u64;
            report.obvious_searches += stats.obvious_searches as u64;
            report.obvious_hits += stats.obvious_hits as u64;
            report.replay_calls += stats.calls;
            if i + 1 < self.sources.len() {
                report.dependency_replays += stats.calls;
            }
            report.replay_nodes += stats.nodes;
            if !self.ledger {
                continue;
            }
            let source = &self.sources[i];
            let status = match outcome {
                ModuleOutcome::Complete(m) => {
                    if !m.clean {
                        "escaped"
                    } else if stats.certificate_hit {
                        "l2"
                    } else {
                        "checked"
                    }
                }
                ModuleOutcome::Failed(_) => "failed",
                ModuleOutcome::Blocked { .. } => "blocked",
                ModuleOutcome::Panicked => "panicked",
                ModuleOutcome::Cancelled => "cancelled",
            };
            let mut fields = report.header("module");
            fields.extend([
                ("index", i.to_string()),
                ("path", q(&clean_path_string(&source.path))),
                ("source_hash", q(&source.source_hash.to_hex())),
                ("key", q(&source.key.to_hex())),
                ("status", q(status)),
                ("blocks", stats.coverage.blocks.to_string()),
                (
                    "declarations",
                    stats
                        .coverage
                        .declarations
                        .as_deref()
                        .unwrap_or("null")
                        .to_owned(),
                ),
                (
                    "dependencies",
                    diagnostics::array(source.direct_imports.iter().map(usize::to_string)),
                ),
                (
                    "transcript",
                    stats
                        .coverage
                        .transcript
                        .map_or_else(|| "null".into(), |h| q(&h.to_hex())),
                ),
                ("solver_obligations", stats.coverage.obligations.to_string()),
                ("searches", stats.searches.to_string()),
                ("proof_hits", stats.hits.to_string()),
                ("proof_repairs", stats.repairs.to_string()),
                ("obvious_searches", stats.obvious_searches.to_string()),
                ("obvious_hits", stats.obvious_hits.to_string()),
                ("generated_proofs", stats.coverage.generated.to_string()),
                ("replay_calls", stats.calls.to_string()),
                ("replay_nodes", stats.nodes.to_string()),
                ("certificate_error", stats.certificate_error.to_string()),
            ]);
            println!("{}", object(&fields));
        }
    }
}

#[test]
fn checker_panic_preserves_report_and_cache() {
    // The child isolates the one-shot fault from all parallel tests and lets
    // us inspect the actual JSONL stream, including the final completion.
    const CHILD: &str = "FELIX_TEST_CHECKER_PANIC_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let opts = parse_args_from(["root.tex", "--store", "cache", "--diagnostic-format=jsonl"])
            .unwrap()
            .unwrap();
        let run = |id| diagnostics::execute(opts.clone(), Some(id));
        PANIC_DURING_CHECK.store(true, Ordering::Relaxed);
        assert_eq!(run("failed"), ExitCode::from(2));
        assert_eq!(run("recovered"), ExitCode::SUCCESS);
        assert_eq!(run("warm"), ExitCode::SUCCESS);
        return;
    }
    // Keep this single-module cache test outside the enclosing library.
    let dir = std::env::temp_dir().join(format!(
        "felix-panic-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(
        dir.join("root.tex"),
        r"\begin{theorem}\label{test} For all $x$ we have $x=x$. \end{theorem}
          \begin{proof} Follows. \end{proof}",
    )
    .unwrap();
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .current_dir(&dir)
        .args(["checker_panic_preserves_report_and_cache", "--nocapture"])
        .env(CHILD, "1")
        .env_remove("FELIX_VERIFICATION_LEDGER")
        .env("FELIX_PROFILE", "1")
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert!(child.status.success(), "{child:?}");
    let text = String::from_utf8(child.stdout).unwrap();
    assert!(text.contains(r#""code":"WORKER_PANIC""#), "{text}");
    let rows: Vec<_> = text
        .lines()
        .filter(|line| line.contains(r#""type":"complete""#))
        .collect();
    assert_eq!(rows.len(), 3, "{text}");
    assert!(
        rows[0].contains(r#""outcome":"failed","exit_code":2"#),
        "{text}"
    );
    assert!(
        rows[1].contains(r#""module_hits":0"#) && rows[1].contains(r#""obvious_searches":1"#),
        "{text}"
    );
    assert!(
        rows[2].contains(r#""module_hits":1"#) && rows[2].contains(r#""obvious_searches":0"#),
        "{text}"
    );
    let stderr = String::from_utf8_lossy(&child.stderr);
    assert!(
        stderr.contains("simulated failure") && !stderr.contains("PoisonError"),
        "{stderr}"
    );
}
