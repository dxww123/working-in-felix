//! Only completed, clean modules can become reusable local exports.
//! Proof streams and legacy receipts alone have no admission authority.
mod capacity;
mod certification;
mod disk;
pub(super) use disk::{default_store, DiskPlan};
mod imports;
mod incomplete;
mod prefix;
mod reporting;
mod schedule;
mod seeds;
mod sources;
use capacity::Capacity;
pub(super) use capacity::CapacityConfig;
pub(super) use sources::{prepare_sources, ModuleSource};

use super::*;
#[cfg(test)]
use crate::module_schedule::check_dag;
use crate::module_schedule::{Kind, ModuleOutcome, Phase, Schedule, Task, Timeline, Visibility};
use crate::resources::Probe;
use felix_checking::declaration::{ModuleArtifact, ModuleSeedSnapshot};
pub(super) use felix_checking::VerificationPolicy;
use felix_store::module_artifact_key;
use seeds::BoundedSeedPool;
use std::collections::{HashMap, HashSet};
use std::sync::{
    atomic::{AtomicU64, AtomicUsize, Ordering},
    Arc, Mutex,
};

struct CheckedModule {
    artifact: ModuleArtifact,
    clean: bool,
    obligations: usize,
    disk_hit: bool,
}

struct ModuleFailure {
    diagnostic: String,
    failure: Failure,
    escapes: Vec<(EscapeKind, Location)>,
}

impl ModuleFailure {
    fn operational(message: impl Into<String>) -> Self {
        Self {
            diagnostic: message.into(),
            failure: Failure::Failed,
            escapes: vec![],
        }
    }

    fn checking(
        path: &std::path::Path,
        location: Option<&Location>,
        error: felix_checking::CheckingError,
        escapes: Vec<(EscapeKind, Location)>,
    ) -> Self {
        Self {
            failure: Failure::checking(&error),
            diagnostic: format_checking_error(path, location, &error),
            escapes,
        }
    }
}

type Dependencies = Vec<(usize, Arc<CheckedModule>)>;

/// The only state shared across worker threads is either immutable, or scoped
/// to this single request. A worker need not wait for an external verdict.
struct Verification<'a> {
    opts: &'a CliOptions,
    policy: &'a VerificationPolicy,
    sources: &'a [ModuleSource],
    names: Arc<felix_checking::certificates::GlobalNames>,
    store: Option<&'a ContentAddressedStore>,
    disk: DiskPlan,
    ledger: bool,
    evidence: Vec<Mutex<certification::Evidence>>,
    plans: Vec<Mutex<Option<PlannedModuleLexicon>>>,
    diagnostics: Vec<Mutex<Vec<diagnostics::Record>>>,
    capacity: Arc<Capacity>,
    timeline: Arc<Timeline>,
    seeds: Mutex<BoundedSeedPool>,
    weights: Vec<usize>,
    direct: Vec<Vec<usize>>,
    consumers: Vec<usize>,
    observations: index::Observations,
    completed: AtomicUsize,
    pending: AtomicUsize,
    searches: AtomicU64,
    telemetry: Mutex<felix_checking::SolverTelemetry>,
}

impl Verification<'_> {
    fn driver(&self, index: usize, imported: &Dependencies) -> Result<ModuleDriver, ModuleFailure> {
        let owner = index as u32;
        let mut visible = imported
            .iter()
            .map(|(id, _)| *id as u32)
            .collect::<Vec<_>>();
        visible.push(owner);
        let mask = Arc::new(felix_checking::ModuleMask::from_ids(&visible));
        let (seed, old) =
            self.seeds
                .lock()
                .unwrap()
                .take_best_for(&mask, &self.direct[index], &self.weights);
        drop(old);
        let artifacts: Vec<_> = imported
            .iter()
            .filter(|(id, _)| {
                seed.as_ref()
                    .is_none_or(|s| !s.visible_mask().contains(*id as u32))
            })
            .map(|(_, result)| &result.artifact)
            .collect();
        let result = match seed {
            Some(seed) => ModuleDriver::from_seed_and_deltas(owner, mask, seed, &artifacts),
            None => ModuleDriver::from_imports(owner, mask, &artifacts),
        };
        result
            .and_then(|mut driver| {
                let order = imports::owner_postorder(index, &self.direct, visible.len());
                driver.set_search_order(&order)?;
                Ok(driver)
            })
            .map_err(|e| {
                let record = diagnostics::Record::checking_error_only(&e, |id| {
                    self.sources
                        .get(id as usize)
                        .map(|s| clean_path_string(&s.path))
                });
                self.diagnostics[index].lock().unwrap().push(record);
                ModuleFailure::checking(&self.sources[index].path, None, e, vec![])
            })
    }

    fn cache_read_failure(&self, index: usize, error: String) -> ModuleFailure {
        self.evidence[index].lock().unwrap().read_failure = true;
        ModuleFailure::operational(format!(
            "{}: cache read failed: {error}",
            self.sources[index].path.display()
        ))
    }

    fn check(
        &self,
        index: usize,
        imported: Dependencies,
        captured: &diagnostics::source::Source,
    ) -> Result<CheckedModule, ModuleFailure> {
        let source = &self.sources[index];
        let started = Instant::now();
        let plan = self.plans.get(index).and_then(|p| p.lock().unwrap().take());
        if source.prelude && !source.direct_imports.is_empty() {
            return Err(ModuleFailure {
                failure: Failure::Rejected,
                diagnostic: format!(
                    "{}: prelude module must not contain imports (FinalPreludeHasImports)",
                    source.path.display()
                ),
                escapes: vec![],
            });
        }
        let clean = imported.iter().all(|(_, m)| m.clean);
        let cached = self.disk_entry(index, &imported, clean);
        let restored = match &cached {
            Some(entry) if self.disk.mode.reads_exports() => entry.restore(self)?,
            _ => None,
        };
        if let Some((artifact, obligations, count)) = restored {
            {
                let mut evidence = self.evidence[index].lock().unwrap();
                evidence.prefix = prefix::Stats::module(count);
                evidence.coverage.obligations = obligations;
            }
            drop(self.seeds.lock().unwrap().release_for(&self.direct[index]));
            self.observations.collect(index, &artifact);
            self.completed.fetch_add(1, Ordering::Relaxed);
            return Ok(CheckedModule {
                artifact,
                clean,
                obligations,
                disk_hit: true,
            });
        }
        let plan =
            plan.ok_or_else(|| ModuleFailure::operational("missing source plan on a cache miss"))?;
        self.timeline.mark(index, Phase::Parse);
        let parsing = Instant::now();
        let blocks = diagnostics::parse(&plan).map_err(|(failure, r)| {
            let diagnostic = r.message.clone();
            self.diagnostics[index].lock().unwrap().push(*r);
            ModuleFailure {
                failure,
                diagnostic,
                escapes: vec![],
            }
        })?;
        // A verified module record can only be created below this check. Its key
        // includes all source bytes (even comments) and imported keys.
        let issues = notation::lint(captured.text(), plan.scan(), &blocks);
        if let Some(first) = issues.first() {
            let diagnostic = first.message.clone();
            self.diagnostics[index].lock().unwrap().extend(issues);
            return Err(ModuleFailure {
                failure: Failure::Rejected,
                diagnostic,
                escapes: vec![],
            });
        }
        let mut stats = prefix::Stats::parsing(parsing.elapsed());
        self.timeline.mark(index, Phase::Merge);
        let merge_start = Instant::now();
        let mut driver = self.driver(index, &imported)?;
        self.disk.metrics.merge(merge_start.elapsed());
        let fail = |e| ModuleFailure::checking(&source.path, None, e, vec![]);
        driver.set_atp_limits(self.capacity.limits).map_err(fail)?;
        let timeline = Arc::clone(&self.timeline);
        driver.set_atp_budget(self.capacity.module(index, move |waiting| {
            timeline.mark(
                index,
                if waiting {
                    Phase::Capacity
                } else {
                    Phase::Check
                },
            );
        }));
        driver.set_proof_diagnostics(!self.opts.output.off);
        driver.set_proof_diagnostic_full(self.opts.output.full);
        driver.set_discard_on_error(true);
        driver.set_solver_policy(self.policy.clone());
        driver.set_native_dump_dir(self.opts.optional_dumps.native.as_deref());
        driver.set_pipelined_atp(true);
        self.timeline.mark(index, Phase::Prefix);
        let mut run = cached
            .as_ref()
            .map(|entry| prefix::Run::prepare(self, entry, &mut driver, &plan, &blocks, &mut stats))
            .transpose()
            .map_err(|e| self.cache_read_failure(index, e))?;
        drop(plan);
        let checking = Instant::now();
        let (checked, certificate) =
            self.certify(index, &mut driver, &blocks, clean, run.as_mut())?;
        stats.check = checking.elapsed();
        let base = run.as_ref().map_or(0, |r| {
            if let Some(entry) = &mut stats.entry {
                entry.rechecked = r.journal.attempted();
            }
            r.journal.base_obligations()
        });
        drop(blocks);
        let telemetry = driver.take_internal_solver_telemetry();

        self.telemetry.lock().unwrap().merge(&telemetry);
        let obligations = base + telemetry.calls.max(driver.emitted_requests().len());
        // Preserve the mathematical outcome even when persisting a completed
        // prefix fails. A failed seal can still leave useful local declarations.
        let result = (|| {
            self.require_complete(index, &mut driver, checked)?;
            if source.prelude {
                driver.seal_final_prelude().map_err(fail)?;
            }
            if self.consumers[index] == 0 {
                return driver.finish_module().map_err(fail);
            }
            let (artifact, seed) = driver.finish_module_with_seed().map_err(fail)?;
            drop(self.seeds.lock().unwrap().insert(
                index,
                self.consumers[index],
                &self.weights,
                Arc::new(seed),
            ));
            Ok(artifact)
        })();
        let verified = result
            .as_ref()
            .ok()
            .filter(|m| clean && m.direct_escapes().is_empty());
        let clean = verified.is_some();
        self.timeline.mark(index, Phase::Publish);
        let publication = match (cached, run) {
            (Some(entry), Some(run)) => run.publish(
                &entry,
                self,
                verified.map(|m| (m, obligations)),
                certificate,
                &mut stats,
            ),
            _ if clean && self.store.is_some() => Some(disk::Publication::Failed(
                "unable to compute a stable verified module identity".into(),
            )),
            _ => None,
        };
        {
            let mut evidence = self.evidence[index].lock().unwrap();
            evidence.coverage.obligations = obligations;
            evidence.publication = publication;
            evidence.prefix = stats;
        }
        let artifact = result?;
        self.observations.collect(index, &artifact);
        let completed = self.completed.fetch_add(1, Ordering::Relaxed) + 1;
        if (profile_enabled() || keep_going_enabled() || env_flag_enabled("FELIX_ELAB_PROGRESS"))
            && (started.elapsed() >= Duration::from_secs(1) || completed.is_multiple_of(100))
        {
            diagnostic!(
                "[module {completed}/{}] {} ({:.3}s, {obligations} solver obligations)",
                self.sources.len(),
                clean_path_string(&source.path),
                started.elapsed().as_secs_f64()
            );
        }
        Ok(CheckedModule {
            artifact,
            clean,
            obligations,
            disk_hit: false,
        })
    }
}

pub(super) fn needs_probe(count: usize, bytes: usize) -> bool {
    count >= 8 || bytes >= 256 << 10
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    opts: &CliOptions,
    policy: &VerificationPolicy,
    capacity: CapacityConfig,
    probe: Option<Probe>,
    sources: Vec<ModuleSource>,
    disk: DiskPlan,
    inputs: Vec<PlannedModuleLexicon>,
    store: Option<&ContentAddressedStore>,
    scan_dur: Duration,
    parse_dur: Duration,
    run_start: Instant,
    report: &mut diagnostics::Report,
) -> Result<AuthoritySummary, ExitCode> {
    let n = sources.len();
    let visibility = imports::visibility(&sources);
    let mut consumers = vec![0; n];
    let direct = sources
        .iter()
        .map(|s| {
            let mut seen = HashSet::new();
            s.direct_imports
                .iter()
                .copied()
                .filter(|&i| {
                    if !seen.insert(i) {
                        return false;
                    }
                    consumers[i] += 1;
                    true
                })
                .collect()
        })
        .collect();
    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let jobs = opts.workers().min(available).clamp(1, n.max(1));
    let mut misses = 0;
    let mut bytes = 0usize;
    let tasks = inputs
        .iter()
        .enumerate()
        .map(|(i, plan)| {
            let size = report.captured()[i].bytes.len();
            let kind = if disk.staged(i) {
                Kind::Restore
            } else {
                misses += 1;
                bytes = bytes.saturating_add(size);
                match disk.mode {
                    CacheMode::Normal => Kind::Incremental,
                    CacheMode::Replay => Kind::Replay,
                    _ => Kind::Check,
                }
            };
            Task::estimate(kind, size, plan.scan().chunks.len(), visibility[i].len())
        })
        .collect();
    let probe = probe
        .or_else(|| needs_probe(misses, bytes).then(Probe::start))
        .map(Arc::new);
    let max_seeds = jobs.saturating_mul(2).clamp(4, 28);
    let weight = n.saturating_mul((jobs * 3).div_ceil(4).min(6));
    let names = felix_checking::certificates::GlobalNames::new(
        sources
            .iter()
            .enumerate()
            .map(|(i, s)| (i as u32, disk.paths[i].unwrap_or(s.path_hash).0)),
    )
    .map_err(|e| {
        diagnostic!("{e}");
        ExitCode::from(2)
    })?;
    let verification = Verification {
        names: Arc::new(names),
        store,
        disk,
        ledger: opts.output.json && env_flag_enabled("FELIX_VERIFICATION_LEDGER"),
        evidence: (0..n).map(|_| Mutex::default()).collect(),
        opts,
        policy,
        capacity: capacity.build(jobs, probe.clone()),
        timeline: Arc::new(Timeline::new(n, profile_enabled())),
        sources: &sources,
        direct,
        consumers,
        weights: visibility.iter().map(|s| s.len() + 1).collect(),
        plans: inputs.into_iter().map(|p| Mutex::new(Some(p))).collect(),
        diagnostics: (0..n).map(|_| Mutex::default()).collect(),
        seeds: Mutex::new(BoundedSeedPool::new(max_seeds, weight)),
        observations: index::Observations::new(
            if opts.mode == CacheMode::Fresh || opts.output.is_trial() {
                &[]
            } else {
                &sources
            },
        ),
        completed: AtomicUsize::default(),
        pending: AtomicUsize::default(),
        searches: AtomicU64::default(),
        telemetry: Mutex::default(),
    };
    let check_start = Instant::now();
    certification::prewarm_kernel_bases(report);
    let schedule = Schedule {
        jobs,
        tasks,
        probe: probe.as_deref(),
        timeline: &verification.timeline,
    };
    let results = verification.execute(&visibility, schedule, report)?;
    let check_dur = check_start.elapsed();
    verification.finish(&results, report, scan_dur, parse_dur, check_dur, run_start)
}

#[cfg(test)]
pub(crate) fn checking_error_is_logical(error: &felix_checking::CheckingError) -> bool {
    Failure::checking(error) == Failure::Rejected
}

#[cfg(test)]
pub(crate) fn is_prelude_path(path: &std::path::Path) -> bool {
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
        return false;
    };
    #[cfg(windows)]
    {
        name.eq_ignore_ascii_case("prelude.tex")
    }
    #[cfg(not(windows))]
    {
        name == "prelude.tex"
    }
}
