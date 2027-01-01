//! Structured observations are emitted only after pipeline reconciliation.
//! They never provide proof evidence or change failure precedence.
use super::*;
pub(crate) fn q(text: &str) -> String {
    // Keep JSONL a single record even for consumers using Unicode splitlines().
    crate::doc_ir::quoted(text)
        .replace('\u{85}', "\\u0085")
        .replace('\u{2028}', "\\u2028")
        .replace('\u{2029}', "\\u2029")
}
use crate::trial::Candidate;
use felix_checking::ProofDiagnostic;
use std::path::Path;
#[cfg(all(test, feature = "guidance"))]
mod guidance_tests;
pub(crate) const MAX_DIAGNOSTICS: usize = 64;
mod record;
pub(crate) mod source;
mod suggest;
pub(crate) use record::{parse, parse_selected, ParseFailure, Record};

pub(crate) fn object(fields: &[(&str, String)]) -> String {
    format!(
        "{{{}}}",
        fields
            .iter()
            .map(|(k, v)| format!("{}:{v}", q(k)))
            .collect::<Vec<_>>()
            .join(",")
    )
}
pub(crate) fn array(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}
pub(crate) fn strings(items: &[String]) -> String {
    array(items.iter().map(|v| q(v)))
}
fn nullable(v: Option<&str>) -> String {
    v.map_or_else(|| "null".into(), q)
}
fn number(v: Option<usize>) -> String {
    v.map_or_else(|| "null".into(), |i| i.to_string())
}
fn exit_number(code: ExitCode) -> u8 {
    if code == ExitCode::SUCCESS {
        0
    } else if code == ExitCode::from(1) {
        1
    } else {
        2
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Options {
    pub json: bool,
    pub full: bool,
    pub off: bool,
    pub suggest: bool,
    candidate: Option<String>,
    snapshot: Option<String>,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            json: false,
            full: false,
            off: false,
            suggest: true,
            candidate: None,
            snapshot: None,
        }
    }
}
impl Options {
    pub fn set(&mut self, key: &str, value: String) -> Result<(), String> {
        match (key, value.as_str()) {
            ("--diagnostic-format", "jsonl" | "human") => self.json = value == "jsonl",
            ("--diagnostic-detail", "full" | "brief" | "off") => {
                self.full = value == "full";
                self.off = value == "off";
            }
            ("--suggestions", "on" | "off") => self.suggest = value == "on",
            ("--candidate" | "--snapshot", v)
                if v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()) =>
            {
                let target = if key == "--candidate" {
                    &mut self.candidate
                } else {
                    &mut self.snapshot
                };
                if target.replace(value).is_some() {
                    return Err(format!("duplicate {key}"));
                }
            }
            _ => return Err(format!("invalid {key} value: {value}")),
        }
        Ok(())
    }
    pub fn is_trial(&self) -> bool {
        self.candidate.is_some()
    }
    pub fn validate(&self, trial: bool, opts: &CliOptions) -> Result<(), String> {
        if trial != self.is_trial() || trial != self.snapshot.is_some() {
            return Err("use felix trial <entry> --candidate <id> --snapshot <digest>".into());
        }
        if trial
            && (opts.scan_only
                || opts.parse_only
                || opts.mode == CacheMode::Replay
                || opts.store_dir.is_some()
                || opts.refresh
                || opts.dump_dir.is_some()
                || opts.emit_doc_ir.is_some()
                || !self.suggest
                || self.off
                || opts.optional_dumps.requested()
                || cfg!(feature = "workload") && std::env::var_os("FELIX_WORKLOAD_FILE").is_some())
        {
            return Err("trial requires full isolated verification with suggestions and no store or output directories".into());
        }
        Ok(())
    }
}

pub(crate) fn snapshot(
    sources: &[module_pipeline::ModuleSource],
    policy: &module_pipeline::VerificationPolicy,
) -> String {
    let mut context = policy.tag();
    for k in [
        "FELIX_ATP_MODULE_REQUESTS",
        "FELIX_ATP_MODULE_BYTES",
        "FELIX_ATP_TOTAL_BYTES",
        "FELIX_KEEP_GOING",
    ] {
        context.extend_from_slice(format!("{k}={:?}", std::env::var_os(k)).as_bytes());
    }
    compute_graph_stamp_key_from_sources(sources, &context).to_hex()
}

// Snapshot binding is independent of the format used to persist modules.
pub(crate) fn bind_toolchain(graph: &str) -> String {
    let mut bytes = current_binary_fingerprint();
    bytes.extend_from_slice(graph.as_bytes());
    ContentHash::sha256(&bytes).to_hex()
}

/// Work on the entry alone. An exact module hit skips both prefix
/// restoration and checking, even for a nonempty module.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DeclarationCache {
    pub total: usize,
    pub reused: usize,
    pub rechecked: usize,
    pub source: &'static str,
    pub reason: &'static str,
}

pub(crate) struct Report {
    opts: Options,
    operation: &'static str,
    id: String,
    start: Instant,
    sources: Vec<source::Source>,
    snapshot: Option<String>,
    source_graph_id: Option<String>,
    // Opt-in, once per response. Editors use the actual ordered closure,
    // including implicit prelude imports, to revoke obsolete views.
    editor_sources: Option<String>,
    candidates: Vec<Candidate>,
    toolchain_bound: bool,
    diagnostic_time: Duration,
    errors: usize,
    pub modules: usize,
    pub blocked: usize,
    pub module_hits: u64,
    pub declaration_cache: Option<DeclarationCache>,
    pub cache_mode: CacheMode,
    pub export_reads: u64,
    pub certificate_reads: u64,
    pub published_modules: u64,
    pub superseded_modules: u64,
    pub cache_errors: u64,
    pub cache_write_errors: u64,
    pub proof_repairs: u64,
    pub verification_outcome: Option<&'static str>,
    pub dependency_replays: u64,
    pub solver_searches: u64,
    pub obvious_searches: u64,
    pub obvious_hits: u64,
    pub replay_calls: u64,
    pub replay_nodes: u64,
    pub builtin_replay_calls: u64,
    pub builtin_replay_nodes: u64,
    pub certificate_hits: u64,
    pub certificate_errors: u64,
    pub proof_hits: u64,
    pub checked_modules: usize,
    pub pending: Option<usize>,
    pub obligations: Option<usize>,
    pub live: Option<usize>,
    pub authority: Option<AuthoritySummary>,
}

impl Report {
    fn new(opts: &CliOptions, operation: &'static str, id: Option<&str>) -> Self {
        Self {
            opts: opts.output.clone(),
            operation,
            id: id.map(str::to_string).unwrap_or_else(|| {
                format!(
                    "{}-{}",
                    std::process::id(),
                    std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap_or_default()
                        .as_nanos()
                )
            }),
            start: Instant::now(),
            sources: vec![],
            snapshot: None,
            source_graph_id: None,
            editor_sources: None,
            candidates: vec![],
            diagnostic_time: Duration::ZERO,
            toolchain_bound: false,
            errors: 0,
            modules: 0,
            blocked: 0,
            module_hits: 0,
            declaration_cache: None,
            cache_mode: CacheMode::Disabled,
            export_reads: 0,
            certificate_reads: 0,
            published_modules: 0,
            superseded_modules: 0,
            cache_errors: 0,
            cache_write_errors: 0,
            proof_repairs: 0,
            verification_outcome: None,
            dependency_replays: 0,
            builtin_replay_calls: 0,
            builtin_replay_nodes: 0,
            replay_calls: 0,
            replay_nodes: 0,
            certificate_hits: 0,
            certificate_errors: 0,
            proof_hits: 0,
            obvious_searches: 0,
            obvious_hits: 0,
            solver_searches: 0,
            checked_modules: 0,
            pending: None,
            obligations: None,
            live: None,
            authority: None,
        }
    }
    pub fn bind(
        &mut self,
        sources: &[module_pipeline::ModuleSource],
        policy: &module_pipeline::VerificationPolicy,
    ) {
        if self.opts.json || self.opts.suggest {
            self.snapshot = Some(snapshot(sources, policy));
            if self.opts.json {
                self.source_graph_id = Some(crate::source_identity::source_graph_id(sources));
                self.editor_sources = crate::source_identity::editor_sources(sources);
                self.bind_toolchain();
            }
        }
    }
    fn bind_toolchain(&mut self) {
        if !self.toolchain_bound {
            self.snapshot = self.snapshot.as_deref().map(bind_toolchain);
            self.toolchain_bound = true;
        }
    }
    pub(crate) fn captured(&self) -> &[source::Source] {
        &self.sources
    }

    pub fn capture(&mut self, graph: &mut ResolvedSourceGraph) {
        for m in &mut graph.modules {
            self.sources.push(source::Source {
                path: m.canonical_path.clone(),
                bytes: std::mem::take(&mut m.source_bytes),
            });
        }
    }

    pub fn capture_sources(&mut self, sources: impl IntoIterator<Item = (PathBuf, Vec<u8>)>) {
        for (path, bytes) in sources {
            self.sources.push(source::Source { path, bytes });
        }
    }
    pub fn graph_error(&mut self, err: &SourceGraphError) {
        if let SourceGraphError::Scan { path, error } = err {
            let mut record = Record {
                code: "SCAN_ERROR",
                phase: "scan",
                message: format_source_graph_error(err),
                proof: ProofDiagnostic {
                    location: Some(error.location.clone()),
                    ..Default::default()
                },
                ..Default::default()
            };
            if error.message.contains("not closed")
                || error.message.contains("unclosed")
                || error.message.contains("mismatch")
            {
                record.code = "UNCLOSED_ENVIRONMENT";
            }
            // Graph construction failed before it could return the snapshot.
            // Only illustrate the error if the same scanner still reproduces it.
            use std::io::Read;
            let mut bytes = Vec::new();
            let limit = felix_syntax::SourceGraphLimits::default().module_bytes;
            if let Ok(file) = std::fs::File::open(path) {
                if file
                    .metadata()
                    .is_ok_and(|m| m.is_file() && m.len() <= limit as u64)
                    && file.take(limit as u64 + 1).read_to_end(&mut bytes).is_ok()
                    && bytes.len() <= limit
                    && std::str::from_utf8(&bytes).is_ok_and(|s| {
                        felix_syntax::scan_complete_verification_text(
                            error.location.source.clone(),
                            s,
                        )
                        .as_ref()
                        .err()
                            == Some(error)
                    })
                {
                    self.sources.push(source::Source {
                        path: path.clone(),
                        bytes,
                    });
                }
            }
            self.emit(0, record);
        } else {
            let code = if matches!(err, SourceGraphError::ResourceLimit(_)) {
                "SOURCE_LIMIT"
            } else {
                "SOURCE_GRAPH"
            };
            self.error(code, "source", format_source_graph_error(err));
        }
    }
    pub fn error(&mut self, code: &'static str, phase: &'static str, message: String) {
        self.emit(
            usize::MAX,
            Record {
                code,
                phase,
                message,
                ..Default::default()
            },
        );
    }

    pub fn store_error(&mut self, owner: usize, write: bool, message: String) {
        self.cache_errors += 1;
        self.cache_write_errors += u64::from(write);
        self.emit(
            owner,
            Record {
                code: "STORE_ERROR",
                phase: "store",
                message,
                ..Default::default()
            },
        );
    }

    fn find_source_owner(&self, target_path: &Path) -> Option<usize> {
        let target_clean = clean_path_string(target_path);
        let target_canon = std::fs::canonicalize(target_path).ok();
        self.sources.iter().position(|s| {
            s.path == target_path
                || clean_path_string(&s.path) == target_clean
                || target_canon.as_ref().is_some_and(|c| s.path == *c)
        })
    }

    pub fn lexicon_error(&mut self, error: &GraphLexiconError, code: &'static str) {
        let message = format_graph_lexicon_error(error);
        let conflict = error.conflict();
        let (target_path, location) =
            if let Some(incoming) = conflict.and_then(|c| c.incoming.as_ref()) {
                (incoming.path.as_path(), Some(incoming.location.clone()))
            } else if let GraphLexiconError::Adapt { path, location, .. } = error {
                (path.as_path(), location.as_deref().cloned())
            } else if let Some(existing) = conflict.and_then(|c| c.existing.as_ref()) {
                (existing.path.as_path(), Some(existing.location.clone()))
            } else {
                (error.path(), None)
            };
        let owner = self.find_source_owner(target_path).unwrap_or(usize::MAX);
        let mut help = Vec::new();
        let mut related_locations = Vec::new();
        if let Some(conflict) = conflict {
            if let Some(existing) = conflict.existing.as_ref() {
                let same_as_primary = existing.path.as_path() == target_path
                    && location.as_ref() == Some(&existing.location);
                if !same_as_primary {
                    related_locations.push((
                        existing.path.clone(),
                        existing.location.clone(),
                        "conflicting_declaration",
                    ));
                }
                help.push(format!(
                    "Previous conflicting syntax declared at {}:{}:{}.",
                    clean_path_string(&existing.path),
                    existing.location.line,
                    existing.location.column
                ));
            }
            if let Some(incoming) = conflict.incoming.as_ref() {
                help.push(format!(
                    "Incoming conflicting syntax declared at {}:{}:{}.",
                    clean_path_string(&incoming.path),
                    incoming.location.line,
                    incoming.location.column
                ));
            }
        }
        let mut record = Record {
            code,
            phase: "lexicon",
            message,
            help,
            related_locations,
            ..Default::default()
        };
        record.proof.location = location;
        self.emit(owner, record);
    }

    pub(crate) fn header(&self, kind: &str) -> Vec<(&'static str, String)> {
        vec![
            ("schema", q("felix-diagnostic-v1")),
            ("type", q(kind)),
            ("operation", q(self.operation)),
            ("run_id", q(&self.id)),
            ("snapshot_id", nullable(self.snapshot.as_deref())),
            ("source_graph_id", nullable(self.source_graph_id.as_deref())),
        ]
    }

    fn ledger(&self) -> bool {
        self.opts.json && env_flag_enabled("FELIX_VERIFICATION_LEDGER")
    }

    pub fn emit(&mut self, owner: usize, r: Record) {
        self.emit_source(owner, r, None);
    }

    /// A document renderer owns the same scanned bytes that diagnostics need.
    /// Borrow those directly, preserving source spans without a copy or reread.
    pub(crate) fn emit_source(
        &mut self,
        owner: usize,
        mut r: Record,
        captured: Option<(&Path, &str)>,
    ) {
        let next = self.errors + 1;
        self.errors = next + r.annotation.as_ref().map_or(0, |a| a.suppressed);
        if self.errors > MAX_DIAGNOSTICS && !self.ledger() {
            if next == MAX_DIAGNOSTICS + 1 && !self.opts.json {
                diagnostic!("Further diagnostics suppressed (limit {MAX_DIAGNOSTICS})");
            }
            return;
        }
        let started = Instant::now();
        if r.unknown.is_some() {
            self.bind_toolchain();
        }
        let src = captured.or_else(|| {
            self.sources.get(owner).map(|s| {
                (
                    s.path.as_path(),
                    std::str::from_utf8(&s.bytes).unwrap_or(""),
                )
            })
        });
        let (path, text) = src.unwrap_or((Path::new(""), ""));
        let display = clean_path_string(path);
        if self.opts.off {
            if r.annotation.is_some() {
                diagnostic!(
                    "{}: error[{}] {}",
                    format_location(path, r.proof.location.as_ref()),
                    r.code,
                    r.message
                );
            } else {
                diagnostic!(
                    "{}: {}",
                    format_location(path, r.proof.location.as_ref()),
                    r.message
                );
            }
            if !self.opts.json {
                return;
            }
        }
        let spans = source::locate(text, &r);
        let hash = ContentHash::sha256(text.as_bytes()).to_hex();
        let extra_related: Vec<(String, String, source::Span, &str)> = r
            .related_locations
            .iter()
            .filter_map(|(rel_path, rel_loc, precision)| {
                let (rel_src_path, rel_text) = if let Some((cap_path, cap_text)) =
                    captured.filter(|(p, _)| {
                        *p == rel_path.as_path()
                            || clean_path_string(p) == clean_path_string(rel_path)
                    }) {
                    (cap_path, cap_text)
                } else {
                    let rel_owner = self.find_source_owner(rel_path)?;
                    let src = self.sources.get(rel_owner)?;
                    (
                        src.path.as_path(),
                        std::str::from_utf8(&src.bytes).unwrap_or(""),
                    )
                };
                let span = source::locate_point(rel_text, rel_loc, precision)?;
                let rel_display = clean_path_string(rel_src_path);
                let rel_hash = ContentHash::sha256(rel_text.as_bytes()).to_hex();
                Some((rel_display, rel_hash, span, rel_text))
            })
            .collect();
        let suggestions = if r.annotation.is_none()
            && self.opts.suggest
            && !self.opts.off
            && self.operation != "trial"
        {
            suggest::generate(&mut r, path, text, spans.first(), self.snapshot.as_deref())
        } else {
            vec![]
        };
        let p = &r.proof;
        if self.opts.json {
            let mut fields = self.header("diagnostic");
            fields.extend([
                ("code", q(r.code)),
                ("severity", q("error")),
                ("phase", q(r.phase)),
                ("message", q(&r.message)),
                ("module", nullable(src.map(|_| display.as_str()))),
                (
                    "primary_span",
                    spans
                        .first()
                        .map_or_else(|| "null".into(), |s| s.json(&display, &hash)),
                ),
                (
                    "related_spans",
                    array(
                        spans.iter().skip(1).map(|s| s.json(&display, &hash)).chain(
                            extra_related
                                .iter()
                                .map(|(rel_display, rel_hash, s, _)| s.json(rel_display, rel_hash)),
                        ),
                    ),
                ),
                (
                    "declaration",
                    nullable((!p.declaration.is_empty()).then_some(p.declaration.as_str())),
                ),
                ("step_path", strings(&p.step_path)),
                ("subgoal", number((p.subgoal > 0).then_some(p.subgoal))),
                ("goal", nullable(p.goal.as_deref())),
                ("bindings", strings(&p.bindings)),
                ("hypotheses", strings(&p.hypotheses)),
                ("references", strings(&p.references)),
                ("matches", strings(&p.matches)),
                (
                    "unproved_premises",
                    array(p.unproved_premises.iter().map(|(rule, n, term)| {
                        object(&[
                            ("rule", q(rule)),
                            ("position", n.to_string()),
                            ("term", q(term)),
                            ("status", q("unproved_in_match")),
                        ])
                    })),
                ),
                ("limits", array(p.limits.iter().map(|c| q(&c.to_string())))),
                ("truncated", p.truncated.to_string()),
                ("found", nullable(r.found.as_deref())),
                ("expected", strings(&r.expected)),
                ("help", strings(&r.help)),
                ("request_index", number(r.request)),
                ("module_index", number(src.map(|_| owner))),
                ("prepared_tiers", r.prepared.to_string()),
                ("atp_attempts", "[]".into()),
                ("suggestions", array(suggestions.iter().map(|s| s.json()))),
            ]);
            if let Some(solver) = &p.solver {
                fields.push((
                    "solver",
                    object(&[
                        ("reason", q(solver.reason.as_str())),
                        ("work_used", solver.work_used.to_string()),
                        ("clauses_generated", solver.clauses_generated.to_string()),
                        ("elapsed_ms", solver.elapsed_ms.to_string()),
                        ("premise_count", solver.premise_count.to_string()),
                    ]),
                ));
            }
            if let Some((kind, reason)) = &r.induction {
                let kind_str = match kind {
                    felix_checking::InductionKind::Set => "set",
                    felix_checking::InductionKind::Transfinite => "transfinite",
                };
                let ind_json = match reason {
                    felix_checking::AmbiguousInductionReason::MultipleBinders(binders) => {
                        object(&[
                            ("kind", q(kind_str)),
                            ("reason", q("multiple_binders")),
                            ("eligible_binders", strings(binders)),
                        ])
                    }
                    felix_checking::AmbiguousInductionReason::MultipleGuardsOnBinder {
                        binder,
                        guards,
                    } => object(&[
                        ("kind", q(kind_str)),
                        ("reason", q("multiple_guards_on_binder")),
                        ("binder", q(binder)),
                        (
                            "guards",
                            array(guards.iter().map(|g| {
                                object(&[("name", q(&g.name)), ("count", g.count.to_string())])
                            })),
                        ),
                    ]),
                };
                fields.push(("induction", ind_json));
            }
            println!("{}", object(&fields));
        } else {
            let label = if p.declaration.is_empty() {
                String::new()
            } else {
                format!(" {}", p.declaration)
            };
            eprintln!(
                "error[{}]{}  {}",
                r.code,
                terminal::Text(&label),
                terminal::Text(&r.message)
            );
            if spans.is_empty() && !display.is_empty() {
                diagnostic!("  --> {display}");
            }
            for span in &spans {
                span.human(text, &display);
            }
            for (rel_display, _, rel_span, rel_text) in &extra_related {
                rel_span.human(rel_text, rel_display);
            }
            r.show(self.opts.full);
            for s in &suggestions {
                diagnostic!(
                    "      = unverified  replace {} with {} ({})",
                    s.original,
                    s.replacement,
                    s.basis
                );
                diagnostic!(
                    "      = trial       --candidate {} --snapshot {}",
                    s.id,
                    s.snapshot
                );
            }
        }
        self.candidates.extend(suggestions);
        self.diagnostic_time += started.elapsed();
    }
    fn complete(&mut self, code: ExitCode, status: Option<&str>, candidate: Option<&str>) {
        if self.errors == 0 && code != ExitCode::SUCCESS && self.opts.json {
            self.error(
                "OPERATION_FAILED",
                "driver",
                "Operation failed. See operational diagnostics on stderr.".into(),
            );
        }
        if profile_enabled() {
            diagnostic!(
                "[FELIX_PROFILE] diagnostics_and_lookup={:.3}s",
                self.diagnostic_time.as_secs_f64()
            );
        }
        if !self.opts.json {
            return;
        }
        let mut fields = self.header("complete");
        if let Some(sources) = self.editor_sources.take() {
            fields.push(("source_files", sources));
        }
        if let Some(entry) = self.declaration_cache {
            fields.push((
                "declaration_cache",
                object(&[
                    ("total", entry.total.to_string()),
                    ("reused", entry.reused.to_string()),
                    ("rechecked", entry.rechecked.to_string()),
                    ("source", q(entry.source)),
                    ("reason", q(entry.reason)),
                ]),
            ));
        }
        if self.operation == "trial" {
            fields.push(("base_snapshot_id", nullable(self.opts.snapshot.as_deref())));
        }
        let success = code == ExitCode::SUCCESS;
        let outcome =
            status.unwrap_or_else(
                || match (exit_number(code), self.operation, self.authority) {
                    (0, "scan", _) => "scanned",
                    (0, "parse", _) => "parsed",
                    (0, _, Some(a)) if a.is_clean() => "verified",
                    (0, _, Some(_)) => "completed_with_authority",
                    (1, _, _) => "rejected",
                    _ => "failed",
                },
            );
        let verified_scope = matches!(self.operation, "verify" | "trial");
        fields.extend([
            (
                "scope",
                q(if verified_scope {
                    "complete_module_and_dependencies"
                } else {
                    self.operation
                }),
            ),
            ("outcome", q(outcome)),
            ("exit_code", exit_number(code).to_string()),
            ("candidate_id", nullable(candidate)),
            ("cache_mode", q(self.cache_mode.label())),
            ("verification_outcome", nullable(self.verification_outcome)),
            ("export_reads", self.export_reads.to_string()),
            ("certificate_reads", self.certificate_reads.to_string()),
            ("published_modules", self.published_modules.to_string()),
            ("superseded_modules", self.superseded_modules.to_string()),
            ("cache_errors", self.cache_errors.to_string()),
            ("cache_write_errors", self.cache_write_errors.to_string()),
            ("proof_repairs", self.proof_repairs.to_string()),
            ("modules", self.modules.to_string()),
            ("blocked", self.blocked.to_string()),
            ("errors", self.errors.to_string()),
            (
                "truncated",
                (self.errors > MAX_DIAGNOSTICS && !self.ledger()).to_string(),
            ),
            ("module_hits", self.module_hits.to_string()),
            ("dependency_replays", self.dependency_replays.to_string()),
            ("solver_searches", self.solver_searches.to_string()),
            ("obvious_searches", self.obvious_searches.to_string()),
            ("obvious_hits", self.obvious_hits.to_string()),
            ("replay_calls", self.replay_calls.to_string()),
            ("replay_nodes", self.replay_nodes.to_string()),
            (
                "builtin_replay_calls",
                self.builtin_replay_calls.to_string(),
            ),
            (
                "builtin_replay_nodes",
                self.builtin_replay_nodes.to_string(),
            ),
            ("certificate_hits", self.certificate_hits.to_string()),
            ("certificate_errors", self.certificate_errors.to_string()),
            ("proof_hits", self.proof_hits.to_string()),
            ("checked_modules", self.checked_modules.to_string()),
            ("obligations", number(self.obligations)),
            ("live_atp", number(self.live)),
            (
                "pending",
                if verified_scope {
                    number(self.pending)
                } else {
                    "null".into()
                },
            ),
            (
                "authority",
                self.authority.map_or_else(
                    || "null".into(),
                    |a| {
                        object(&[
                            ("source_axioms", a.source_axioms.to_string()),
                            ("omitted", a.omitted.to_string()),
                            ("complete", success.to_string()),
                        ])
                    },
                ),
            ),
            (
                "timing",
                object(&[
                    ("wall_ms", self.start.elapsed().as_millis().to_string()),
                    (
                        "diagnostics_ms",
                        self.diagnostic_time.as_millis().to_string(),
                    ),
                ]),
            ),
        ]);
        println!("{}", object(&fields));
    }
}

pub(crate) fn execute(opts: CliOptions, id: Option<&str>) -> ExitCode {
    let policy = module_pipeline::VerificationPolicy::current();
    #[cfg(feature = "guidance")]
    if let Some(model) = opts.model.clone() {
        let policy = policy.with_guidance(model.guidance());
        let report = opts.store_report;
        let (advised, abstained) = model.counts();
        let code = execute_with_policy(opts, id, &policy);
        if report {
            let (a, b) = model.counts();
            diagnostic!(
                "Guidance: {} policy={} schedules={} abstentions={}",
                model.name(),
                model.mode(),
                a.wrapping_sub(advised),
                b.wrapping_sub(abstained)
            );
        }
        return code;
    }
    execute_with_policy(opts, id, &policy)
}

/// Both candidate discovery and its isolated trial use the same policy.
pub(crate) fn execute_with_policy(
    opts: CliOptions,
    id: Option<&str>,
    policy: &module_pipeline::VerificationPolicy,
) -> ExitCode {
    let operation = if opts.scan_only {
        "scan"
    } else if opts.parse_only {
        "parse"
    } else {
        "verify"
    };
    let mut original = Report::new(&opts, operation, id);
    let code = verify(opts.clone(), &mut original, None, policy);
    original.complete(code, None, None);
    // Trial policy is deliberately separate from discovery and execution.
    let Some(requested) = opts.output.candidate.as_deref() else {
        return code;
    };
    let mut trial = Report::new(&opts, "trial", Some(&original.id));
    let candidate = original
        .candidates
        .iter()
        .find(|c| c.id == requested && Some(&c.snapshot) == opts.output.snapshot.as_ref());
    let (status, trial_code) = if let Some(edit) = candidate.filter(|_| code != ExitCode::SUCCESS) {
        let edit = edit.clone();
        drop(original);
        let trial_code = verify(opts.clone(), &mut trial, Some(&edit), policy);
        let status = if trial_code == ExitCode::SUCCESS
            && trial.authority.is_some_and(AuthoritySummary::is_clean)
        {
            "verified_for_snapshot"
        } else {
            "not_verified"
        };
        (status, trial_code)
    } else {
        trial.error(
            "TRIAL_REFUSED",
            "trial",
            "Candidate not reproduced for this exact snapshot. Run verification again.".into(),
        );
        ("refused", ExitCode::from(2))
    };
    trial.complete(trial_code, Some(status), Some(requested));
    if !opts.output.json {
        diagnostic!(
            "trial {requested}: {status} (original exit {})",
            exit_number(code)
        );
    }
    // A trial never upgrades the original verdict. Refusing a stale request
    // when the new source already succeeds must not signal a successful trial.
    if code == ExitCode::SUCCESS {
        ExitCode::from(2)
    } else {
        code
    }
}
