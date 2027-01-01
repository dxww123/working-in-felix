//! Felix command-line driver (`felix-cli`).
//!
//! Exit codes:
//! - `0`: verification / parsing / scanning succeeded
//! - `1`: rejected input or unresolved obligations
//! - `2`: operational, resource, I/O or kernel replay failure

#[macro_use]
mod terminal;
mod diagnostics;
mod doc_ir;
mod failure;
use failure::Failure;
mod index;
mod module_pipeline;
mod module_schedule;
mod notation;
mod parsing;
mod proof_dump;
mod resources;
mod source_identity;
mod trial;
use source_identity::compute_graph_stamp_key_from_sources;

#[cfg(test)]
use std::collections::HashMap;
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;
#[cfg(test)]
use std::sync::Arc;
use std::time::{Duration, Instant};

use felix_checking::{EscapeKind, ModuleDriver};
use felix_store::{ContentAddressedStore, ContentHash};
use felix_syntax::{
    plan_graph_lexicons, resolve_source_graph, GraphLexiconError, Location, ParseChunkError,
    PlannedModuleLexicon, ResolvedSourceGraph, SourceGraphError,
};
#[cfg(test)]
use felix_syntax::{FelixParser, Lexicon};

mod options;
use options::*;

fn env_flag_enabled(name: &str) -> bool {
    matches!(
        std::env::var(name).ok().as_deref(),
        Some("1" | "true" | "TRUE" | "yes" | "YES")
    )
}

fn profile_enabled() -> bool {
    env_flag_enabled("FELIX_PROFILE")
}

fn keep_going_enabled() -> bool {
    env_flag_enabled("FELIX_KEEP_GOING")
}

fn format_graph_lexicon_error(error: &GraphLexiconError) -> String {
    let fmt_conflict = |conflict: Option<&felix_syntax::LexiconConflictProvenance>| -> String {
        let Some(conflict) = conflict else {
            return String::new();
        };
        let mut sites = Vec::new();
        for src in [conflict.existing.as_ref(), conflict.incoming.as_ref()]
            .into_iter()
            .flatten()
        {
            let formatted = format!(
                "{}:{}:{}",
                clean_path_string(&src.path),
                src.location.line,
                src.location.column
            );
            if !sites.contains(&formatted) {
                sites.push(formatted);
            }
        }
        if sites.is_empty() {
            String::new()
        } else {
            format!(" (declared at {})", sites.join(" and "))
        }
    };
    let conflict_note = fmt_conflict(error.conflict());
    match error {
        GraphLexiconError::Import { path, error, .. } => {
            format!(
                "{}: import error: {error}{conflict_note}",
                clean_path_string(path),
            )
        }
        GraphLexiconError::Adapt { path, error, .. } => {
            format!(
                "{}: syntax declaration error: {error}{conflict_note}",
                clean_path_string(path),
            )
        }
    }
}

mod output_paths;
use output_paths::*;

fn clean_display_path(raw: &str) -> &str {
    raw.strip_prefix(r"\\?\").unwrap_or(raw)
}

fn clean_path_string(path: &std::path::Path) -> String {
    let raw = path.display().to_string();
    clean_display_path(&raw).to_string()
}

fn format_location(fallback_path: &std::path::Path, loc: Option<&Location>) -> String {
    match loc {
        Some(l) => {
            let src: &str = &l.source.label;
            if src.is_empty() || src == "<anonymous>" {
                let fb = fallback_path.display().to_string();
                format!("{}:{}:{}", clean_display_path(&fb), l.line, l.column)
            } else {
                format!("{}:{}:{}", clean_display_path(src), l.line, l.column)
            }
        }
        None => clean_path_string(fallback_path),
    }
}

fn format_source_graph_error(err: &SourceGraphError) -> String {
    match err {
        SourceGraphError::Scan { path, error } => {
            format!(
                "{}:{}:{}: scan error: {}",
                clean_path_string(path),
                error.location.line,
                error.location.column,
                error.message
            )
        }
        SourceGraphError::Io { path, message } => {
            format!("{}: source I/O error: {message}", clean_path_string(path))
        }
        SourceGraphError::ResourceLimit(error) => error.to_string(),
        SourceGraphError::InvalidImport {
            path,
            import,
            message,
        } => {
            format!(
                "{}: invalid \\import{{{import}}}: {message}",
                clean_path_string(path)
            )
        }
        SourceGraphError::ImportCycle(cycle) => {
            let chain: Vec<String> = cycle.iter().map(|p| clean_path_string(p)).collect();
            format!("source import cycle: {}", chain.join(" -> "))
        }
    }
}

fn format_parse_chunk_error(
    path: &std::path::Path,
    block_idx: usize,
    chunk: &[felix_syntax::Located<felix_syntax::Token>],
    err: &ParseChunkError,
) -> String {
    match err {
        ParseChunkError::InvalidSyntax(message) => {
            let where_str = format_location(path, chunk.first().map(|lt| &lt.location));
            format!("{where_str}: {message} in block #{block_idx}")
        }
        ParseChunkError::NoParse(report) => {
            let loc = chunk
                .get(report.position)
                .or_else(|| chunk.last())
                .map(|lt| &lt.location);
            let where_str = format_location(path, loc);
            if report.expected.is_empty() {
                format!("{where_str}: parse error in block #{block_idx}")
            } else {
                let preview: Vec<&str> =
                    report.expected.iter().take(6).map(String::as_str).collect();
                let suffix = if report.expected.len() > 6 {
                    ", ..."
                } else {
                    ""
                };
                format!(
                    "{where_str}: parse error in block #{block_idx} (expected {}{suffix})",
                    preview.join(", ")
                )
            }
        }
        ParseChunkError::ResourceLimit(limit) => {
            let where_str = format_location(path, chunk.first().map(|lt| &lt.location));
            format!("{where_str}: {limit} in block #{block_idx}")
        }
        ParseChunkError::Ambiguous { count } => {
            let loc = chunk.first().map(|lt| &lt.location);
            let where_str = format_location(path, loc);
            format!("{where_str}: ambiguous parse in block #{block_idx} ({count} distinct trees)")
        }
    }
}

fn format_checking_error(
    path: &std::path::Path,
    loc: Option<&Location>,
    err: &felix_checking::CheckingError,
) -> String {
    let where_str = format_location(path, loc);
    format!("{where_str}: checking error: {err:?}")
}

fn render_count(amount: usize, noun: &str) -> String {
    if amount == 1 {
        format!("{amount} {noun}")
    } else {
        format!("{amount} {noun}s")
    }
}

/// Authority used by the entire checked graph, including restored dependencies.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct AuthoritySummary {
    source_axioms: usize,
    omitted: usize,
}

impl AuthoritySummary {
    fn from_escapes(escapes: &[(EscapeKind, Location)]) -> Self {
        let mut counts = Self::default();
        for (kind, _) in escapes {
            match kind {
                EscapeKind::SourceAxiom => counts.source_axioms += 1,
                EscapeKind::Omitted => counts.omitted += 1,
            }
        }
        counts
    }

    fn is_clean(self) -> bool {
        self == Self::default()
    }
}

/// Format the Haskell-aligned direct source authorization summary (`CommandLine.hs:761-806`).
fn format_authorization_summary(escapes: &[(EscapeKind, Location)]) -> String {
    let AuthoritySummary {
        source_axioms,
        omitted,
    } = AuthoritySummary::from_escapes(escapes);
    let mut out = format!(
        "Direct source authorization summary: {}, {}.\n",
        render_count(source_axioms, "source axiom"),
        render_count(omitted, "explicit proof gap"),
    );
    for (kind, loc) in escapes {
        let label = match kind {
            EscapeKind::SourceAxiom => "Source axiom at",
            EscapeKind::Omitted => "Explicit proof gap at",
        };
        out.push_str(&format!(
            "{label} {}:{}:{}\n",
            terminal::Text(clean_display_path(&loc.source.label)),
            loc.line,
            loc.column
        ));
    }
    out
}

/// Bind portable exports, trials and index observations to this exact build.
fn current_binary_fingerprint() -> Vec<u8> {
    static FINGERPRINT: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    FINGERPRINT
        .get_or_init(|| {
            std::env::current_exe()
                .ok()
                .and_then(|path| std::fs::File::open(path).ok())
                .and_then(|mut file| ContentHash::sha256_reader(&mut file).ok())
                .map(|digest| digest.0.to_vec())
                .unwrap_or_default()
        })
        .clone()
}

fn main() -> ExitCode {
    match std::thread::Builder::new()
        .name("felix-main".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_main)
    {
        Ok(handle) => handle.join().unwrap_or_else(|_| {
            diagnostic!("error: internal verification thread panicked");
            ExitCode::from(2)
        }),
        Err(_) => run_main(),
    }
}

fn run_main() -> ExitCode {
    if let Some(code) = index::dispatch() {
        return code;
    }
    if let Some(code) = doc_ir::dispatch_preview() {
        return code;
    }
    let opts = match parse_args() {
        Ok(None) => return ExitCode::SUCCESS,
        Ok(Some(o)) => o,
        Err(msg) => {
            diagnostic!("error: {msg}");
            return ExitCode::from(2);
        }
    };

    diagnostics::execute(opts, None)
}

fn verify(
    mut opts: CliOptions,
    report: &mut diagnostics::Report,
    edit: Option<&trial::Candidate>,
    policy: &module_pipeline::VerificationPolicy,
) -> ExitCode {
    let run_start = Instant::now();
    // The working directory owns the cache, regardless of the input path.
    // Keep the explicit selection separate for the destructive --refresh flag.
    let explicit_store = opts.store_dir.is_some();
    let mode = opts.cache_mode();
    report.cache_mode = mode;
    if !explicit_store && mode.writes() {
        opts.store_dir = Some(module_pipeline::default_store());
    }
    macro_rules! summary {
        ($($arg:tt)*) => {
            if !opts.output.json && edit.is_none() { std::println!($($arg)*); }
        }
    }
    if let Some(dir) = &opts.emit_doc_ir {
        let active_store = opts.store_dir.as_deref().filter(|_| !opts.parse_only);
        let validated = validate_output_dir("--emit-doc-ir", dir, active_store).and_then(|path| {
            if let Some(dump) = &opts.dump_dir {
                ensure_disjoint("--emit-doc-ir", &path, "--dump", dump)?;
            }
            doc_ir::require_new_destination(&path)?;
            Ok(path)
        });
        match validated {
            Ok(path) => opts.emit_doc_ir = Some(path),
            Err(msg) => {
                diagnostic!("error: {msg}");
                return ExitCode::from(2);
            }
        }
    }

    // Check settings before scanning or opening a store.
    let capacity = if opts.scan_only || opts.parse_only {
        None
    } else {
        match module_pipeline::CapacityConfig::configured() {
            Ok(pool) => Some(pool),
            Err(error) => {
                diagnostic!("error: {error}");
                return ExitCode::from(2);
            }
        }
    };

    // Allocate request order before taking the source snapshot, so a slow
    // older check cannot overwrite a later successful submission.
    let store = if let Some(dir) = opts.store_dir.as_deref().filter(|_| mode.writes()) {
        let store = match ContentAddressedStore::open(dir) {
            Ok(store) => store,
            Err(e) => {
                report.store_error(
                    usize::MAX,
                    false,
                    format!("store open error at {}: {e:?}", dir.display()),
                );
                return ExitCode::from(2);
            }
        };
        Some(store)
    } else {
        None
    };
    let refresh = explicit_store && opts.refresh;
    let mut generation = if let Some(store) = store.as_ref().filter(|_| !refresh) {
        match store.begin_verification() {
            Ok(id) => id,
            Err(e) => {
                report.store_error(
                    usize::MAX,
                    true,
                    format!(
                        "store initialization failed at {}: {e:?}",
                        store.root().display()
                    ),
                );
                return ExitCode::from(2);
            }
        }
    } else {
        0
    };
    let scan_start = Instant::now();
    let graph_res = resolve_source_graph(&opts.input);
    let mut graph = match graph_res {
        Ok(g) => g,
        Err(e) => {
            report.graph_error(&e);
            return Failure::graph(&e).exit();
        }
    };
    if let Some(edit) = edit {
        if let Err(message) = trial::apply(&mut graph, policy, edit) {
            report.error("TRIAL_REFUSED", "trial", message);
            return ExitCode::from(2);
        }
    }
    let scan_dur = scan_start.elapsed();

    report.modules = graph.modules.len();
    if opts.scan_only {
        let total_chunks: usize = graph.modules.iter().map(|m| m.scan.chunks.len()).sum();
        summary!(
            "scanned {} module(s), {} formal block(s)",
            graph.modules.len(),
            total_chunks
        );
        return ExitCode::SUCCESS;
    }

    if graph.modules.len() >= (1usize << 31) {
        diagnostic!("source graph exceeds the module identity limit");
        return ExitCode::from(2);
    }

    let parse_workers = opts.workers();
    // Overlap the first sample with graph preparation. A warm graph can
    // decide whether it needs the sampler after prefetching its exports.
    let probe = (capacity.is_some()
        && !mode.reads_exports()
        && module_pipeline::needs_probe(
            graph.modules.len(),
            graph.modules.iter().map(|m| m.source_bytes.len()).sum(),
        ))
    .then(resources::Probe::start);
    if let (true, Some(ir_dir)) = (opts.parse_only, &opts.emit_doc_ir) {
        return match doc_ir::emit_doc_ir_from_graph(graph, ir_dir, parse_workers, report) {
            Ok(summary) => {
                summary!(
                    "emitted doc-ir ({}): {} module(s), {} declaration(s) -> {}",
                    doc_ir::DOC_IR_SCHEMA,
                    summary.modules,
                    summary.declarations,
                    terminal::Text(clean_path_string(ir_dir))
                );
                ExitCode::SUCCESS
            }
            Err(err) => err.emit(Some(report)).exit(),
        };
    }

    let doc_ir_snapshot: Option<Vec<doc_ir::VerifiedModuleSnapshot>> =
        opts.emit_doc_ir.as_ref().map(|_| {
            graph
                .modules
                .iter()
                .map(|m| doc_ir::VerifiedModuleSnapshot {
                    canonical_path: m.canonical_path.clone(),
                    imports: m.imports.clone(),
                    source_hash: ContentHash::sha256(&m.source_bytes),
                })
                .collect()
        });
    let finish_checked_doc_ir = |authority: AuthoritySummary,
                                 report: &mut diagnostics::Report|
     -> ExitCode {
        if let (Some(ir_dir), Some(snap)) = (opts.emit_doc_ir.as_ref(), doc_ir_snapshot.as_ref()) {
            match doc_ir::emit_doc_ir_checked(
                &opts.input,
                snap,
                ir_dir,
                parse_workers,
                authority,
                report,
            ) {
                Ok(summary) => {
                    let status = if authority.is_clean() {
                        "verified"
                    } else {
                        "unverified"
                    };
                    summary!(
                        "emitted {status} doc-ir ({}): {} module(s), {} declaration(s) -> {}",
                        doc_ir::DOC_IR_SCHEMA,
                        summary.modules,
                        summary.declarations,
                        terminal::Text(clean_path_string(ir_dir))
                    );
                }
                Err(err) => return err.emit(Some(report)).exit(),
            }
        }
        ExitCode::SUCCESS
    };

    if let Some(dump_dir) = opts.dump_dir.take() {
        let active_store = opts.store_dir.as_deref();
        match validate_dump_dir(&dump_dir, active_store) {
            Ok(validated) => {
                opts.dump_dir = Some(validated);
            }
            Err(msg) => {
                report.error("DUMP_ERROR", "dump", msg);
                return ExitCode::from(2);
            }
        }
    }

    opts.optional_dumps = opts.optional_dumps.validated(&opts);
    // Explicit destructive refresh waits for successful input validation.
    if let Some(store) = store.as_ref().filter(|_| refresh) {
        match store.refresh().and_then(|()| store.begin_verification()) {
            Ok(id) => generation = id,
            Err(e) => {
                report.store_error(usize::MAX, true, format!("store refresh error: {e:?}"));
                return ExitCode::from(2);
            }
        }
    }
    let tag = policy.tag();
    let module_sources = if opts.parse_only {
        Vec::new()
    } else {
        module_pipeline::prepare_sources(&graph, &tag)
    };
    let mut disk = module_pipeline::DiskPlan::new(&graph, &module_sources, &tag, mode, generation);
    if !opts.parse_only {
        report.bind(&module_sources, policy);
    }
    // Keep only a bounded snapshot for error excerpts, never re-read changed files.
    report.capture(&mut graph);

    let parse_start = Instant::now();

    // Validate imports and retain the syntax relevant to each module's tokens.
    let parse_plans =
        match disk.plan_lexicons(graph, &module_sources, store.as_ref(), parse_workers) {
            Ok(list) => list,
            Err(error) => {
                let failure = Failure::lexicon(&error);
                report.lexicon_error(&error, failure.lexicon_code());
                return failure.exit();
            }
        };
    let module_count = parse_plans.len();
    let elab_progress_global = env_flag_enabled("FELIX_ELAB_PROGRESS");
    if elab_progress_global {
        diagnostic!(
            "[phase1] scan={}ms lexicons={}ms ({} modules)",
            scan_dur.as_millis(),
            parse_start.elapsed().as_millis(),
            module_count
        );
    }

    // Verified exports avoid Earley parsing. Each worker drops its AST after checking.
    if let Some(capacity) = capacity {
        let parse_dur = parse_start.elapsed();
        let result = module_pipeline::run(
            &opts,
            policy,
            capacity,
            probe,
            module_sources,
            disk,
            parse_plans,
            store.as_ref(),
            scan_dur,
            parse_dur,
            run_start,
            report,
        );
        return result.map_or_else(
            |code| code,
            |authority| finish_checked_doc_ir(authority, report),
        );
    }

    let total_blocks = match parsing::count_blocks(parse_plans, parse_workers, report) {
        Ok(n) => n,
        Err(kind) => return kind.exit(),
    };
    summary!("parsed {module_count} module(s), {total_blocks} block(s)");
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests;
