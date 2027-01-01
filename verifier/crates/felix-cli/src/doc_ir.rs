//! Pure-`std` Semantic IR (`felix-doc-ir-v2`) exporter for downstream tools such
//! as `felix-docgen`.
//!
//! Emits `manifest.json`, optional copied `lexicon.tsv`, and one streaming JSON
//! document per module under `modules/<module-id>.json`. Every operator,
//! relation, predicate, structure projection, natural-language phrase
//! (noun/verb/adjective/function), logical connective, quantifier, primitive
//! type, proof rule, explicit proof citation, and bound/free variable is
//! annotated so every formal token supports recursive hover inspection.

mod declarations;
mod definitions;
mod display;
mod expressions;
mod format;
mod json;
mod lists;
mod output;
mod phrases;
mod plan;
mod preview;
mod proofs;
mod render;
mod source;
mod statements;
mod summary;
mod symbols;
mod template;
#[cfg(test)]
mod tests;

use declarations::lower_declaration_block;
use format::*;
pub(crate) use json::quoted;
use json::{write_module_item, JsonWriter};
use source::SourceBlock;
use symbols::*;

use crate::notation::{self, format_math_token, MathHintKind, PhraseKind};
use crate::AuthoritySummary;
pub(crate) use output::require_new_destination;
use output::{open_lexicon, StagingDir};
use plan::{DocPlan, DocSource, Scope};
pub(crate) use preview::dispatch as dispatch_preview;
use render::RenderedModule;
use std::collections::{BTreeSet, HashMap};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use felix_store::ContentHash;
use felix_syntax::abstract_ast::{
    Adj, AdjL, AdjR, AdjectiveLexicalIdentity, AdjectiveLexicalItem, Asm, Block, Bound, Calc,
    CalcQuantifier, Chain, ClaimKind, ConcreteType, Connective, Defn, DefnHead, Expr, FixBinder,
    Formula, Fun, Justification, Marker, NounPhrase, Pattern, Proof, ProofEnd,
    PropositionalConstant, Quantifier, RecursiveClause, RecursiveHead, Relation, Sign,
    SignatureHead, Stmt, StructAggregateEntry, StructApplication, StructNounPhrase, Term,
    TypedExpression, VarSymbol, VerbPhrase,
};
use felix_syntax::{
    display_variable, plan_graph_lexicons, resolve_source_graph, PlannedModuleLexicon,
    ResolvedModule, ResolvedSourceGraph, Token, VariableSuffix,
};

use crate::{clean_path_string, format_graph_lexicon_error, Failure};

pub const DOC_IR_SCHEMA: &str = "felix-doc-ir-v2";
pub const GENERATOR_NAME: &str = "felix-verifier 0.3.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DocIrSummary {
    pub modules: usize,
    pub declarations: usize,
}

#[derive(Debug, Clone)]
pub struct VerifiedModuleSnapshot {
    pub canonical_path: PathBuf,
    pub imports: Vec<PathBuf>,
    pub source_hash: ContentHash,
}

/// Keep source rejections distinct from resource and output errors across
/// worker threads and the staging directory boundary.
pub(super) enum ExportError {
    Reported(Failure),
    Lexicon {
        error: Box<felix_syntax::GraphLexiconError>,
        sources: Vec<(PathBuf, Vec<u8>)>,
    },
    Parse {
        failure: Failure,
        path: PathBuf,
        record: Box<crate::diagnostics::Record>,
    },
    Problem {
        failure: Failure,
        code: &'static str,
        message: String,
    },
}

impl std::fmt::Debug for ExportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Reported(failure) => f.debug_tuple("Reported").field(failure).finish(),
            Self::Lexicon { error, .. } => f.debug_struct("Lexicon").field("error", error).finish(),
            Self::Parse {
                failure,
                path,
                record,
            } => f
                .debug_struct("Parse")
                .field("failure", failure)
                .field("path", path)
                .field("code", &record.code)
                .field("location", &record.proof.location)
                .field("message", &record.message)
                .finish(),
            Self::Problem {
                failure,
                code,
                message,
            } => f
                .debug_struct("Problem")
                .field("failure", failure)
                .field("code", code)
                .field("message", message)
                .finish(),
        }
    }
}

impl ExportError {
    pub(super) fn parse(path: &Path, (failure, record): crate::diagnostics::ParseFailure) -> Self {
        Self::Parse {
            failure,
            path: path.to_path_buf(),
            record,
        }
    }

    fn kind(&self) -> Failure {
        match self {
            Self::Reported(failure)
            | Self::Parse { failure, .. }
            | Self::Problem { failure, .. } => *failure,
            Self::Lexicon { error, .. } => Failure::lexicon(error),
        }
    }

    pub(super) fn emit(self, report: Option<&mut crate::diagnostics::Report>) -> Failure {
        match self {
            Self::Reported(failure) => failure,
            Self::Lexicon { error, sources } => {
                let failure = Failure::lexicon(&error);
                if let Some(report) = report {
                    if report.captured().is_empty() && !sources.is_empty() {
                        report.capture_sources(sources);
                    }
                    report.lexicon_error(&error, failure.lexicon_code());
                } else {
                    diagnostic!("{}", format_graph_lexicon_error(&error));
                }
                failure
            }
            Self::Parse {
                failure,
                path,
                record,
            } => {
                if let Some(report) = report {
                    report.emit(usize::MAX, *record);
                } else {
                    let loc = crate::format_location(&path, record.proof.location.as_ref());
                    if record.message.starts_with(&loc) {
                        diagnostic!("{}", record.message);
                    } else {
                        diagnostic!("{loc}: {}", record.message);
                    }
                }
                failure
            }
            Self::Problem {
                failure,
                code,
                message,
            } => {
                if let Some(report) = report {
                    report.error(code, "doc_ir", message);
                } else {
                    diagnostic!("{message}");
                }
                failure
            }
        }
    }
}

impl From<String> for ExportError {
    fn from(message: String) -> Self {
        Self::Problem {
            failure: Failure::Failed,
            code: "DOC_IR",
            message,
        }
    }
}

/// Emit `felix-doc-ir-v2` directly from an already-resolved source graph whose
/// `source_bytes` are still intact (used by `--parseonly --emit-doc-ir`).
pub fn emit_doc_ir_from_graph(
    graph: ResolvedSourceGraph,
    out_dir: &Path,
    worker_count: usize,
    report: &mut crate::diagnostics::Report,
) -> Result<DocIrSummary, ExportError> {
    emit_inner(graph, out_dir, None, worker_count, report)
}

/// Re-resolve the source graph and bind the checker outcome to the exact input snapshot.
pub fn emit_doc_ir_checked(
    entry_input: &Path,
    expected: &[VerifiedModuleSnapshot],
    out_dir: &Path,
    worker_count: usize,
    authority: AuthoritySummary,
    report: &mut crate::diagnostics::Report,
) -> Result<DocIrSummary, ExportError> {
    let graph = verified_graph(entry_input, expected)?;
    emit_inner(graph, out_dir, Some(authority), worker_count, report)
}

fn verified_graph(
    entry_input: &Path,
    expected: &[VerifiedModuleSnapshot],
) -> Result<ResolvedSourceGraph, String> {
    let graph = resolve_source_graph(entry_input)
        .map_err(|e| format!("doc-ir re-scan failed after verification: {e:?}"))?;
    if graph.modules.len() != expected.len() {
        return Err(format!(
            "source graph changed during verification (expected {} module(s), found {})",
            expected.len(),
            graph.modules.len()
        ));
    }
    for (module, snap) in graph.modules.iter().zip(expected.iter()) {
        if module.canonical_path != snap.canonical_path {
            return Err(format!(
                "source graph order changed during verification at {}",
                clean_path_string(&module.path)
            ));
        }
        if module.imports != snap.imports {
            return Err(format!(
                "source imports changed during verification at {}",
                clean_path_string(&module.path)
            ));
        }
        let actual_hash = ContentHash::sha256(&module.source_bytes);
        if actual_hash != snap.source_hash {
            return Err(format!(
                "source file modified after verification: {}",
                clean_path_string(&module.path)
            ));
        }
    }
    Ok(graph)
}

#[derive(Debug, Clone)]
struct ManifestModuleEntry {
    id: String,
    path: String,
    file: String,
    title: String,
    is_prelude: bool,
    declarations: usize,
    imports: Vec<String>,
}

/// A mounted library may import siblings (e.g. library/ and support/).
/// Use their common root for IDs, but keep the lexicon anchored at the prelude.
fn module_root(modules: &[ResolvedModule]) -> Result<&Path, String> {
    let mut root = modules
        .first()
        .and_then(|m| m.canonical_path.parent())
        .ok_or("doc-ir requires a module with a parent directory")?;
    for module in &modules[1..] {
        while !module.canonical_path.starts_with(root) {
            root = root.parent().ok_or("doc-ir modules have no common root")?;
        }
    }
    Ok(root)
}

/// Plan the complete namespace before creating output. Keep the v1 IDs readable
/// and reject aliases, including those that collide on case-insensitive volumes.
fn module_rel_paths<'a>(
    paths: impl Iterator<Item = &'a Path>,
    lib_root: &Path,
) -> Result<Vec<(String, String)>, String> {
    let mut seen = HashMap::new();
    paths
        .map(|canonical| {
            let invalid = || {
                format!(
                    "invalid doc-ir module path: {}",
                    clean_path_string(canonical)
                )
            };
            let rel = canonical.strip_prefix(lib_root).map_err(|_| invalid())?;
            let mut parts = Vec::new();
            for comp in rel.components() {
                let Component::Normal(seg) = comp else {
                    return Err(invalid());
                };
                let seg = seg.to_str().ok_or_else(invalid)?;
                if seg.contains(['\\', ':']) || seg.ends_with(['.', ' ']) {
                    return Err(invalid());
                }
                parts.push(seg);
            }
            let tex_path = parts.join("/");
            let name = parts.last_mut().ok_or_else(invalid)?;
            if let Some((stem, ext)) = name.rsplit_once('.') {
                if ext.eq_ignore_ascii_case("tex") {
                    if matches!(stem, "" | "." | "..") {
                        return Err(invalid());
                    }
                    *name = stem;
                }
            }
            let id = parts.join("/");
            if let Some(previous) = seen.insert(id.to_lowercase(), canonical) {
                return Err(format!(
                    "duplicate doc-ir module identity {id:?}: {} and {}",
                    clean_path_string(previous),
                    clean_path_string(canonical)
                ));
            }
            Ok((id, tex_path))
        })
        .collect()
}

fn emit_inner(
    graph: ResolvedSourceGraph,
    destination: &Path,
    authority: Option<AuthoritySummary>,
    worker_count: usize,
    report: &mut crate::diagnostics::Report,
) -> Result<DocIrSummary, ExportError> {
    let root = module_root(&graph.modules)?;
    let lib_root = graph
        .modules
        .iter()
        .find(|m| m.is_prelude)
        .and_then(|m| m.canonical_path.parent())
        .unwrap_or(root);
    let lexicon =
        open_lexicon(lib_root).map_err(|e| format!("cannot open library lexicon.tsv: {e}"))?;
    let plan = DocPlan::new(graph, Scope::Graph)?;
    let staging = StagingDir::new(destination)?;
    let out_dir = staging.path();
    let lexicon_file = if let Some(mut source) = lexicon {
        let mut target = File::create_new(out_dir.join("lexicon.tsv"))
            .map_err(|e| format!("cannot create doc-ir lexicon.tsv: {e}"))?;
        io::copy(&mut source, &mut target).map_err(|e| format!("cannot copy lexicon.tsv: {e}"))?;
        Some("lexicon.tsv")
    } else {
        None
    };
    let entry_module = plan.sources.last().expect("entry module").id.clone();
    let modules = emit_modules(plan, out_dir, authority, worker_count, report)?;
    let declarations = modules.iter().map(|m| m.declarations).sum();
    write_manifest(
        out_dir,
        authority,
        &entry_module,
        lexicon_file,
        declarations,
        &modules,
    )?;
    staging.publish()?;
    Ok(DocIrSummary {
        modules: modules.len(),
        declarations,
    })
}

fn emit_modules(
    plan: DocPlan,
    out_dir: &Path,
    authority: Option<AuthoritySummary>,
    worker_count: usize,
    report: &mut crate::diagnostics::Report,
) -> Result<Vec<ManifestModuleEntry>, ExportError> {
    let DocPlan {
        graph_id,
        mut sources,
        plans,
        ..
    } = plan;
    let mut exports = SymbolExports::new(&sources);
    let mut manifest = Vec::with_capacity(sources.len());
    let mut imported_templates = Vec::new();
    let wave_size = worker_count.clamp(1, 8) * 16;
    let mut plans = plans.into_iter();
    let mut failures = crate::parsing::Failures::new();
    for start in (0..sources.len()).step_by(wave_size) {
        let parsed = crate::parsing::batch(
            plans.by_ref().take(wave_size),
            worker_count,
            |offset, plan, blocks| {
                let text = &sources[start + offset].text;
                // Checked exports re-read a byte-identical, already linted graph.
                if authority.is_none() {
                    let issues = crate::notation::lint(text, plan.scan(), &blocks);
                    if !issues.is_empty() {
                        return Err(issues);
                    }
                }
                Ok(source::locate_blocks(text, plan.scan(), blocks))
            },
        );
        for (offset, result) in parsed.into_iter().enumerate() {
            let owner = start + offset;
            let source_text = std::mem::take(&mut sources[owner].text);
            let module = &sources[owner];
            let blocks = match result {
                Err(error) => {
                    failures.record(error, |record| {
                        report.emit_source(
                            owner,
                            record,
                            Some((&module.canonical_path, &source_text)),
                        );
                    });
                    continue;
                }
                Ok(Err(issues)) => {
                    failures.notation(issues, |record| {
                        report.emit_source(
                            owner,
                            record,
                            Some((&module.canonical_path, &source_text)),
                        );
                    });
                    continue;
                }
                Ok(Ok(blocks)) => blocks?,
            };
            // Keep parsing later waves for severity and diagnostics. No staged
            // output can be published once a module has failed.
            if failures.kind().is_some() {
                continue;
            }
            let mut syms = exports.imports(module);
            let imports = module.import_ids(&sources);
            let rendered = RenderedModule::lower(
                module,
                imports,
                &source_text,
                &blocks,
                &mut syms,
                (owner + 1 == sources.len()).then_some(graph_id.as_str()),
            );
            match rendered {
                Ok(mut module) => {
                    exports.retain(owner, syms);
                    if owner + 1 == sources.len() {
                        module.complete_entry(std::mem::take(&mut imported_templates));
                    } else {
                        imported_templates.extend_from_slice(&module.templates);
                    }
                    manifest.push(module.stage(out_dir, authority)?);
                }
                Err(error) => failures.merge(error.kind(), || {
                    error.emit(Some(report));
                }),
            }
        }
    }
    match failures.kind() {
        Some(failure) => Err(ExportError::Reported(failure)),
        None => Ok(manifest),
    }
}

fn write_manifest(
    out_dir: &Path,
    authority: Option<AuthoritySummary>,
    entry_module: &str,
    lexicon_file: Option<&str>,
    total_declarations: usize,
    modules: &[ManifestModuleEntry],
) -> Result<(), String> {
    let manifest_path = out_dir.join("manifest.json");
    let file = File::create_new(&manifest_path).map_err(|e| {
        format!(
            "failed to create {}: {e}",
            clean_path_string(&manifest_path)
        )
    })?;
    let mut w = JsonWriter::new(BufWriter::new(file));
    let res = (|| -> io::Result<()> {
        w.raw("{")?;
        w.kv_str("schema", DOC_IR_SCHEMA, true)?;
        w.kv_str("generator", GENERATOR_NAME, false)?;
        w.authority(authority)?;
        w.kv_str("entry_module", entry_module, false)?;
        display::write(&mut w, &display::primitives(None))?;
        w.raw(",\"lexicon_file\":")?;
        match lexicon_file {
            Some(lf) => w.str(lf)?,
            None => w.raw("null")?,
        }
        w.raw(",\"stats\":{\"modules\":")?;
        w.usize(modules.len())?;
        w.raw(",\"declarations\":")?;
        w.usize(total_declarations)?;
        w.raw("},\"modules\":[")?;
        for (idx, m) in modules.iter().enumerate() {
            if idx > 0 {
                w.raw(",")?;
            }
            w.raw("{")?;
            w.kv_str("id", &m.id, true)?;
            w.kv_str("path", &m.path, false)?;
            w.kv_str("file", &m.file, false)?;
            w.kv_str("title", &m.title, false)?;
            w.kv_bool("is_prelude", m.is_prelude, false)?;
            w.kv_usize("declarations", m.declarations, false)?;
            w.raw(",\"imports\":[")?;
            for (i_idx, imp) in m.imports.iter().enumerate() {
                if i_idx > 0 {
                    w.raw(",")?;
                }
                w.str(imp)?;
            }
            w.raw("]}")?;
        }
        w.raw("]}\n")?;
        w.flush()
    })();
    res.map_err(|e| format!("failed to write {}: {e}", clean_path_string(&manifest_path)))
}

// ============================================================================
// DocNode / ProofStep / Scoped Variable IR model
// ============================================================================

#[derive(Debug, Clone)]
struct VarInfoIr {
    id: String,
    name: String,
    role: &'static str,
    scope_desc: Vec<DocNode>,
}

#[derive(Debug, Clone)]
enum DocNode {
    Txt(String),
    Kw {
        text: String,
        target: Option<&'static str>,
    },
    Var {
        base: String,
        sub: Option<String>,
        primes: usize,
        vid: Option<String>,
    },
    Num(String),
    Sym {
        text: String,
        target: Option<&'static str>,
    },
    Type(String),
    Math(Vec<DocNode>),
    Grp(Vec<DocNode>),
    DeclarationList(Vec<DocNode>),
    ConjunctionList {
        ordered: bool,
        children: Vec<DocNode>,
    },
    Fence {
        left: String,
        right: String,
        target: Option<&'static str>,
        children: Vec<DocNode>,
    },
    /// Set comprehension / replacement `{ lhs | rhs }` so downstream renderers
    /// can wrap long prose predicates naturally without vertically stretching braces.
    SetComp {
        target: &'static str,
        lhs: Vec<DocNode>,
        rhs: Vec<DocNode>,
    },
    /// The only nodes that may be replaced by a notation template.
    MathHint {
        kind: MathHintKind,
        marker: String,
        fallback: String,
        target: Option<String>,
        neg: bool,
        self_head: bool,
        args: Vec<Vec<DocNode>>,
    },
    /// English has one authoritative tree, including any nested math.
    Phrase {
        kind: PhraseKind,
        marker: String,
        children: Vec<DocNode>,
        target: Option<String>,
        neg: bool,
        self_head: bool,
        plural: bool,
    },
    Ref {
        target: Option<String>,
        kind: &'static str,
        label: Option<String>,
        self_head: bool,
        children: Vec<DocNode>,
    },
    Cite {
        label: String,
        target: Option<String>,
    },
}

#[derive(Debug, Clone)]
struct CalcRowIr {
    lhs: Vec<DocNode>,
    rel: Vec<DocNode>,
    rhs: Vec<DocNode>,
    just: Vec<DocNode>,
}

#[derive(Debug, Clone)]
enum ProofStepIr {
    Para(Vec<DocNode>),
    Sub {
        head: Vec<DocNode>,
        steps: Vec<ProofStepIr>,
    },
    Calc {
        head: Vec<DocNode>,
        rows: Vec<CalcRowIr>,
    },
    Omitted,
}

#[derive(Debug, Clone)]
struct SubDeclIr {
    id: String,
    marker: String,
    kind: &'static str,
    statement: Vec<DocNode>,
}

#[derive(Debug, Clone)]
struct DeclIr {
    id: String,
    heads: Vec<notation::Head>,
    marker: String,
    kind: &'static str,
    title: Option<String>,
    line: usize,
    statement: Vec<DocNode>,
    proof: Vec<ProofStepIr>,
    has_proof: bool,
    statement_refs: BTreeSet<String>,
    proof_refs: BTreeSet<String>,
    source_tex: String,
    proof_source_tex: Option<String>,
    sub_decls: Vec<SubDeclIr>,
    vars: Vec<VarInfoIr>,
}

#[derive(Debug, Clone)]
enum ModuleItemIr {
    Heading {
        level: u8,
        id: String,
        text: String,
        line: usize,
    },
    Narrative {
        text: String,
        line: usize,
    },
    Decl(Box<DeclIr>),
}

// ============================================================================
// Scoped variable tracker (enables bvar/fvar/param hover + same-var highlight)
// ============================================================================

#[derive(Debug, Default)]
struct VarTracker {
    entries: Vec<VarInfoIr>,
    scopes: Vec<HashMap<String, String>>,
    free_vars: HashMap<String, String>,
}

impl VarTracker {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            scopes: vec![HashMap::new()],
            free_vars: HashMap::new(),
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    fn bind(&mut self, var: &VarSymbol, role: &'static str, scope_desc: Vec<DocNode>) -> String {
        let key = var.name_key();
        let vid = format!("v{}", self.entries.len() + 1);
        let pretty = felix_syntax::render_variable_text(&key);
        self.entries.push(VarInfoIr {
            id: vid.clone(),
            name: pretty,
            role,
            scope_desc,
        });
        if let Some(top) = self.scopes.last_mut() {
            top.insert(key, vid.clone());
        }
        vid
    }

    fn lookup_or_free(&mut self, var: &VarSymbol) -> String {
        let key = var.name_key();
        for scope in self.scopes.iter().rev() {
            if let Some(vid) = scope.get(&key) {
                return vid.clone();
            }
        }
        if let Some(vid) = self.free_vars.get(&key) {
            return vid.clone();
        }
        let vid = format!("v{}", self.entries.len() + 1);
        let pretty = felix_syntax::render_variable_text(&key);
        self.entries.push(VarInfoIr {
            id: vid.clone(),
            name: pretty,
            role: "Implicit parameter",
            scope_desc: vec![
                DocNode::Txt("Implicitly quantified set variable of type ".to_string()),
                DocNode::Type("Set".to_string()),
                DocNode::Txt(".".to_string()),
            ],
        });
        self.free_vars.insert(key, vid.clone());
        vid
    }

    fn append_assumption_note(&mut self, var_key: &str, note: Vec<DocNode>) {
        let vid = self
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.get(var_key))
            .or_else(|| self.free_vars.get(var_key))
            .cloned();
        let Some(vid) = vid else { return };
        if let Some(entry) = self.entries.iter_mut().find(|e| e.id == vid) {
            // Only attach concise first assumption note to avoid bloat.
            if entry.scope_desc.len() <= 8 {
                entry.scope_desc.push(DocNode::Txt(" ".to_string()));
                entry.scope_desc.extend(note);
            }
        }
    }
}

fn plain_var_node(var: &VarSymbol, vid: Option<String>) -> DocNode {
    let raw = var.name_key();
    let disp = display_variable(&raw);
    let (sub, primes) = match disp.suffix {
        None => (None, 0),
        Some(VariableSuffix::Ticks(n)) => (None, n),
        Some(VariableSuffix::Subscript(s)) => {
            let trimmed = s.trim_end_matches('\'');
            let p = s.len() - trimmed.len();
            let sub_opt = if trimmed.is_empty() {
                None
            } else {
                Some(trimmed.to_string())
            };
            (sub_opt, p)
        }
    };
    DocNode::Var {
        base: disp.base_text,
        sub,
        primes,
        vid,
    }
}

fn kw(text: impl Into<String>, target: &'static str) -> DocNode {
    DocNode::Kw {
        text: text.into(),
        target: Some(target),
    }
}

fn sym(text: impl Into<String>, target: Option<&'static str>) -> DocNode {
    DocNode::Sym {
        text: text.into(),
        target,
    }
}

// ============================================================================
// AST -> DocNode lowering
// ============================================================================

// Allow a full elaboration path (128 nested expressions) inside a proof
// (16 levels), plus statement wrappers. Flat steps and links cost no depth.
const MAX_DOC_NESTING: usize = 160;

struct LowerCtx<'a> {
    syms: &'a ModuleSymbols,
    self_id: &'a str,
    refs: &'a mut BTreeSet<String>,
    vars: &'a mut VarTracker,
    lists: &'a [lists::List],
    spellings: &'a HashMap<String, String>,
    remaining: Option<usize>,
}

impl<'a> LowerCtx<'a> {
    fn run<T>(
        syms: &'a ModuleSymbols,
        self_id: &'a str,
        refs: &'a mut BTreeSet<String>,
        vars: &'a mut VarTracker,
        source: &'a SourceBlock,
        lower: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, ExportError> {
        let mut ctx = Self {
            syms,
            self_id,
            refs,
            vars,
            lists: &source.lists,
            spellings: &source.spellings,
            remaining: Some(MAX_DOC_NESTING),
        };
        let value = lower(&mut ctx);
        if ctx.remaining.is_none() {
            return Err(ExportError::Problem {
                failure: Failure::Failed,
                code: "DOC_IR_LIMIT",
                message: format!(
                    "{self_id}: doc-ir nesting limit exceeded (maximum {MAX_DOC_NESTING})"
                ),
            });
        }
        Ok(value)
    }

    // None is sticky until run rejects this block. Unwind through the usual
    // scope cleanup, without copying or publishing incomplete subtrees.
    fn nested<T: Default>(&mut self, lower: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.remaining;
        self.remaining = saved.and_then(|depth| depth.checked_sub(1));
        if self.remaining.is_none() {
            return T::default();
        }
        let value = lower(self);
        if self.remaining.is_none() {
            return T::default();
        }
        self.remaining = saved;
        value
    }

    fn record_ref(&mut self, resolved: Option<&str>) -> Option<String> {
        let target = resolved?;
        if target != self.self_id && !target.starts_with("builtin#") {
            self.refs.insert(target.to_string());
        }
        Some(target.to_string())
    }

    fn var_ref_node(&mut self, var: &VarSymbol) -> DocNode {
        let vid = self.vars.lookup_or_free(var);
        plain_var_node(var, Some(vid))
    }

    fn var_ref_math(&mut self, var: &VarSymbol) -> DocNode {
        DocNode::Math(vec![self.var_ref_node(var)])
    }

    fn bind_var_node(
        &mut self,
        var: &VarSymbol,
        role: &'static str,
        desc: Vec<DocNode>,
    ) -> DocNode {
        let vid = self.vars.bind(var, role, desc);
        plain_var_node(var, Some(vid))
    }

    fn bind_var_math(
        &mut self,
        var: &VarSymbol,
        role: &'static str,
        desc: Vec<DocNode>,
    ) -> DocNode {
        DocNode::Math(vec![self.bind_var_node(var, role, desc)])
    }

    fn bind_vars_with_bound(
        &mut self,
        vars: &[VarSymbol],
        bound: &Bound,
        role: &'static str,
    ) -> Vec<DocNode> {
        let bound_nodes = self.lower_bound_math(bound);
        let mut out = Vec::new();
        for (i, v) in vars.iter().enumerate() {
            if i > 0 {
                out.push(sym(",", None));
            }
            let desc = if bound_nodes.is_empty() {
                vec![DocNode::Math(vec![
                    plain_var_node(v, None),
                    sym(":", Some("builtin#type_ann")),
                    DocNode::Type("Set".to_string()),
                ])]
            } else {
                let mut m = vec![plain_var_node(v, None)];
                m.extend(bound_nodes.clone());
                vec![DocNode::Math(m)]
            };
            out.push(self.bind_var_node(v, role, desc));
        }
        out.extend(bound_nodes);
        out
    }

    fn bind_vars_with_type(
        &mut self,
        vars: &[VarSymbol],
        ty: &ConcreteType,
        role: &'static str,
    ) -> Vec<DocNode> {
        let ty_str = Self::format_type(ty);
        let mut out = Vec::new();
        for (i, v) in vars.iter().enumerate() {
            if i > 0 {
                out.push(sym(",", None));
            }
            let desc = vec![DocNode::Math(vec![
                plain_var_node(v, None),
                sym(":", Some("builtin#type_ann")),
                DocNode::Type(ty_str.clone()),
            ])];
            out.push(self.bind_var_node(v, role, desc));
        }
        out.push(sym(":", Some("builtin#type_ann")));
        out.push(DocNode::Type(ty_str));
        out
    }

    fn format_type(mut ty: &ConcreteType) -> String {
        let mut out = String::new();
        let mut pending = Vec::new();
        loop {
            match ty {
                ConcreteType::Prop => out.push_str("Prop"),
                ConcreteType::Set => out.push_str("Set"),
                ConcreteType::Arrow(dom, cod) => {
                    let wrap = matches!(dom.as_ref(), ConcreteType::Arrow(_, _));
                    if wrap {
                        out.push('(');
                    }
                    pending.push((cod.as_ref(), wrap));
                    ty = dom;
                    continue;
                }
            }
            let Some((cod, wrap)) = pending.pop() else {
                return out;
            };
            out.push_str(if wrap { ") → " } else { " → " });
            ty = cod;
        }
    }
}

/// Formal blocks and intervening prose arrive in source order. Each proof is
/// attached to the preceding declaration, independent of their physical lines.
fn lower_module(
    mod_id: &str,
    is_prelude: bool,
    source_text: &str,
    blocks: &[SourceBlock],
    syms: &mut ModuleSymbols,
) -> Result<(Vec<ModuleItemIr>, usize), ExportError> {
    let mut items = Vec::new();
    let mut trackers: Vec<(usize, VarTracker)> = Vec::new();
    // Primitive operators are available before their first presentation.
    // Resolve just these anchors up front (e.g. powersets in the universe laws).
    if is_prelude {
        for item in blocks {
            if let Block::Claim { marker, .. } | Block::Axiom { marker, .. } = &item.block {
                if PRELUDE_ALIASES.iter().any(|(_, label)| *label == marker.0) {
                    register_marker(mod_id, &marker.0, syms);
                }
            }
        }
        register_prelude_builtin_aliases(mod_id, syms);
    }
    let mut cursor = source::content_start(source_text);
    let mut line = 1;
    for source in blocks {
        let SourceBlock {
            block,
            span,
            end_line,
            ..
        } = source;
        source::append_prose(&source_text[cursor..span.start], line, &mut items);
        let tex = &source_text[span.clone()];
        cursor = span.end;
        line = *end_line;

        if let Block::Proof { proof, .. } = block {
            if let Some((idx, tracker)) = trackers.last_mut() {
                let ModuleItemIr::Decl(prev) = &mut items[*idx] else {
                    unreachable!("declaration index")
                };
                let mut steps = Vec::new();
                tracker.push_scope();
                LowerCtx::run(
                    syms,
                    &prev.id,
                    &mut prev.proof_refs,
                    tracker,
                    source,
                    |ctx| ctx.lower_proof(proof, &mut steps),
                )?;
                tracker.pop_scope();
                prev.proof = steps;
                prev.has_proof = true;
                prev.proof_source_tex = Some(tex.to_owned());
            }
            continue;
        }
        register_block_symbols(mod_id, block, syms);
        let (decl, tracker) = lower_declaration_block(mod_id, source, syms, tex)?;
        trackers.push((items.len(), tracker));
        items.push(ModuleItemIr::Decl(Box::new(decl)));
    }
    source::append_prose(&source_text[cursor..], line, &mut items);
    source::assign_heading_ids(&mut items).map_err(|message| ExportError::Problem {
        failure: Failure::Rejected,
        code: "DUPLICATE_HEADING_ID",
        message: format!("{mod_id}: {message}"),
    })?;
    let count = trackers.len();
    for (idx, tracker) in trackers {
        let ModuleItemIr::Decl(decl) = &mut items[idx] else {
            unreachable!("declaration index")
        };
        decl.vars = tracker.entries;
    }
    Ok((items, count))
}

fn module_title(items: &[ModuleItemIr], tex_path: &str) -> String {
    items
        .iter()
        .find_map(|item| match item {
            ModuleItemIr::Heading { text, .. } => Some(text.clone()),
            _ => None,
        })
        .unwrap_or_else(|| tex_path.to_string())
}
