//! Consumes a Felix Doc IR directory and writes a self-contained static
//! website with sharded JSON chunks powering arbitrary-depth recursive popovers.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::builtins::{build_builtin_entries, BuiltinEntry};
use crate::json::{parse_json, write_json_str, JsonValue};
use crate::lexicon::RenderLexicon;
use crate::render::{
    escape_attr, escape_html, kind_slug, render_narrative_text, render_nodes, render_proof_steps,
};


const VIEWER_CSS: &str = include_str!("../assets/viewer.css");
const VIEWER_JS: &str = include_str!("../assets/viewer.js");

pub const EXPECTED_SCHEMA: &str = "felix-doc-ir-v2";
const LEGACY_SCHEMA: &str = "felix-doc-ir-v1";

#[derive(Debug, Clone)]
pub struct BuildConfig {
    pub ir_dir: PathBuf,
    pub out_dir: PathBuf,
    pub lexicon_override: Option<PathBuf>,
    pub title: String,
    pub chunk_size: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildSummary {
    pub modules: usize,
    pub declarations: usize,
    pub chunks: usize,
    pub lexicon_entries: usize,
    pub status: VerificationStatus,
}

/// Felix reports one result for the entry module and its entire dependency graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerificationStatus {
    Verified,
    CompletedWithAuthority {
        source_axioms: usize,
        omitted_proofs: usize,
    },
    ParseOnly,
}

impl VerificationStatus {
    fn from_ir(value: &JsonValue) -> Result<Self, &'static str> {
        let verified = match value.get("verified") {
            Some(JsonValue::Bool(flag)) => *flag,
            // Older archives can omit the flag. Never infer clean verification.
            None if value.get("graph_authority").is_none() => false,
            _ => return Err("expected a boolean 'verified' flag"),
        };
        let Some(authority) = value.get("graph_authority") else {
            return Ok(if verified {
                Self::Verified
            } else {
                Self::ParseOnly
            });
        };
        let source_axioms = authority
            .get_usize("source_axioms")
            .ok_or("invalid graph_authority.source_axioms")?;
        let omitted_proofs = authority
            .get_usize("omitted_proofs")
            .ok_or("invalid graph_authority.omitted_proofs")?;
        if verified || (source_axioms == 0 && omitted_proofs == 0) {
            return Err("inconsistent 'verified' and 'graph_authority' fields");
        }
        Ok(Self::CompletedWithAuthority {
            source_axioms,
            omitted_proofs,
        })
    }

    fn key(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::CompletedWithAuthority { .. } => "completed_with_authority",
            Self::ParseOnly => "parse_only",
        }
    }

    fn counts(self) -> Option<String> {
        let Self::CompletedWithAuthority {
            source_axioms,
            omitted_proofs,
        } = self
        else {
            return None;
        };
        Some(format!(
            "{source_axioms} source axiom{} · {omitted_proofs} omitted proof{}",
            if source_axioms == 1 { "" } else { "s" },
            if omitted_proofs == 1 { "" } else { "s" }
        ))
    }

    pub fn summary(self) -> String {
        match self.counts() {
            Some(counts) => format!("{} · {counts}", self.key()),
            None => self.key().replace('_', "-"),
        }
    }

    fn badge(self) -> &'static str {
        match self {
            Self::Verified => {
                r#"<span class="flx-badge flx-badge-verified" title="Exported after formal verification">Verified</span>"#
            }
            Self::CompletedWithAuthority { .. } => {
                r#"<span class="flx-badge flx-badge-authority" title="Verification depends on source axioms or omitted proofs">Completed with authority</span>"#
            }
            Self::ParseOnly => {
                r#"<span class="flx-badge flx-badge-parsed" title="Exported without proof checking">Parse-only</span>"#
            }
        }
    }

    fn authority_note(self) -> String {
        self.counts()
            .map(|counts| {
                format!(
                    r#"<div class="flx-authority-note">Entire dependency graph · {counts}</div>"#
                )
            })
            .unwrap_or_default()
    }
}

#[derive(Debug, Clone)]
struct ModuleMeta {
    id: String,
    path: String,
    file: String,
    title: String,
    is_prelude: bool,
    declarations: usize,
    imports: Vec<String>,
}

#[derive(Debug, Clone)]
struct RenderedVar {
    id: String,
    name: String,
    role: String,
    desc_html: String,
}

#[derive(Debug, Clone)]
struct RenderedDecl {
    id: String,
    marker: String,
    kind: String,
    title: Option<String>,
    module_id: String,
    module_path: String,
    line: usize,
    statement_html: String,
    proof_html: Option<String>,
    source_tex: String,
    proof_source_tex: Option<String>,
    statement_refs: Vec<String>,
    proof_refs: Vec<String>,
    vars: Vec<RenderedVar>,
}

#[derive(Debug, Clone)]
enum RenderedItem {
    Heading {
        level: u8,
        id: String,
        text: String,
    },
    Narrative {
        text: String,
    },
    Decl(Box<RenderedDecl>),
}

#[derive(Debug, Clone)]
struct ManifestDeclEntry {
    chunk: String,
    kind: String,
    marker: String,
    title: String,
    module_id: String,
}

pub fn build_site(cfg: &BuildConfig) -> Result<BuildSummary, String> {
    let manifest_path = cfg.ir_dir.join("manifest.json");
    let manifest_raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read {}: {e}", manifest_path.display()))?;
    let manifest_json = parse_json(&manifest_raw)
        .map_err(|e| format!("invalid {}: {e}", manifest_path.display()))?;

    let schema = manifest_json.get_str("schema").unwrap_or("");
    if !matches!(schema, EXPECTED_SCHEMA | LEGACY_SCHEMA) {
        return Err(format!(
            "unsupported IR schema '{schema}' (expected '{EXPECTED_SCHEMA}' or '{LEGACY_SCHEMA}')"
        ));
    }
    let status = VerificationStatus::from_ir(&manifest_json)
        .map_err(|e| format!("invalid {}: {e}", manifest_path.display()))?;
    let generator = manifest_json
        .get_str("generator")
        .unwrap_or("felix-verifier")
        .to_string();
    let entry_module = manifest_json
        .get_str("entry_module")
        .unwrap_or("")
        .to_string();

    // Language syntax has no library module. A manifest with a template
    // snapshot is self-contained, even when that snapshot is empty.
    let mut lexicon = if let Some(rules) = manifest_json.get_array("render_templates") {
        let mut lex = RenderLexicon::default();
        lex.index_templates("builtin", rules);
        lex
    } else if let Some(override_path) = &cfg.lexicon_override {
        RenderLexicon::load_file(override_path)?
    } else if let Some(rel) = manifest_json.get_str("lexicon_file") {
        let p = cfg.ir_dir.join(rel);
        if p.is_file() {
            RenderLexicon::load_file(&p)?
        } else {
            RenderLexicon::default()
        }
    } else {
        RenderLexicon::default()
    };

    let mod_vals = manifest_json
        .get_array("modules")
        .ok_or("manifest.json missing 'modules' array")?;
    let mut modules: Vec<ModuleMeta> = Vec::with_capacity(mod_vals.len());
    let mut imported_by: HashMap<String, Vec<String>> = HashMap::new();
    for mv in mod_vals {
        let id = mv
            .get_str("id")
            .ok_or("module entry missing 'id'")?
            .to_string();
        let path = mv.get_str("path").unwrap_or(&id).to_string();
        let file = mv
            .get_str("file")
            .ok_or("module entry missing 'file'")?
            .to_string();
        let title = mv.get_str("title").unwrap_or(&path).to_string();
        let is_prelude = mv.get_bool("is_prelude").unwrap_or(false);
        let declarations = mv.get_usize("declarations").unwrap_or(0);
        let imports: Vec<String> = mv
            .get_array("imports")
            .unwrap_or(&[])
            .iter()
            .filter_map(|v| v.as_str().map(ToString::to_string))
            .collect();
        for dep in &imports {
            imported_by.entry(dep.clone()).or_default().push(id.clone());
        }
        modules.push(ModuleMeta {
            id,
            path,
            file,
            title,
            is_prelude,
            declarations,
            imports,
        });
    }
    for list in imported_by.values_mut() {
        list.sort();
        list.dedup();
    }

    // Prepare output directories.
    fs::create_dir_all(cfg.out_dir.join("assets"))
        .map_err(|e| format!("failed to create assets dir: {e}"))?;
    fs::create_dir_all(cfg.out_dir.join("data/chunks"))
        .map_err(|e| format!("failed to create data/chunks dir: {e}"))?;
    fs::create_dir_all(cfg.out_dir.join("library"))
        .map_err(|e| format!("failed to create library dir: {e}"))?;

    fs::write(cfg.out_dir.join("assets/viewer.css"), VIEWER_CSS)
        .map_err(|e| format!("failed to write viewer.css: {e}"))?;
    fs::write(cfg.out_dir.join("assets/viewer.js"), VIEWER_JS)
        .map_err(|e| format!("failed to write viewer.js: {e}"))?;

    // Pass 1: parse each IR module once to compute reverse declaration references (`used_by`),
    // register declaration markers for compiler-derived proof citations, and collect rendered
    // chunk entries grouped by directory bucket.
    let mut used_by: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut derived_cites: HashMap<String, String> = HashMap::new();
    let mut decl_buckets: BTreeMap<String, Vec<RenderedDecl>> = BTreeMap::new();
    let mut total_indexed_decls = 0usize;

    // For smaller/medium graphs (<= 256 modules) we keep rendered items in memory to avoid
    // reading module JSON twice; for full-library runs we re-read on pass 2 to stay lean.
    let cache_rendered_pages = modules.len() <= 256;
    let mut cached_pages: Vec<Option<Vec<RenderedItem>>> = Vec::new();
    if cache_rendered_pages {
        cached_pages.resize(modules.len(), None);
    }

    for (m_idx, meta) in modules.iter().enumerate() {
        let (items, sub_decls) = load_and_render_module(
            &cfg.ir_dir,
            schema,
            status,
            meta,
            &mut lexicon,
            &mut derived_cites,
            true,
        )?;
        let bucket_key = chunk_bucket_for_module(&meta.id);
        for item in &items {
            if let RenderedItem::Decl(d) = item {
                for r in d.statement_refs.iter().chain(d.proof_refs.iter()) {
                    if r != &d.id {
                        used_by.entry(r.clone()).or_default().insert(d.id.clone());
                    }
                }
                decl_buckets
                    .entry(bucket_key.clone())
                    .or_default()
                    .push(d.as_ref().clone());
                total_indexed_decls += 1;
            }
        }
        for sd in sub_decls {
            decl_buckets
                .entry(bucket_key.clone())
                .or_default()
                .push(sd);
            total_indexed_decls += 1;
        }
        if cache_rendered_pages {
            cached_pages[m_idx] = Some(items);
        }
    }

    // Write sharded JSON chunks (splitting by both declaration count and a ~1.5 MB
    // raw byte budget so every hover fetch stays nimble and well under CDN file limits).
    let max_per_chunk = cfg.chunk_size.max(20);
    const MAX_CHUNK_BYTES: usize = 1_500_000;
    let mut manifest_decls: BTreeMap<String, ManifestDeclEntry> = BTreeMap::new();
    let mut present_ids: HashSet<String> = HashSet::with_capacity(total_indexed_decls);
    let mut chunk_count = 0usize;

    for (bucket, decls) in decl_buckets {
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        let mut start = 0usize;
        let mut cur_bytes = 0usize;
        for (i, d) in decls.iter().enumerate() {
            let var_bytes: usize = d.vars.iter().map(|v| v.desc_html.len() + 48).sum();
            let est = d.statement_html.len()
                + d.proof_html.as_deref().map_or(0, str::len)
                + d.source_tex.len()
                + d.proof_source_tex.as_deref().map_or(0, str::len)
                + var_bytes
                + 256;
            if i > start && (i - start >= max_per_chunk || cur_bytes + est > MAX_CHUNK_BYTES) {
                ranges.push((start, i));
                start = i;
                cur_bytes = 0;
            }
            cur_bytes += est;
        }
        if start < decls.len() {
            ranges.push((start, decls.len()));
        }
        let multi = ranges.len() > 1;
        for (p_idx, (lo, hi)) in ranges.into_iter().enumerate() {
            let slice = &decls[lo..hi];
            let chunk_name = if multi {
                format!("{bucket}-{}", p_idx + 1)
            } else {
                bucket.clone()
            };
            write_chunk_json(&cfg.out_dir, &chunk_name, slice, &used_by)?;
            chunk_count += 1;
            for d in slice {
                present_ids.insert(d.id.clone());
                manifest_decls.insert(
                    d.id.clone(),
                    ManifestDeclEntry {
                        chunk: chunk_name.clone(),
                        kind: d.kind.clone(),
                        marker: d.marker.clone(),
                        title: d.title.clone().unwrap_or_default(),
                        module_id: d.module_id.clone(),
                    },
                );
            }
        }
    }

    // Write built-in HOTG / logic / proof-rule reference cards (`_builtins.json`).
    let builtins = build_builtin_entries(&present_ids);
    write_builtins_chunk(&cfg.out_dir, &builtins)?;
    chunk_count += 1;
    for b in &builtins {
        manifest_decls.insert(
            b.id.to_string(),
            ManifestDeclEntry {
                chunk: "_builtins".to_string(),
                kind: b.kind.to_string(),
                marker: b.marker.to_string(),
                title: b.title.to_string(),
                module_id: "builtin".to_string(),
            },
        );
    }

    // Write compact global `data/manifest.json`.
    write_site_manifest(
        cfg,
        &generator,
        status,
        &entry_module,
        &modules,
        &manifest_decls,
        &mut lexicon,
    )?;

    let imports: HashMap<_, _> = modules.iter()
        .map(|m| (m.id.as_str(), m.imports.as_slice())).collect();

    // viewer.js loads the shared sidebar from data/manifest.json. Each page
    // keeps a relative navigation link for readers without JavaScript.
    for (m_idx, meta) in modules.iter().enumerate() {
        let items = if cache_rendered_pages {
            cached_pages[m_idx].take().unwrap()
        } else {
            load_and_render_module(
                &cfg.ir_dir,
                schema,
                status,
                meta,
                &mut lexicon,
                &mut derived_cites,
                false,
            )?
            .0
        };
        let rev_imports = imported_by.get(&meta.id).map(Vec::as_slice).unwrap_or(&[]);
        lexicon.select_prose_scope(&meta.id, &imports);
        write_module_page(cfg, &lexicon, status, meta, rev_imports, &items, &used_by)?;
    }

    // Write root `index.html`.
    write_index_page(
        &cfg.out_dir,
        schema,
        &cfg.title,
        &generator,
        status,
        &entry_module,
        &modules,
        total_indexed_decls,
        chunk_count,
    )?;

    Ok(BuildSummary {
        modules: modules.len(),
        declarations: total_indexed_decls,
        chunks: chunk_count,
        lexicon_entries: lexicon.len(),
        status,
    })
}

fn chunk_bucket_for_module(mod_id: &str) -> String {
    let segs: Vec<&str> = mod_id.split('/').collect();
    let raw = match segs.as_slice() {
        [] => "root".to_string(),
        [only] => (*only).to_string(),
        [a, _] => (*a).to_string(),
        [a, b, ..] => format!("{a}__{b}"),
    };
    let mut safe = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            safe.push(ch);
        } else {
            safe.push('_');
        }
    }
    if safe.is_empty() {
        "root".to_string()
    } else {
        safe
    }
}

// The verifier can lowercase titles and insert spaces in section numbers.
// Recover the author's typography only when the same title is in the IR.
fn declaration_title(title: &str, source: &str) -> String {
    let header = source
        .trim_start()
        .strip_prefix("\\begin{")
        .and_then(|s| s.split_once('}'))
        .and_then(|(_, s)| s.trim_start().strip_prefix('['))
        .and_then(|s| s.split_once(']'));
    if let Some((original, _)) = header {
        let normalized = |s: &str| s.split_whitespace().collect::<String>().to_lowercase();
        if normalized(original) == normalized(title) {
            return original.split_whitespace().collect::<Vec<_>>().join(" ");
        }
    }
    title.to_owned()
}

fn load_and_render_module(
    ir_dir: &Path,
    schema: &str,
    status: VerificationStatus,
    meta: &ModuleMeta,
    lexicon: &mut RenderLexicon,
    derived_cites: &mut HashMap<String, String>,
    index_names: bool,
) -> Result<(Vec<RenderedItem>, Vec<RenderedDecl>), String> {
    let mod_path = ir_dir.join(&meta.file);
    let raw = fs::read_to_string(&mod_path)
        .map_err(|e| format!("failed to read {}: {e}", mod_path.display()))?;
    let val = parse_json(&raw).map_err(|e| format!("invalid {}: {e}", mod_path.display()))?;
    if val.get_str("schema") != Some(schema) {
        return Err(format!(
            "{}: module schema does not match {schema}",
            mod_path.display()
        ));
    }
    if val.get("verified").is_some() || val.get("graph_authority").is_some() {
        let module_status = VerificationStatus::from_ir(&val)
            .map_err(|e| format!("invalid {}: {e}", mod_path.display()))?;
        if module_status != status {
            return Err(format!(
                "{}: module verification status does not match manifest.json",
                mod_path.display()
            ));
        }
    }
    if index_names {
        if let Some(templates) = val.get_array("render_templates") {
            lexicon.index_templates(&meta.id, templates);
        }
    }
    let raw_items = val.get_array("items").ok_or("module missing items")?;

    let mut items = Vec::with_capacity(raw_items.len());
    let mut sub_decls = Vec::new();
    for item in raw_items {
        match item.get_str("item").unwrap_or("") {
            "heading" => {
                let level = item.get_usize("level").unwrap_or(1).clamp(1, 6) as u8;
                let id = item.get_str("id").unwrap_or("section").to_string();
                let text = item.get_str("text").unwrap_or("").to_string();
                items.push(RenderedItem::Heading { level, id, text });
            }
            "narrative" => {
                let text = item.get_str("text").unwrap_or("");
                items.push(RenderedItem::Narrative {
                    text: text.to_string(),
                });
            }
            "decl" => {
                let id = item.get_str("id").unwrap_or("").to_string();
                let marker = item.get_str("marker").unwrap_or("").to_string();
                let kind = item.get_str("kind").unwrap_or("Declaration").to_string();
                if !marker.is_empty() && !id.is_empty() {
                    let is_derived_owner = matches!(
                        kind.as_str(),
                        "Structure" | "Construction" | "Instance" | "Datatype" | "Inductive"
                    );
                    if is_derived_owner {
                        derived_cites.insert(marker.clone(), id.clone());
                    } else {
                        derived_cites
                            .entry(marker.clone())
                            .or_insert_with(|| id.clone());
                    }
                }
                let source_tex = item.get_str("source_tex").unwrap_or("").to_string();
                let title = item
                    .get_str("title")
                    .map(|t| declaration_title(t, &source_tex));
                let line = item.get_usize("line").unwrap_or(1);
                let stmt_nodes = item.get_array("statement").unwrap_or(&[]);
                if index_names {
                    lexicon.index_prose_names(stmt_nodes);
                    lexicon.index_prose_ref(&marker, &id, title.as_deref());
                }
                let statement_html = if matches!(
                    kind.as_str(), "Theorem" | "Lemma" | "Proposition" | "Corollary"
                ) {
                    crate::render::render_assertion(stmt_nodes, lexicon, &id, derived_cites)
                } else {
                    render_nodes(stmt_nodes, lexicon, Some(&id), false, Some(derived_cites))
                };
                let has_proof = item.get_bool("has_proof").unwrap_or(false);
                let proof_nodes = item.get_array("proof").unwrap_or(&[]);
                let proof_html = if has_proof && !proof_nodes.is_empty() {
                    Some(render_proof_steps(
                        proof_nodes,
                        lexicon,
                        Some(&id),
                        Some(derived_cites),
                    ))
                } else {
                    None
                };
                let proof_source_tex = item.get_str("proof_source_tex").map(ToString::to_string);
                let statement_refs = json_str_vec(item.get_array("statement_refs"));
                let proof_refs = json_str_vec(item.get_array("proof_refs"));
                let vars: Vec<RenderedVar> = item
                    .get_array("vars")
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|v| {
                        let vid = v.get_str("id")?.to_string();
                        let vname = v.get_str("name").unwrap_or("?").to_string();
                        let vrole = v.get_str("role").unwrap_or("Variable").to_string();
                        let desc_nodes = v.get_array("desc").unwrap_or(&[]);
                        let desc_html = render_nodes(
                            desc_nodes,
                            lexicon,
                            Some(&id),
                            false,
                            Some(derived_cites),
                        );
                        Some(RenderedVar {
                            id: vid,
                            name: vname,
                            role: vrole,
                            desc_html,
                        })
                    })
                    .collect();

                for sd in item.get_array("sub_decls").unwrap_or(&[]) {
                    let sd_id = sd.get_str("id").unwrap_or("").to_string();
                    let sd_marker = sd.get_str("marker").unwrap_or("").to_string();
                    let sd_kind = sd.get_str("kind").unwrap_or("Member").to_string();
                    let sd_stmt = render_nodes(
                        sd.get_array("statement").unwrap_or(&[]),
                        lexicon,
                        Some(&id),
                        false,
                        Some(derived_cites),
                    );
                    if !sd_id.is_empty() {
                        sub_decls.push(RenderedDecl {
                            id: sd_id,
                            marker: sd_marker,
                            kind: sd_kind,
                            title: Some(format!("from {marker}")),
                            module_id: meta.id.clone(),
                            module_path: meta.path.clone(),
                            line,
                            statement_html: sd_stmt,
                            proof_html: None,
                            source_tex: source_tex.clone(),
                            proof_source_tex: None,
                            statement_refs: vec![id.clone()],
                            proof_refs: Vec::new(),
                            vars: Vec::new(),
                        });
                    }
                }

                items.push(RenderedItem::Decl(Box::new(RenderedDecl {
                    id,
                    marker,
                    kind,
                    title,
                    module_id: meta.id.clone(),
                    module_path: meta.path.clone(),
                    line,
                    statement_html,
                    proof_html,
                    source_tex,
                    proof_source_tex,
                    statement_refs,
                    proof_refs,
                    vars,
                })));
            }
            _ => {}
        }
    }
    Ok((items, sub_decls))
}

fn json_str_vec(arr: Option<&[JsonValue]>) -> Vec<String> {
    arr.unwrap_or(&[])
        .iter()
        .filter_map(|v| v.as_str().map(ToString::to_string))
        .collect()
}

fn write_chunk_json(
    out_dir: &Path,
    chunk_name: &str,
    decls: &[RenderedDecl],
    used_by: &HashMap<String, BTreeSet<String>>,
) -> Result<(), String> {
    let path = out_dir.join(format!("data/chunks/{chunk_name}.json"));
    let file =
        File::create(&path).map_err(|e| format!("failed to create {}: {e}", path.display()))?;
    let mut w = BufWriter::new(file);
    let res = (|| -> io::Result<()> {
        w.write_all(b"{")?;
        for (idx, d) in decls.iter().enumerate() {
            if idx > 0 {
                w.write_all(b",")?;
            }
            write_json_str(&mut w, &d.id)?;
            w.write_all(b":{\"id\":")?;
            write_json_str(&mut w, &d.id)?;
            w.write_all(b",\"marker\":")?;
            write_json_str(&mut w, &d.marker)?;
            w.write_all(b",\"kind\":")?;
            write_json_str(&mut w, &d.kind)?;
            w.write_all(b",\"slug\":")?;
            write_json_str(&mut w, kind_slug(&d.kind))?;
            w.write_all(b",\"title\":")?;
            match &d.title {
                Some(t) => write_json_str(&mut w, t)?,
                None => w.write_all(b"null")?,
            }
            w.write_all(b",\"module\":")?;
            write_json_str(&mut w, &d.module_id)?;
            w.write_all(b",\"path\":")?;
            write_json_str(&mut w, &d.module_path)?;
            write!(w, ",\"line\":{}", d.line)?;
            w.write_all(b",\"stmt\":")?;
            write_json_str(&mut w, &d.statement_html)?;
            w.write_all(b",\"proof\":")?;
            match &d.proof_html {
                Some(p) => write_json_str(&mut w, p)?,
                None => w.write_all(b"null")?,
            }
            w.write_all(b",\"tex\":")?;
            let full_tex = match &d.proof_source_tex {
                Some(pt) if !pt.is_empty() => format!("{}\n{}", d.source_tex, pt),
                _ => d.source_tex.clone(),
            };
            write_json_str(&mut w, &full_tex)?;
            w.write_all(b",\"refs\":[")?;
            let mut combined_refs = BTreeSet::new();
            for r in d.statement_refs.iter().chain(d.proof_refs.iter()) {
                combined_refs.insert(r.as_str());
            }
            for (i, r) in combined_refs.iter().enumerate() {
                if i > 0 {
                    w.write_all(b",")?;
                }
                write_json_str(&mut w, r)?;
            }
            w.write_all(b"],\"used_by\":[")?;
            if let Some(ub) = used_by.get(&d.id) {
                // Cap preview chip payload to 40 callers so foundational symbols (`subseteq`)
                // keep chunk files nimble while recording exact total count.
                for (i, caller) in ub.iter().take(40).enumerate() {
                    if i > 0 {
                        w.write_all(b",")?;
                    }
                    write_json_str(&mut w, caller)?;
                }
            }
            let ub_total = used_by.get(&d.id).map_or(0, BTreeSet::len);
            write!(w, "],\"used_by_count\":{ub_total}")?;
            if !d.vars.is_empty() {
                w.write_all(b",\"vars\":{")?;
                for (vi, v) in d.vars.iter().enumerate() {
                    if vi > 0 {
                        w.write_all(b",")?;
                    }
                    write_json_str(&mut w, &v.id)?;
                    w.write_all(b":{\"name\":")?;
                    write_json_str(&mut w, &v.name)?;
                    w.write_all(b",\"role\":")?;
                    write_json_str(&mut w, &v.role)?;
                    w.write_all(b",\"desc\":")?;
                    write_json_str(&mut w, &v.desc_html)?;
                    w.write_all(b"}")?;
                }
                w.write_all(b"}")?;
            }
            w.write_all(b"}")?;
        }
        w.write_all(b"}\n")?;
        w.flush()
    })();
    res.map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn write_builtins_chunk(out_dir: &Path, builtins: &[BuiltinEntry]) -> Result<(), String> {
    let path = out_dir.join("data/chunks/_builtins.json");
    let file =
        File::create(&path).map_err(|e| format!("failed to create {}: {e}", path.display()))?;
    let mut w = BufWriter::new(file);
    let res = (|| -> io::Result<()> {
        w.write_all(b"{")?;
        for (i, b) in builtins.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
            write_json_str(&mut w, b.id)?;
            w.write_all(b":{\"id\":")?;
            write_json_str(&mut w, b.id)?;
            w.write_all(b",\"marker\":")?;
            write_json_str(&mut w, b.marker)?;
            w.write_all(b",\"kind\":")?;
            write_json_str(&mut w, b.kind)?;
            w.write_all(b",\"slug\":")?;
            write_json_str(&mut w, b.slug)?;
            w.write_all(b",\"title\":")?;
            write_json_str(&mut w, b.title)?;
            w.write_all(b",\"module\":\"builtin\",\"path\":\"Felix / HOTG foundation\",\"line\":0,\"builtin\":true,\"stmt\":")?;
            write_json_str(&mut w, &b.stmt_html)?;
            w.write_all(b",\"proof\":null,\"tex\":\"\",\"refs\":[")?;
            for (ri, r) in b.refs.iter().enumerate() {
                if ri > 0 {
                    w.write_all(b",")?;
                }
                write_json_str(&mut w, r)?;
            }
            w.write_all(b"],\"used_by\":[],\"used_by_count\":0}")?;
        }
        w.write_all(b"}\n")?;
        w.flush()
    })();
    res.map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn write_site_manifest(
    cfg: &BuildConfig,
    generator: &str,
    status: VerificationStatus,
    entry_module: &str,
    modules: &[ModuleMeta],
    decls: &BTreeMap<String, ManifestDeclEntry>,
    lexicon: &mut RenderLexicon,
) -> Result<(), String> {
    let path = cfg.out_dir.join("data/manifest.json");
    // Search and popovers use the owner's imports even when opened on
    // a different page. Keep the raw title for matching and old clients.
    let imports: HashMap<_, _> = modules.iter()
        .map(|m| (m.id.as_str(), m.imports.as_slice())).collect();
    let mut active = String::new();
    let mut title_markup = |module: &str, title: &str| {
        if !title.contains(['$', '\\']) {
            return None;
        }
        if active != module {
            lexicon.select_prose_scope(module, &imports);
            module.clone_into(&mut active);
        }
        let html = render_narrative_text(title, lexicon);
        (html != escape_html(title)).then_some(html)
    };
    let file =
        File::create(&path).map_err(|e| format!("failed to create {}: {e}", path.display()))?;
    let mut w = BufWriter::new(file);
    let res = (|| -> io::Result<()> {
        w.write_all(b"{\"schema\":\"felix-site-v1\",\"title\":")?;
        write_json_str(&mut w, &cfg.title)?;
        w.write_all(b",\"generator\":")?;
        write_json_str(&mut w, generator)?;
        write!(
            w,
            ",\"verified\":{},\"verification_status\":\"{}\"",
            status == VerificationStatus::Verified,
            status.key()
        )?;
        if let VerificationStatus::CompletedWithAuthority {
            source_axioms,
            omitted_proofs,
        } = status
        {
            write!(
                w,
                ",\"graph_authority\":{{\"source_axioms\":{source_axioms},\"omitted_proofs\":{omitted_proofs}}}"
            )?;
        }
        w.write_all(b",\"entry\":")?;
        write_json_str(&mut w, entry_module)?;
        w.write_all(b",\"modules\":[")?;
        let mut sorted_mods: Vec<&ModuleMeta> = modules.iter().collect();
        sorted_mods.sort_by(|a, b| a.id.cmp(&b.id));
        for (i, m) in sorted_mods.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
            w.write_all(b"[")?;
            write_json_str(&mut w, &m.id)?;
            w.write_all(b",")?;
            write_json_str(&mut w, &m.title)?;
            write!(w, ",{}", m.declarations)?;
            if let Some(html) = title_markup(&m.id, &m.title) {
                w.write_all(b",")?;
                write_json_str(&mut w, &html)?;
            }
            w.write_all(b"]")?;
        }
        w.write_all(b"],\"decls\":{")?;
        for (i, (id, entry)) in decls.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
            write_json_str(&mut w, id)?;
            w.write_all(b":[")?;
            write_json_str(&mut w, &entry.chunk)?;
            w.write_all(b",")?;
            write_json_str(&mut w, &entry.kind)?;
            w.write_all(b",")?;
            write_json_str(&mut w, &entry.marker)?;
            w.write_all(b",")?;
            write_json_str(&mut w, &entry.title)?;
            w.write_all(b",")?;
            write_json_str(&mut w, &entry.module_id)?;
            if let Some(html) = title_markup(&entry.module_id, &entry.title) {
                w.write_all(b",")?;
                write_json_str(&mut w, &html)?;
            }
            w.write_all(b"]")?;
        }
        w.write_all(b"}}\n")?;
        w.flush()
    })();
    res.map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn root_prefix_for_module(mod_id: &str) -> String {
    let slashes = mod_id.matches('/').count();
    // Module HTML lives at `library/<mod_id>.html`, so depth is `1 + slashes`.
    "../".repeat(1 + slashes)
}

fn write_module_page(
    cfg: &BuildConfig,
    lexicon: &RenderLexicon,
    status: VerificationStatus,
    meta: &ModuleMeta,
    rev_imports: &[String],
    items: &[RenderedItem],
    used_by: &HashMap<String, BTreeSet<String>>,
) -> Result<(), String> {
    let out_dir = &cfg.out_dir;
    let site_title = cfg.title.as_str();
    let rel_html = format!("library/{}.html", meta.id);
    let path = out_dir.join(&rel_html);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    let root = root_prefix_for_module(&meta.id);
    let status_badge = status.badge();
    let authority_note = status.authority_note();

    let mut toc_html = String::new();
    for item in items {
        match item {
            RenderedItem::Heading { level, id, text } => {
                toc_html.push_str(&format!(
                    "<li class=\"toc-h toc-h{level}\"><a href=\"#{}\">{}</a></li>",
                    escape_attr(id),
                    escape_html(text)
                ));
            }
            RenderedItem::Decl(d) => {
                let slug = kind_slug(&d.kind);
                toc_html.push_str(&format!(
                    "<li class=\"toc-decl toc-kind-{slug}\"><a href=\"#{}\"><code>{}</code><small>{}</small></a></li>",
                    escape_attr(&d.marker),
                    escape_html(&d.marker),
                    escape_html(short_kind(&d.kind))
                ));
            }
            RenderedItem::Narrative { .. } => {}
        }
    }

    let mut deps_html = String::new();
    if !meta.imports.is_empty() || !rev_imports.is_empty() {
        deps_html.push_str("<details class=\"flx-dep-box\"><summary>");
        deps_html.push_str(&format!(
            "Module graph · <strong>{}</strong> import{} · <strong>{}</strong> dependent{}",
            meta.imports.len(),
            if meta.imports.len() == 1 { "" } else { "s" },
            rev_imports.len(),
            if rev_imports.len() == 1 { "" } else { "s" },
        ));
        deps_html.push_str("</summary><div class=\"flx-dep-cols\">");
        deps_html.push_str("<div><h4>Imports</h4>");
        if meta.imports.is_empty() {
            deps_html.push_str("<p class=\"flx-muted\">None</p>");
        } else {
            deps_html.push_str("<div class=\"flx-chip-list\">");
            for imp in &meta.imports {
                deps_html.push_str(&format!(
                    "<a class=\"flx-mod-chip\" href=\"{root}library/{}.html\">{}</a>",
                    escape_attr(imp),
                    escape_html(imp)
                ));
            }
            deps_html.push_str("</div>");
        }
        deps_html.push_str("</div><div><h4>Imported by</h4>");
        if rev_imports.is_empty() {
            deps_html.push_str("<p class=\"flx-muted\">None in this export</p>");
        } else {
            deps_html.push_str("<div class=\"flx-chip-list\">");
            for rev in rev_imports {
                deps_html.push_str(&format!(
                    "<a class=\"flx-mod-chip\" href=\"{root}library/{}.html\">{}</a>",
                    escape_attr(rev),
                    escape_html(rev)
                ));
            }
            deps_html.push_str("</div>");
        }
        deps_html.push_str("</div></div></details>");
    }

    let mut body_html = String::new();
    for item in items {
        match item {
            RenderedItem::Heading { level, id, text } => {
                let h_lvl = (level + 1).clamp(2, 6);
                body_html.push_str(&format!(
                    "<h{h_lvl} class=\"flx-section-heading\" id=\"{}\">{}<a class=\"flx-anchor\" href=\"#{}\" aria-label=\"Link to section\">#</a></h{h_lvl}>",
                    escape_attr(id),
                    render_narrative_text(text, lexicon),
                    escape_attr(id)
                ));
            }
            RenderedItem::Narrative { text } => {
                // Pass 1 has seen every declaration, including ones after this paragraph.
                body_html.push_str(&narrative_block(text, lexicon));
            }
            RenderedItem::Decl(d) => {
                let slug = kind_slug(&d.kind);
                let ub_set = used_by.get(&d.id);
                let ub_count = ub_set.map_or(0, BTreeSet::len);
                body_html.push_str(&format!(
                    "<article class=\"flx-decl flx-kind-{slug}\" id=\"{}\" data-decl-id=\"{}\">",
                    escape_attr(&d.marker),
                    escape_attr(&d.id)
                ));
                body_html.push_str("<header class=\"flx-decl-head\">");
                body_html.push_str(&format!(
                    "<span class=\"flx-kind-pill flx-kind-{slug}\">{}</span>",
                    escape_html(&d.kind)
                ));
                body_html.push_str(&format!(
                    "<code class=\"flx-decl-marker\">{}</code>",
                    escape_html(&d.marker)
                ));
                if let Some(t) = &d.title {
                    body_html.push_str(&format!(
                        "<span class=\"flx-decl-title\">{}</span>",
                        render_narrative_text(t, lexicon)
                    ));
                }
                body_html.push_str("<span class=\"flx-decl-actions\">");
                body_html.push_str(&format!(
                    "<span class=\"flx-line-tag\">L{}</span>",
                    d.line
                ));
                if !d.source_tex.is_empty() {
                    body_html.push_str(
                        "<button type=\"button\" class=\"flx-mini-btn\" data-toggle-tex>TeX</button>",
                    );
                }
                body_html.push_str(&format!(
                    "<a class=\"flx-anchor\" href=\"#{}\" title=\"Copy/jump anchor\">#</a>",
                    escape_attr(&d.marker)
                ));
                body_html.push_str("</span></header>");

                body_html.push_str("<div class=\"flx-decl-stmt\">");
                body_html.push_str(&d.statement_html);
                body_html.push_str("</div>");

                if let Some(p_html) = &d.proof_html {
                    let is_short = p_html.matches("flx-proof-step").count() <= 3
                        && !p_html.contains("flx-subproof")
                        && !meta.id.starts_with("papers/");
                    let open_attr = if is_short { " open" } else { "" };
                    body_html.push_str(&format!(
                        "<details class=\"flx-proof\"{open_attr}><summary>Proof</summary><div class=\"flx-proof-body\">{p_html}</div></details>"
                    ));
                }

                if !d.source_tex.is_empty() {
                    let combined = match &d.proof_source_tex {
                        Some(pt) if !pt.is_empty() => format!("{}\n{}", d.source_tex, pt),
                        _ => d.source_tex.clone(),
                    };
                    body_html.push_str(&format!(
                        "<pre class=\"flx-source-tex\" hidden><code>{}</code></pre>",
                        escape_html(&combined)
                    ));
                }

                if ub_count > 0 {
                    body_html.push_str(&format!(
                        "<details class=\"flx-used-by\"><summary>Used by {ub_count}</summary><div class=\"flx-chip-list\">"
                    ));
                    if let Some(set) = ub_set {
                        for caller in set.iter().take(48) {
                            let label = caller.split('#').nth(1).unwrap_or(caller);
                            body_html.push_str(&format!(
                                "<span class=\"flx-ref flx-cite\" data-ref=\"{}\" data-ref-kind=\"cite\" tabindex=\"0\"><code>{}</code></span>",
                                escape_attr(caller),
                                escape_html(label)
                            ));
                        }
                        if set.len() > 48 {
                            body_html.push_str(&format!(
                                "<span class=\"flx-muted\">+{} more</span>",
                                set.len() - 48
                            ));
                        }
                    }
                    body_html.push_str("</div></details>");
                }

                body_html.push_str("</article>");
            }
        }
    }

    let file =
        File::create(&path).map_err(|e| format!("failed to create {}: {e}", path.display()))?;
    let mut w = BufWriter::new(file);
    let page = format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="flx-root" content="{root}">
<meta name="flx-module" content="{mod_id_attr}">
<title>{page_title} · {site_title_esc}</title>
<link rel="stylesheet" href="{root}assets/viewer.css">
</head>
<body class="flx-page-module">
<header class="flx-topbar">
  <div class="flx-topbar-left">
    <button type="button" class="flx-icon-btn flx-nav-toggle" id="flx-nav-toggle" aria-label="Toggle module tree">☰</button>
    <a class="flx-brand" href="{root}index.html">{site_title_esc}</a>
    <span class="flx-crumb-sep">/</span>
    <span class="flx-crumb-current">{mod_path_esc}</span>
  </div>
  <div class="flx-topbar-right">
    <button type="button" class="flx-search-btn" id="flx-open-search">
      <span>Search declarations…</span>
      <kbd>Ctrl K</kbd>
    </button>
    {status_badge}
    <button type="button" class="flx-icon-btn" id="flx-theme-toggle" title="Toggle light/dark theme" aria-label="Toggle theme">◐</button>
  </div>
</header>
<div class="flx-shell">
  <aside class="flx-sidebar" id="flx-sidebar" aria-label="Modules">
    <div class="flx-sidebar-head">
      <input type="search" id="flx-mod-filter" class="flx-filter-input" placeholder="Filter modules…" aria-label="Filter modules">
    </div>
    <nav id="flx-mod-tree" class="flx-mod-tree">
      <a class="flx-mod-link" href="{root}index.html">← All modules</a>
    </nav>
  </aside>
  <main class="flx-main" id="main-content" tabindex="-1">
    <div class="flx-mod-header">
      <div class="flx-mod-kicker"><code>{mod_path_esc}</code>{prelude_tag}</div>
      <h1>{mod_title_esc}</h1>
      {authority_note}
      <p class="flx-hint-bar">Hover any highlighted symbol, phrase, or citation to inspect its definition — hover or click <em>inside</em> a popup to trace deeper. Press <kbd>Esc</kbd> to pop one layer.</p>
      {deps_html}
    </div>
    <div class="flx-content">
      {body_html}
    </div>
  </main>
  <aside class="flx-toc-pane" aria-label="On this page">
    <div class="flx-toc-head">
      <span class="flx-toc-title">On this page ({decl_count})</span>
      <input type="search" id="flx-toc-filter" class="flx-filter-input" placeholder="Filter labels…" aria-label="Filter labels">
    </div>
    <ol class="flx-toc-list" id="flx-toc-list">{toc_html}</ol>
  </aside>
</div>
<div id="flx-search-modal" class="flx-modal" hidden role="dialog" aria-modal="true" aria-label="Global search">
  <div class="flx-modal-card">
    <div class="flx-modal-input-row">
      <input type="search" id="flx-search-input" placeholder="Search declarations, titles, or modules…" autocomplete="off">
      <kbd>Esc</kbd>
    </div>
    <div id="flx-search-results" class="flx-search-results"></div>
  </div>
</div>
<script defer src="{root}assets/viewer.js"></script>
</body>
</html>
"#,
        root = escape_attr(&root),
        mod_id_attr = escape_attr(&meta.id),
        page_title = escape_html(&meta.title),
        site_title_esc = escape_html(site_title),
        mod_path_esc = escape_html(&meta.path),
        mod_title_esc = render_narrative_text(&meta.title, lexicon),
        prelude_tag = if meta.is_prelude {
            " <span class=\"flx-badge flx-badge-prelude\">Prelude</span>"
        } else {
            ""
        },
        decl_count = meta.declarations,
    );
    w.write_all(page.as_bytes())
        .and_then(|()| w.flush())
        .map_err(|e| format!("failed to write {}: {e}", path.display()))
}

#[allow(clippy::too_many_arguments)]
fn write_index_page(
    out_dir: &Path,
    schema: &str,
    site_title: &str,
    generator: &str,
    status: VerificationStatus,
    entry_module: &str,
    modules: &[ModuleMeta],
    total_decls: usize,
    chunk_count: usize,
) -> Result<(), String> {
    let mut groups: BTreeMap<String, Vec<&ModuleMeta>> = BTreeMap::new();
    for m in modules {
        let group = m
            .id
            .split('/')
            .next()
            .filter(|_| m.id.contains('/'))
            .unwrap_or("core")
            .to_string();
        groups.entry(group).or_default().push(m);
    }
    for list in groups.values_mut() {
        list.sort_by(|a, b| a.id.cmp(&b.id));
    }

    let mut cards_html = String::new();
    for (group, list) in &groups {
        let g_decls: usize = list.iter().map(|m| m.declarations).sum();
        cards_html.push_str(&format!(
            "<section class=\"flx-chapter-card\"><h2>{}<small>{} module{} · {} decl{}</small></h2><ul class=\"flx-chapter-list\">",
            escape_html(group),
            list.len(),
            if list.len() == 1 { "" } else { "s" },
            g_decls,
            if g_decls == 1 { "" } else { "s" },
        ));
        for m in list.iter().take(24) {
            cards_html.push_str(&format!(
                "<li><a href=\"library/{}.html\"><code>{}</code><span>{}</span></a></li>",
                escape_attr(&m.id),
                escape_html(&m.id),
                m.declarations
            ));
        }
        if list.len() > 24 {
            cards_html.push_str(&format!(
                "<li class=\"flx-chapter-more\">+{} more (use sidebar or <kbd>Ctrl K</kbd> search)</li>",
                list.len() - 24
            ));
        }
        cards_html.push_str("</ul></section>");
    }

    let status_badge = status.badge();
    let authority_note = status.authority_note();

    let entry_link = if entry_module.is_empty() {
        String::new()
    } else {
        format!(
            "<a class=\"flx-primary-btn\" href=\"library/{}.html\">Open entry module: {} →</a>",
            escape_attr(entry_module),
            escape_html(entry_module)
        )
    };

    let path = out_dir.join("index.html");
    let html = format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="flx-root" content="./">
<meta name="flx-module" content="">
<title>{title_esc}</title>
<link rel="stylesheet" href="./assets/viewer.css">
</head>
<body class="flx-page-index">
<header class="flx-topbar">
  <div class="flx-topbar-left">
    <button type="button" class="flx-icon-btn flx-nav-toggle" id="flx-nav-toggle" aria-label="Toggle module tree">☰</button>
    <a class="flx-brand" href="./index.html">{title_esc}</a>
  </div>
  <div class="flx-topbar-right">
    <button type="button" class="flx-search-btn" id="flx-open-search">
      <span>Search declarations…</span>
      <kbd>Ctrl K</kbd>
    </button>
    {status_badge}
    <button type="button" class="flx-icon-btn" id="flx-theme-toggle" title="Toggle light/dark theme" aria-label="Toggle theme">◐</button>
  </div>
</header>
<div class="flx-shell flx-shell-index">
  <aside class="flx-sidebar" id="flx-sidebar" aria-label="Modules">
    <div class="flx-sidebar-head">
      <input type="search" id="flx-mod-filter" class="flx-filter-input" placeholder="Filter modules…" aria-label="Filter modules">
    </div>
    <nav id="flx-mod-tree" class="flx-mod-tree"></nav>
  </aside>
  <main class="flx-main" id="main-content">
    <section class="flx-hero">
      <h1>{title_esc}</h1>
      {authority_note}
      <p>Interactive formal mathematics browser generated by <code>felix-docgen</code> from <code>{gen_esc}</code> Semantic IR (<code>{schema}</code>). Hover any symbol, phrase, or proof citation — and continue hovering or clicking inside popovers to trace definitions recursively to arbitrary depth.</p>
      <div class="flx-hero-actions">
        {entry_link}
        <button type="button" class="flx-secondary-btn" id="flx-hero-search">Search all declarations (<kbd>/</kbd>)</button>
      </div>
      <div class="flx-stats-row">
        <div class="flx-stat"><strong>{mod_count}</strong><span>Modules</span></div>
        <div class="flx-stat"><strong>{total_decls}</strong><span>Indexed declarations</span></div>
        <div class="flx-stat"><strong>{chunk_count}</strong><span>Lazy JSON chunks</span></div>
      </div>
    </section>
    <div class="flx-chapter-grid">
      {cards_html}
    </div>
  </main>
</div>
<div id="flx-search-modal" class="flx-modal" hidden role="dialog" aria-modal="true" aria-label="Global search">
  <div class="flx-modal-card">
    <div class="flx-modal-input-row">
      <input type="search" id="flx-search-input" placeholder="Search declarations, titles, or modules…" autocomplete="off">
      <kbd>Esc</kbd>
    </div>
    <div id="flx-search-results" class="flx-search-results"></div>
  </div>
</div>
<script defer src="./assets/viewer.js"></script>
</body>
</html>
"#,
        title_esc = escape_html(site_title),
        gen_esc = escape_html(generator),
        mod_count = modules.len(),
    );
    fs::write(&path, html).map_err(|e| format!("failed to write {}: {e}", path.display()))
}

fn short_kind(kind: &str) -> &'static str {
    match kind {
        "Definition" => "Def",
        "Abbreviation" => "Abbr",
        "Recursive definition" => "Rec",
        "Theorem" => "Thm",
        "Proposition" => "Prop",
        "Lemma" => "Lem",
        "Corollary" => "Cor",
        "Classification" => "Cls",
        "Composition" => "Cmp",
        "Structure" => "Struct",
        "Construction" => "Ctor",
        "Instance" => "Inst",
        "Inductive" => "Ind",
        "Datatype" => "Data",
        "Axiom" => "Ax",
        "Signature" => "Sig",
        _ => "Decl",
    }
}

/// Prose arrives as a paragraph in Doc IR. Recognize only complete list
/// environments with nonempty items. Keep malformed text visible in full.
fn narrative_list(text: &str, lexicon: &RenderLexicon) -> Option<String> {
    let text = text.trim();
    if !text.contains(r"\begin{") { return None; }
    let paragraph = |s: &str| format!(
        r#"<p class="flx-narrative">{}</p>"#, render_narrative_text(s, lexicon)
    );
    let mut stack: Vec<(&str, bool)> = Vec::new();
    let mut html = String::new();
    let mut start = 0;
    let mut tail = text;
    while let Some(index) = tail.find('\\') {
        tail = &tail[index..];
        if let Some(after) = tail.strip_prefix(r"\\") {
            tail = after;
            continue;
        }
        if let Some(after) = tail.strip_prefix(r"\verb") {
            let literal = after.strip_prefix('*').unwrap_or(after);
            if let Some(delim) = literal.chars().next().filter(|c| !c.is_whitespace() && !c.is_alphabetic()) {
                tail = literal[delim.len_utf8()..].split_once(delim)?.1;
                continue;
            }
        }
        if let Some(after) = tail.strip_prefix(r"\texttt{") {
            let mut nesting = 1usize;
            let mut chars = after.chars();
            while nesting != 0 {
                match chars.next()? {
                    '\\' => { chars.next()?; }
                    '{' => nesting += 1,
                    '}' => nesting -= 1,
                    _ => {}
                }
            }
            tail = chars.as_str();
            continue;
        }
        let marker = [r"\begin{enumerate}", r"\begin{itemize}", r"\end{enumerate}", r"\end{itemize}", r"\item"]
            .into_iter().find(|s| tail.starts_with(s));
        let Some(token) = marker else {
            tail = &tail[1..];
            continue;
        };
        let before = text[start..text.len() - tail.len()].trim();
        tail = &tail[token.len()..];
        if token == r"\item" && tail.starts_with(|c: char| c.is_ascii_alphabetic()) { continue; }
        let tag = if token.contains("enumerate") { "ol" } else { "ul" };
        if token.starts_with(r"\begin") {
            if let Some((_, has_item)) = stack.last() {
                if !has_item { return None; }
                html.push_str(&render_narrative_text(before, lexicon));
            } else if !before.is_empty() {
                html.push_str(&paragraph(before));
            }
            html.push_str(&format!(r#"<{tag} class="flx-narrative">"#));
            stack.push((tag, false));
        } else {
            let (parent, active) = stack.last_mut()?;
            if *active {
                if before.is_empty() && html.ends_with("<li>") { return None; }
                html.push_str(&render_narrative_text(before, lexicon));
                html.push_str("</li>");
            } else if !before.is_empty() { return None; }
            if token == r"\item" {
                html.push_str("<li>");
                *active = true;
            } else {
                if tag != *parent || !*active { return None; }
                html.push_str(&format!("</{tag}>"));
                stack.pop();
            }
        }
        start = text.len() - tail.len();
    }
    if !stack.is_empty() || html.is_empty() { return None; }
    let remaining = text[start..].trim();
    if !remaining.is_empty() {
        html.push_str(&paragraph(remaining));
    }
    Some(html)
}

fn narrative_block(text: &str, lexicon: &RenderLexicon) -> String {
    narrative_list(text, lexicon).unwrap_or_else(|| format!(
        "<p class=\"flx-narrative\">{}</p>",
        render_narrative_text(text, lexicon)
    ))
}

#[cfg(test)]
mod tests {
    #[test]
    fn source_commands_in_lists_have_the_same_import_scope_as_a_preview() {
        let rules = super::parse_json(r#"[
            {"command":"ge","module":"A","cat":"relation","m":"bound","arity":0,"template":"<msub><mo>≥</mo><mi>ℕ</mi></msub>"},
            {"command":"ge","module":"A","cat":"relation_neg","m":"bound","arity":0,"template":"<mo>≱</mo>"},
            {"command":"carrier","module":"A","cat":"structop","m":"space","arity":1,"template":"<msub><mi>V</mi><x1/></msub>"},
            {"command":"Index","module":"A","cat":"operator","m":"index","arity":2,"template":"<msub><mi>I</mi><x2/></msub>"},
            {"command":"ge","module":"B","cat":"relation","m":"bound","arity":0,"template":"<mo>≤</mo>"}
        ]"#).unwrap();
        let mut lex = super::RenderLexicon::default();
        for id in ["B", "A"] {
            lex.index_templates(id, rules.as_array().unwrap());
        }
        let a = [String::from("A")];
        let c = [String::from("C")];
        let both = [String::from("B"), String::from("A")];
        let imports = std::collections::HashMap::from([
            ("C", a.as_slice()), ("D", c.as_slice()), ("ambiguous", both.as_slice()),
        ]);
        lex.select_prose_scope("D", &imports);
        let html = super::narrative_block(
            r"Bounds $n\ge 2$ \begin{enumerate}\item $n\not\ge 2$ \item $\Index{a}{\carrier[X]}$ \end{enumerate} End <tag>.",
            &lex,
        );
        assert!(html.contains("<msub><mo>≥</mo><mi>ℕ</mi>") && html.contains("<mo>≱</mo>"), "{html}");
        assert!(html.contains("<msub><mi>I</mi>") && html.contains("<msub><mi>V</mi>"), "{html}");
        assert!(!html.contains("<mi>a</mi>") && !html.contains("fallback"), "{html}");
        assert!(html.contains("</ol><p") && html.contains("End &lt;tag&gt;."), "{html}");
        assert_eq!(html.matches("<li>").count(), 2);
        lex.select_prose_scope("ambiguous", &imports);
        assert!(super::narrative_block(r"$n\ge 2$", &lex).contains("flx-tex-fallback"));
        lex.select_prose_scope("B", &imports);
        assert!(super::narrative_block(r"$n\ge 2$", &lex).contains("<mo>≤</mo>"));
        lex.select_prose_scope("Z", &imports);
        assert!(super::narrative_block(r"$n\ge 2$", &lex).contains("<mo>≥</mo>"));
    }

    #[test]
    fn narrative_lists_use_prose_math_and_escape_text() {
        let render = |text| super::narrative_block(text, &Default::default());
        let html = render(r"\begin{itemize} \item $v^\flat$ \item <b> \end{itemize}");
        assert!(html.starts_with("<ul"));
        assert_eq!(html.matches("<li>").count(), 2);
        assert!(html.contains('♭') && html.contains("&lt;b&gt;"), "{html}");
        assert!(!html.contains("fallback"));
        let nested = render(r"\begin{enumerate} \item A \item \begin{itemize}\item B \item $v^\flat$\end{itemize} \end{enumerate}");
        assert!(nested.starts_with("<ol") && nested.contains("<li><ul") && nested.contains('♭'), "{nested}");
        assert_eq!(nested.matches("<li>").count(), 4);
        let mixed = render(r"\texttt{\begin{itemize}} \begin{itemize}\item \verb|\item| and \texttt{\item} \end{itemize}.");
        assert_eq!(mixed.matches("<li>").count(), 1);
        assert!(mixed.contains(r"<code>\item</code>"), "{mixed}");
        for s in [
            r"\begin{itemize} \item A",
            r"\begin{itemize} \item \begin{itemize} \item B \end{enumerate} \end{itemize}",
            r"\begin{enumerate}\item A \item \end{enumerate}",
            r"\begin{itemize}\item A\end{itemize} \item trailing",
        ] {
            assert!(render(s).starts_with("<p"));
        }
    }

    use super::{
        build_site, declaration_title, parse_json, BuildConfig, VerificationStatus,
        EXPECTED_SCHEMA, LEGACY_SCHEMA,
    };
    use std::{fs, path::PathBuf, time::SystemTime};

    struct TestSite(PathBuf);

    impl TestSite {
        fn new(label: &str) -> Self {
            let id = SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let root = std::env::temp_dir()
                .join(format!("felix-docgen-{label}-{}-{id}", std::process::id()));
            fs::create_dir(&root).unwrap();
            Self(root)
        }

        fn config(&self, schema: &str) -> BuildConfig {
            BuildConfig {
                ir_dir: self.0.clone(),
                out_dir: self.0.join(schema),
                title: "Test".into(),
                lexicon_override: None,
                chunk_size: 10,
            }
        }
    }

    impl Drop for TestSite {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn language_rules_come_from_the_manifest_and_preserve_reference_scope() {
        let dir = TestSite::new("intrinsics");
        let mut cfg = dir.config(EXPECTED_SCHEMA);
        cfg.lexicon_override = Some(dir.0.join("absent.tsv"));
        let manifest = r#"{"schema":"SCHEMA","entry_module":"m","render_templates":[
            {"module":"builtin","cat":"operator","m":"demo","command":"example","arity":1,
             "template":"<mi>Φ</mi><mo>[</mo><x1/><mo>]</mo>"},
            {"module":"m","cat":"operator","m":"demo","arity":1,"template":"<mi>wrong</mi><x1/>"}
        ],"modules":[{"id":"m","file":"m.json","path":"m.tex","declarations":1}]}"#;
        let doc = r#"{"schema":"SCHEMA","id":"m","render_templates":[],"items":[
            {"item":"decl","id":"m#fact","kind":"Theorem","marker":"fact","source_tex":"test",
             "statement":[{"t":"math","c":[
                {"t":"math_hint","cat":"operator","m":"demo","ref":"builtin#test","a":[[{"t":"num","v":"1"}]]},
                {"t":"math_hint","cat":"operator","m":"demo","ref":"m#fact","fallback":"local","a":[[{"t":"num","v":"2"}]]}
             ]}]}]}"#;
        fs::write(dir.0.join("manifest.json"), manifest.replace("SCHEMA", EXPECTED_SCHEMA)).unwrap();
        fs::write(dir.0.join("m.json"), doc.replace("SCHEMA", EXPECTED_SCHEMA)).unwrap();
        let summary = build_site(&cfg).unwrap();
        assert_eq!(summary.lexicon_entries, 1);
        let page = fs::read_to_string(cfg.out_dir.join("library/m.html")).unwrap();
        assert_eq!(page.matches("<mi>Φ</mi>").count(), 1);
        assert!(page.contains(">local<") && !page.contains(">wrong<"));
        let mut lex = super::RenderLexicon::default();
        let info = crate::json::parse_json(manifest).unwrap();
        lex.index_templates("builtin", info.get_array("render_templates").unwrap());
        lex.select_prose_scope("m", &Default::default());
        assert!(super::narrative_block(r"$\example{4}$", &lex).contains("<mi>Φ</mi>"));
    }

    #[test]
    fn search_and_popovers_share_scoped_titles_with_declaration_pages() {
        let dir = TestSite::new("title-scope");
        let cfg = dir.config(EXPECTED_SCHEMA);
        let manifest = r#"{"schema":"SCHEMA","render_templates":[],"modules":[
            {"id":"other","file":"other.json"},
            {"id":"m","file":"m.json","imports":["dep"],"title":"On $\\example{u}$"},
            {"id":"dep","file":"dep.json"}
        ]}"#;
        fs::write(dir.0.join("manifest.json"), manifest.replace("SCHEMA", EXPECTED_SCHEMA)).unwrap();
        for (module, symbol) in [("dep", "Φ"), ("other", "Ψ")] {
            let data = r#"{"schema":"SCHEMA","id":"OWNER","render_templates":[
                {"module":"OWNER","cat":"operator","m":"demo","arity":1,
                 "command":"example","template":"<mi>SYMBOL</mi><x1/>"}
            ],"items":[]}"#;
            fs::write(dir.0.join(format!("{module}.json")), data.replace("SCHEMA", EXPECTED_SCHEMA)
                .replace("OWNER", module).replace("SYMBOL", symbol)).unwrap();
        }
        let data = r#"{"schema":"SCHEMA","id":"m","render_templates":[],"items":[
            {"item":"decl","id":"m#fact","kind":"Lemma","marker":"fact",
             "title":"<b> $\\example{x}$","statement":[]},
            {"item":"decl","id":"m#plain","marker":"plain","title":"Plain"}
        ]}"#;
        fs::write(dir.0.join("m.json"), data.replace("SCHEMA", EXPECTED_SCHEMA)).unwrap();
        build_site(&cfg).unwrap();
        let raw = fs::read_to_string(cfg.out_dir.join("data/manifest.json")).unwrap();
        let manifest = parse_json(&raw).unwrap();
        let decls = manifest.get("decls").unwrap();
        let fact = decls.get_array("m#fact").unwrap();
        assert_eq!(fact[3].as_str(), Some(r"<b> $\example{x}$"));
        assert_eq!(decls.get_array("m#plain").unwrap().len(), 5);
        let page = fs::read_to_string(cfg.out_dir.join("library/m.html")).unwrap();
        let title = fact[5].as_str().unwrap();
        assert!(title.starts_with("&lt;b&gt;") && title.contains("<mi>Φ</mi>"));
        assert!(page.contains(title));
        let modules = manifest.get_array("modules").unwrap();
        let module_title = modules[1].as_array().unwrap()[3].as_str().unwrap();
        assert!(module_title.contains("<mi>Φ</mi>") && page.contains(module_title));
    }

    #[test]
    fn source_rules_preserve_index_variables_in_the_statement_and_proof() {
        let dir = TestSite::new("index");
        let cfg = dir.config(EXPECTED_SCHEMA);
        let manifest = r#"{"schema":"SCHEMA","lexicon_file":"lexicon.tsv","entry_module":"m",
            "modules":[{"id":"m","file":"m.json","path":"m.tex","declarations":1}]}"#;
        let module = r##"{"schema":"SCHEMA","id":"m","render_templates":[
            {"module":"m","cat":"operator","m":"space","arity":1,"template":"<msup><mi>ℝ</mi><x1/></msup>"}
        ],"items":[{"item":"decl","id":"m#fact","kind":"Theorem","marker":"fact",
            "source_tex":"\\label{fact} Let $I$ be a finite set.",
            "vars":[{"id":"v1","name":"I","role":"Hypothesis variable"}],
            "statement":[{"t":"ref","ref":"set/finite#finite","c":[{"t":"txt","v":"finite"}]},
                {"t":"txt","v":" "},{"t":"ref","ref":"builtin#set","c":[{"t":"txt","v":"set"}]},MATH],
            "has_proof":true,"proof":[{"k":"p","c":[MATH]}]}]}"##;
        let math = r#"{"t":"math","c":[{"t":"math_hint","cat":"operator","m":"space",
            "ref":"m#space","a":[[{"t":"var","vid":"v1","v":"I"}]]},
            {"t":"math_hint","cat":"operator","m":"removed","fallback":"original",
             "ref":"m#removed","a":[]}]}"#;
        fs::write(dir.0.join("manifest.json"), manifest.replace("SCHEMA", EXPECTED_SCHEMA)).unwrap();
        fs::write(dir.0.join("m.json"), module.replace("SCHEMA", EXPECTED_SCHEMA).replace("MATH", math)).unwrap();
        fs::write(dir.0.join("lexicon.tsv"), "operator\tremoved\t0\t<mi>stale</mi>\n").unwrap();
        let summary = build_site(&cfg).unwrap();
        assert_eq!(summary.lexicon_entries, 1);
        let page = fs::read_to_string(cfg.out_dir.join("library/m.html")).unwrap();
        assert!(!page.contains(" of size ") && !page.contains(">stale<"));
        assert!(page.contains(">original<") && page.contains("<mi>I</mi>"));
        let chunk = fs::read_dir(cfg.out_dir.join("data/chunks")).unwrap()
            .filter_map(Result::ok)
            .map(|e| fs::read_to_string(e.path()).unwrap())
            .find(|s| s.contains("m#fact")).unwrap();
        assert_eq!(chunk.matches("<mi>I</mi>").count(), 2);
        assert_eq!(chunk.matches(">original<").count(), 2);
        assert!(!chunk.contains(" of size ") && !chunk.contains(">stale<"));
    }

    #[test]
    fn imports_both_schemas_without_allowing_a_lexicon_to_replace_english() {
        let dir = TestSite::new("lexicon");
        fs::write(dir.0.join("lexicon.tsv"), "adj\twarm\t0\t<mi>REPLACED</mi>\n").unwrap();
        for (schema, phrase) in [
            (EXPECTED_SCHEMA, r#"{"t":"phrase","cat":"adj","m":"warm","c":[{"t":"txt","v":"is warm"}]}"#),
            (LEGACY_SCHEMA, r#"{"t":"hint","cat":"adj","prose":true,"m":"warm","a":[],"fb":[{"t":"txt","v":"is warm"}]}"#),
        ] {
            let cfg = dir.config(schema);
            let manifest = r#"{"schema":"SCHEMA","lexicon_file":"lexicon.tsv","entry_module":"m",
                "modules":[{"id":"m","file":"m.json","path":"m.tex","declarations":1}]}"#;
            let module = r#"{"schema":"SCHEMA","id":"m","items":[{"item":"decl","id":"m#fact",
                "kind":"Definition","marker":"fact","statement":[PHRASE]}]}"#;
            fs::write(dir.0.join("manifest.json"), manifest.replace("SCHEMA", schema)).unwrap();
            fs::write(dir.0.join("m.json"), module.replace("SCHEMA", schema).replace("PHRASE", phrase)).unwrap();
            let summary = build_site(&cfg).unwrap();
            assert_eq!(summary.lexicon_entries, 0);
            assert_eq!(summary.status, VerificationStatus::ParseOnly);
            let page = fs::read_to_string(cfg.out_dir.join("library/m.html")).unwrap();
            assert!(page.contains("is warm") && !page.contains("REPLACED"));
            let index = fs::read_to_string(cfg.out_dir.join("index.html")).unwrap();
            assert!(index.contains(schema));
            fs::write(dir.0.join("m.json"), r#"{"schema":"wrong","items":[]}"#).unwrap();
            assert!(build_site(&cfg).unwrap_err().contains("schema"));
        }
    }

    #[test]
    fn reports_graph_status_on_both_pages_and_in_site_manifest() {
        let dir = TestSite::new("status");
        for schema in [EXPECTED_SCHEMA, LEGACY_SCHEMA] {
            let cfg = dir.config(schema);
            for (fields, key, badge, counts) in [
                (r#""verified":true"#, "verified", "Verified", None),
                (r#""verified":false"#, "parse_only", "Parse-only", None),
                (
                    r#""verified":false,"graph_authority":{"source_axioms":0,"omitted_proofs":1}"#,
                    "completed_with_authority",
                    "Completed with authority",
                    Some("0 source axioms · 1 omitted proof"),
                ),
                (
                    r#""verified":false,"graph_authority":{"source_axioms":1,"omitted_proofs":0}"#,
                    "completed_with_authority",
                    "Completed with authority",
                    Some("1 source axiom · 0 omitted proofs"),
                ),
            ] {
                let manifest = format!(
                    r#"{{"schema":"{schema}",{fields},"modules":[{{"id":"m","file":"m.json"}}]}}"#
                );
                let module = format!(r#"{{"schema":"{schema}",{fields},"items":[]}}"#);
                fs::write(dir.0.join("manifest.json"), &manifest).unwrap();
                fs::write(dir.0.join("m.json"), module).unwrap();
                let result = build_site(&cfg).unwrap();
                assert_eq!(result.status.key(), key);
                if let Some(text) = counts {
                    assert!(result.status.summary().contains(text));
                }
                for page in ["index.html", "library/m.html"] {
                    let html = fs::read_to_string(cfg.out_dir.join(page)).unwrap();
                    assert!(html.contains(&format!(">{badge}</span>")));
                    assert_eq!(html.contains("flx-authority-note"), counts.is_some());
                    if let Some(text) = counts {
                        assert!(html.contains(text));
                    }
                }
                let raw = fs::read_to_string(cfg.out_dir.join("data/manifest.json")).unwrap();
                let site = parse_json(&raw).unwrap();
                assert_eq!(site.get_str("verification_status"), Some(key));
                assert_eq!(site.get_bool("verified"), Some(key == "verified"));
                assert_eq!(
                    site.get("graph_authority"),
                    parse_json(&manifest).unwrap().get("graph_authority")
                );
            }
        }
    }

    #[test]
    fn rejects_invalid_or_conflicting_authority_metadata() {
        for bad in [
            r#"{"verified":"true"}"#,
            r#"{"graph_authority":{"source_axioms":1,"omitted_proofs":0}}"#,
            r#"{"verified":true,"graph_authority":{"source_axioms":1,"omitted_proofs":0}}"#,
            r#"{"verified":false,"graph_authority":{"source_axioms":0,"omitted_proofs":0}}"#,
            r#"{"verified":false,"graph_authority":{"source_axioms":-1,"omitted_proofs":2}}"#,
            r#"{"verified":false,"graph_authority":{"source_axioms":1}}"#,
        ] {
            assert!(VerificationStatus::from_ir(&parse_json(bad).unwrap()).is_err());
        }

        let dir = TestSite::new("mismatch");
        let cfg = dir.config(EXPECTED_SCHEMA);
        fs::write(
            dir.0.join("manifest.json"),
            r#"{"schema":"felix-doc-ir-v2","verified":true,"modules":[{"id":"m","file":"m.json"}]}"#,
        )
        .unwrap();
        fs::write(
            dir.0.join("m.json"),
            r#"{"schema":"felix-doc-ir-v2","verified":false,"items":[]}"#,
        )
        .unwrap();
        assert!(build_site(&cfg)
            .unwrap_err()
            .contains("verification status"));
    }

    #[test]
    fn titles_recover_case_and_section_numbers_only_for_matching_headers() {
        let title = "the pde (proposition 2. 1)";
        let source = "\\begin{theorem} [The PDE\n (Proposition 2.1)]\\label{bound}";
        assert_eq!(
            declaration_title(title, source),
            "The PDE (Proposition 2.1)"
        );
        for other in ["", "\\begin{theorem}[Other]", "\\begin{theorem} [Missing"] {
            assert_eq!(declaration_title(title, other), title);
        }
    }
}
