//! Parser, validator, and template evaluator for Felix `lexicon.tsv` MathML render hints.
//!
//! Each template row has 4 tab-separated columns:
//! `category \t marker \t arity \t mathml-template`
//! where slots are written as `<x1/>`, `<x2/>`, ..., `<xN/>`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use crate::json::JsonValue;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Piece {
    Literal(String),
    Slot(usize),
}

/// A validated, parsed MathML template from `lexicon.tsv`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexiconTemplate {
    pieces: Vec<Piece>,
    arity: usize,
    used_slots: Vec<bool>,
    module: Option<String>,
}

impl LexiconTemplate {
    /// A root-level export can include the library directory in its module IDs.
    fn applies_to(&self, target: Option<&str>) -> bool {
        let Some(owner) = self.module.as_deref() else { return true };
        let Some((module, _)) = target.and_then(|id| id.split_once('#')) else {
            return false;
        };
        module == owner || module.strip_prefix("library/") == Some(owner)
    }

    /// Declared arity of this template.
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Returns `true` if the template references the 0-based argument slot `idx`.
    pub fn uses_slot(&self, idx: usize) -> bool {
        self.used_slots.get(idx).copied().unwrap_or(false)
    }

    /// Returns `true` if `self.arity == arity` and every slot `<x1/>..=<xN/>`
    /// appears at least once in the template.
    ///
    /// Heads with implicit parameters display these arguments separately.
    pub fn uses_all_slots(&self, arity: usize) -> bool {
        self.arity == arity && self.used_slots.iter().all(|&used| used)
    }

    /// Instantiates this template with pre-rendered MathML argument strings.
    pub fn render(&self, args: &[String]) -> Option<String> {
        // Repeated slots in nested templates can otherwise expand exponentially.
        const MAX_RENDERED_BYTES: usize = 256 * 1024;
        let mut out = String::new();
        for piece in &self.pieces {
            let part = match piece {
                Piece::Literal(lit) => lit,
                Piece::Slot(idx) => args.get(*idx)?,
            };
            if part.len() > MAX_RENDERED_BYTES - out.len() {
                return None;
            }
            out.push_str(part);
        }
        Some(out)
    }
}

type TemplateKey = (String, String, usize);
type ProseTarget = (TemplateKey, Option<String>);

#[derive(Debug, Clone, Default)]
pub struct RenderLexicon {
    entries: HashMap<TemplateKey, LexiconTemplate>,
    // A source export may contain the same marker in unrelated modules.
    source_entries: HashMap<String, HashMap<TemplateKey, LexiconTemplate>>,
    commands: HashMap<String, Vec<(String, TemplateKey)>>,
    infixes: HashMap<String, Vec<(String, TemplateKey)>>,
    indexed: HashMap<String, Vec<(String, TemplateKey)>>,
    prose_scope: Option<HashSet<String>>,
    prose_names: HashMap<(String, usize), Option<ProseTarget>>,
    prose_refs: HashMap<String, Option<(String, String)>>,
}

impl RenderLexicon {
    /// Narratives may refer to declarations in a later module. Never
    /// resolve a repeated, unqualified label to an arbitrary declaration.
    pub fn index_prose_ref(&mut self, marker: &str, id: &str, title: Option<&str>) {
        if marker.is_empty() || id.is_empty() {
            return;
        }
        self.prose_refs.entry(marker.to_owned())
            .and_modify(|value| {
                if value.as_ref().is_some_and(|(old, _)| old != id) {
                    *value = None;
                }
            })
            .or_insert_with(|| Some((
                id.to_owned(),
                title.filter(|s| !s.is_empty()).unwrap_or(marker).to_owned(),
            )));
    }

    pub fn prose_ref(&self, marker: &str) -> Option<(&str, &str)> {
        let (id, title) = self.prose_refs.get(marker)?.as_ref()?;
        Some((id, title))
    }

    pub fn load_file(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read lexicon {}: {e}", path.display()))?;
        Ok(Self::parse(&raw))
    }

    pub fn parse(content: &str) -> Self {
        let mut entries = HashMap::new();
        let mut module = None;
        for raw_line in content.lines() {
            let line = raw_line.trim_end_matches('\r');
            // Comments keep four-column lexicons usable by older readers.
            if let Some(path) = line.strip_prefix("# @module ") {
                module = Some(path.trim_end());
                continue;
            }
            if line == "# @global" {
                module = None;
                continue;
            }
            if line.trim().is_empty() || line.trim_start().starts_with('#') {
                continue;
            }
            let mut cols = line.splitn(4, '\t');
            let (Some(cat), Some(marker), Some(arity_str), Some(template)) =
                (cols.next(), cols.next(), cols.next(), cols.next())
            else {
                continue;
            };
            let cat = cat.trim();
            let marker = marker.trim();
            let tpl = template.trim();
            if !is_supported_category(cat) || marker.is_empty() || tpl.is_empty() {
                continue;
            }
            let Ok(arity) = arity_str.trim().parse::<usize>() else {
                continue;
            };
            let Some(mut parsed) = parse_template(tpl, arity) else {
                continue;
            };
            parsed.module = module.map(str::to_owned);
            entries.insert((cat.to_string(), marker.to_string(), arity), parsed);
        }
        Self {
            entries,
            ..Self::default()
        }
    }

    /// Register only the current module's templates. All markup goes through
    /// the same validator as lexicon.tsv. The field is absent in older IR.
    pub fn index_templates(&mut self, owner: &str, rules: &[JsonValue]) {
        let entries = self.source_entries.entry(owner.to_owned()).or_default();
        for rule in rules {
            if rule.get_str("module") != Some(owner) {
                continue;
            }
            let (Some(cat), Some(marker), Some(arity), Some(markup)) = (
                rule.get_str("cat"), rule.get_str("m"),
                rule.get_usize("arity"), rule.get_str("template"),
            ) else { continue };
            if !is_supported_category(cat) || marker.is_empty() || markup.is_empty() {
                continue;
            }
            if let Some(mut template) = parse_template(markup, arity) {
                template.module = Some(owner.to_owned());
                let key = (cat.to_owned(), marker.to_owned(), arity);
                let spelling = match (
                    rule.get_str("command"), rule.get_str("infix"), rule.get_str("indexed"),
                ) {
                    (Some(name), None, None) if !cat.ends_with("_neg") => Some((name, &mut self.commands)),
                    (None, Some(name), None) if cat == "operator" && arity == 2 => Some((name, &mut self.infixes)),
                    (None, None, Some(name)) if cat == "operator" && (1..=3).contains(&arity) => {
                        Some((name, &mut self.indexed))
                    }
                    _ => None,
                };
                if let Some((name, map)) = spelling.filter(|(s, _)| {
                    !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphabetic())
                }) {
                    let targets = map.entry(name.to_owned()).or_default();
                    let target = (owner.to_owned(), key.clone());
                    if !targets.contains(&target) {
                        targets.push(target);
                    }
                }
                entries.insert(key, template);
            }
        }
    }

    /// A single-module preview only sees local and imported declarations.
    /// The site shares one index across pages, so apply that same restriction
    /// before rendering untyped text. Cycles and duplicate imports are harmless.
    pub fn select_prose_scope(&mut self, module: &str, imports: &HashMap<&str, &[String]>) {
        let mut seen = HashSet::new();
        let mut todo = vec![module];
        while let Some(id) = todo.pop() {
            if seen.insert(id) {
                if let Some(deps) = imports.get(id) {
                    todo.extend(deps.iter().map(String::as_str));
                }
            }
        }
        self.prose_scope = Some(seen.into_iter().map(str::to_owned).collect());
    }

    fn visible(&self, module: &str) -> bool {
        module == "builtin" || self.prose_scope.as_ref().is_none_or(|scope| scope.contains(module))
    }

    fn unique_spelling(&self, entries: &[(String, TemplateKey)]) -> Option<&LexiconTemplate> {
        let mut targets = entries.iter()
            .filter(|(owner, _)| self.visible(owner));
        let (module, key) = targets.next()?;
        if targets.next().is_some() {
            return None;
        }
        self.source_entries.get(module)?.get(key)
    }

    pub fn source_infix(&self, name: &str) -> Option<&LexiconTemplate> {
        self.unique_spelling(self.infixes.get(name)?)
    }

    pub fn source_indexed(&self, name: &str) -> Option<&LexiconTemplate> {
        self.unique_spelling(self.indexed.get(name)?)
    }

    pub fn source_arity(&self, name: &str, bracketed: bool) -> Option<usize> {
        self.commands.get(name)?.iter()
            .filter(|(owner, key)| self.visible(owner)
                && (bracketed || key.0 != "structop" || key.2 == 0))
            .map(|(_, key)| key.2).max()
    }

    /// A spelling in prose has no checked symbol reference. Resolve only a
    /// unique visible head, and take any negative form from that same owner.
    pub fn source_command(&self, name: &str, arity: usize, neg: bool) -> Option<(&LexiconTemplate, bool)> {
        let mut targets = self.commands.get(name)?.iter()
            .filter(|(owner, key)| key.2 == arity && self.visible(owner));
        let (module, key) = targets.next()?;
        if targets.next().is_some() {
            return None;
        }
        let entries = self.source_entries.get(module)?;
        if neg {
            if let Some(tpl) = entries.get(&(format!("{}_neg", key.0), key.1.clone(), arity)) {
                return Some((tpl, false));
            }
        }
        Some((entries.get(key)?, neg))
    }

    /// A declaration's TeX command can differ from its marker (e.g. \identity
    /// and id). Only explicit declaration heads establish these spellings.
    /// Conflicting spellings have no unique meaning in untyped prose.
    pub fn index_prose_names(&mut self, nodes: &[JsonValue]) {
        for node in nodes {
            if let Some(children) = node.get_array("c") {
                self.index_prose_names(children);
            }
            if node_tag(node) != "math_hint" || node.get_bool("head") != Some(true) {
                continue;
            }
            let (Some(name), Some(cat), Some(marker), Some(args)) = (
                node.get_str("fallback"),
                node.get_str("cat"),
                node.get_str("m"),
                node.get_array("a"),
            ) else {
                continue;
            };
            if !matches!(cat, "operator" | "const" | "structop" | "relation" | "predicate") {
                continue;
            }
            let key = (cat.to_string(), marker.to_string(), args.len());
            let target = node.get_str("ref");
            let resolved = self.lookup_for(cat, marker, args.len(), target)
                .map(|_| (key, target.map(str::to_owned)));
            self.prose_names
                .entry((name.to_string(), args.len()))
                .and_modify(|known| {
                    if *known != resolved {
                        *known = None;
                    }
                })
                .or_insert(resolved);
        }
    }

    pub fn prose_template(&self, name: &str, arity: usize) -> Option<&LexiconTemplate> {
        if let Some(key) = self.prose_names.get(&(name.to_string(), arity)) {
            let ((cat, marker, arity), target) = key.as_ref()?;
            if target.as_deref().and_then(|s| s.split_once('#'))
                .is_some_and(|(owner, _)| owner != "builtin" && !self.visible(owner)) {
                return None;
            }
            return self.lookup_for(cat, marker, *arity, target.as_deref());
        }
        // Only legacy exports have a catalog of unqualified spellings.
        self.lookup_for("structop", name, arity, None)
            .or_else(|| self.lookup_for("const", name, arity, None))
            .or_else(|| self.lookup_for("operator", name, arity, None))
    }

    pub fn len(&self) -> usize {
        if self.source_entries.is_empty() {
            self.entries.len()
        } else {
            self.source_entries.values().map(HashMap::len).sum()
        }
    }

    /// Only mathematical categories are admitted, even for archived v1 exports.
    pub fn lookup_for(
        &self,
        cat: &str,
        marker: &str,
        arity: usize,
        target: Option<&str>,
    ) -> Option<&LexiconTemplate> {
        // A modern export is a complete snapshot, even if it contains
        // no rules. Never bring a deleted template back from a TSV file.
        if !self.source_entries.is_empty() {
            let (owner, _) = target?.split_once('#')?;
            return self.source_entries.get(owner)?
                .get(&(cat.to_owned(), marker.to_owned(), arity));
        }
        self.lookup(cat, marker, arity).filter(|tpl| tpl.applies_to(target))
    }

    fn lookup(&self, cat: &str, marker: &str, arity: usize) -> Option<&LexiconTemplate> {
        self.entries.get(&(cat.to_string(), marker.to_string(), arity))
    }

    #[cfg(test)]
    pub fn apply(&self, cat: &str, marker: &str, args: &[String]) -> Option<String> {
        let tpl = self.lookup(cat, marker, args.len())?;
        tpl.render(args)
    }
}

/// v1 combined English phrases and mathematical symbols in one tag.
/// Normalize before any lookup, including argument displays and prose indexing.
pub fn node_tag(node: &JsonValue) -> &str {
    match node.get_str("t").unwrap_or("") {
        "hint" if node.get_bool("prose") == Some(true)
            || node.get_array("fb").is_some()
            || node.get_str("cat").is_some_and(|cat| !is_supported_category(cat)) =>
        {
            "legacy_phrase"
        }
        "hint" => "math_hint",
        tag => tag,
    }
}

fn is_supported_category(cat: &str) -> bool {
    matches!(
        cat,
        "operator"
            | "relation"
            | "relation_neg"
            | "predicate"
            | "predicate_neg"
            | "structop"
            | "const"
    )
}

fn is_allowed_mathml_tag(tag: &str) -> bool {
    matches!(
        tag,
        "mrow"
            | "mi"
            | "mn"
            | "mo"
            | "mtext"
            | "mspace"
            | "ms"
            | "mfrac"
            | "msqrt"
            | "mroot"
            | "msub"
            | "msup"
            | "msubsup"
            | "munder"
            | "mover"
            | "munderover"
            | "mmultiscripts"
            | "mprescripts"
            | "mtable"
            | "mtr"
            | "mtd"
            | "mpadded"
            | "mphantom"
            | "mstyle"
            | "merror"
            | "semantics"
            | "annotation"
            | "menclose"
            | "mfenced"
    )
}

fn slot_digits(tag: &str) -> Option<&str> {
    let rest = tag.strip_prefix('x')?;
    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
        Some(rest)
    } else {
        None
    }
}

fn validate_attrs(attrs: &str) -> bool {
    let bytes = attrs.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let name_start = i;
        while i < bytes.len()
            && (bytes[i].is_ascii_alphanumeric()
                || matches!(bytes[i], b'-' | b'_' | b':'))
        {
            i += 1;
        }
        if i == name_start {
            return false;
        }
        let attr_name = &attrs[name_start..i];
        if (attr_name.len() >= 2 && attr_name[..2].eq_ignore_ascii_case("on"))
            || attr_name.eq_ignore_ascii_case("href")
            || attr_name.eq_ignore_ascii_case("xlink:href")
        {
            return false;
        }
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if bytes.get(i) != Some(&b'=') {
            return false;
        }
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let Some(&quote) = bytes.get(i) else {
            return false;
        };
        if quote != b'"' && quote != b'\'' {
            return false;
        }
        i += 1;
        let mut closed = false;
        while i < bytes.len() {
            if bytes[i] == b'<' || bytes[i] == b'>' {
                return false;
            }
            if bytes[i] == quote {
                i += 1;
                closed = true;
                break;
            }
            i += 1;
        }
        if !closed {
            return false;
        }
    }
    true
}

fn validate_template(tpl: &str, arity: usize) -> bool {
    if tpl.is_empty() {
        return false;
    }
    let bytes = tpl.as_bytes();
    let mut i = 0usize;
    let mut stack: Vec<&str> = Vec::new();

    while i < bytes.len() {
        match bytes[i] {
            b'>' => return false,
            b'<' => {
                let mut j = i + 1;
                let mut quote: Option<u8> = None;
                while j < bytes.len() {
                    let b = bytes[j];
                    match quote {
                        Some(q) => {
                            if b == q {
                                quote = None;
                            } else if b == b'<' {
                                return false;
                            }
                        }
                        None => {
                            if b == b'"' || b == b'\'' {
                                quote = Some(b);
                            } else if b == b'<' {
                                return false;
                            } else if b == b'>' {
                                break;
                            }
                        }
                    }
                    j += 1;
                }
                if j >= bytes.len() || quote.is_some() {
                    return false;
                }
                let inner = tpl[i + 1..j].trim();
                if inner.is_empty() || inner.starts_with('!') || inner.starts_with('?') {
                    return false;
                }
                if let Some(rest) = inner.strip_prefix('/') {
                    let close_name = rest.trim();
                    if close_name.is_empty()
                        || !close_name.bytes().all(|b| b.is_ascii_alphanumeric())
                    {
                        return false;
                    }
                    if stack.pop() != Some(close_name) {
                        return false;
                    }
                } else {
                    let self_closing = inner.ends_with('/');
                    let body = if self_closing {
                        inner[..inner.len() - 1].trim_end()
                    } else {
                        inner
                    };
                    if body.is_empty() {
                        return false;
                    }
                    let split_at = body
                        .bytes()
                        .position(|b| b.is_ascii_whitespace())
                        .unwrap_or(body.len());
                    let tag_name = &body[..split_at];
                    let attrs = body[split_at..].trim();
                    if let Some(digits) = slot_digits(tag_name) {
                        if !self_closing || !attrs.is_empty() {
                            return false;
                        }
                        let Ok(slot_1based) = digits.parse::<usize>() else {
                            return false;
                        };
                        if slot_1based == 0 || slot_1based > arity {
                            return false;
                        }
                    } else {
                        if !is_allowed_mathml_tag(tag_name) || !validate_attrs(attrs) {
                            return false;
                        }
                        if !self_closing {
                            stack.push(tag_name);
                        }
                    }
                }
                i = j + 1;
            }
            _ => {
                i += 1;
            }
        }
    }

    stack.is_empty()
}

fn parse_template(tpl: &str, arity: usize) -> Option<LexiconTemplate> {
    if arity > 1024 || tpl.len() > 65536 || !validate_template(tpl, arity) {
        return None;
    }
    let mut pieces = Vec::new();
    let mut used_slots = vec![false; arity];
    let bytes = tpl.as_bytes();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'<' && bytes.get(i + 1) == Some(&b'x') {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > i + 2 && bytes.get(j) == Some(&b'/') && bytes.get(j + 1) == Some(&b'>') {
                if let Ok(slot_1based) = tpl[i + 2..j].parse::<usize>() {
                    if slot_1based >= 1 && slot_1based <= arity {
                        if i > lit_start {
                            pieces.push(Piece::Literal(tpl[lit_start..i].to_string()));
                        }
                        let idx = slot_1based - 1;
                        used_slots[idx] = true;
                        pieces.push(Piece::Slot(idx));
                        i = j + 2;
                        lit_start = i;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    if lit_start < tpl.len() {
        pieces.push(Piece::Literal(tpl[lit_start..].to_string()));
    }
    Some(LexiconTemplate {
        module: None,
        pieces,
        arity,
        used_slots,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuses_oversized_or_incomplete_template_expansion() {
        let tpl = parse_template("<x1/><x1/>", 1).unwrap();
        assert_eq!(tpl.render(&[]), None);
        assert_eq!(tpl.render(&["a".repeat(131073)]), None);
        assert!(parse_template("<x1/>", usize::MAX).is_none());
    }

    #[test]
    fn module_paths_scope_templates_and_prose_heads() {
        let mut lex = RenderLexicon::parse(concat!(
            "# @module A/field\r\n",
            "operator\tunit\t0\t<mn>1</mn>\r\n",
            "# @global\n",
            "operator\tdefault\t0\t<mi>G</mi>\n",
        ));
        for id in ["A/field#unit", "library/A/field#unit"] {
            assert!(lex.lookup_for("operator", "unit", 0, Some(id)).is_some());
        }
        for id in [None, Some("unit"), Some("field#unit"), Some("copy/A/field#unit")] {
            assert!(lex.lookup_for("operator", "unit", 0, id).is_none());
        }
        assert!(lex.lookup_for("operator", "default", 0, None).is_some());
        let nodes = crate::json::parse_json(r#"[{"t":"math","c":[
            {"t":"math_hint","head":true,"cat":"operator","m":"unit","ref":"A/field#unit","fallback":"one","a":[]},
            {"t":"math_hint","head":true,"cat":"operator","m":"unit","ref":"B/field#unit","fallback":"local","a":[]}
        ]}]"#).unwrap();
        lex.index_prose_names(nodes.as_array().unwrap());
        assert!(lex.prose_template("one", 0).is_some());
        assert!(lex.prose_template("local", 0).is_none());
        assert!(lex.prose_template("unit", 0).is_none());
    }

    #[test]
    fn source_templates_override_stale_rows_but_never_cross_modules() {
        let mut lex = RenderLexicon::parse(concat!(
            "# @module A\noperator\tk\t0\t<mi>old</mi>\n",
            "# @global\nrelation\teq\t0\t<mo>=</mo>\n",
        ));
        let rules = crate::json::parse_json(r#"[
            {"module":"A","cat":"operator","m":"k","arity":0,"template":"<mi>α</mi>"},
            {"module":"B","cat":"operator","m":"k","arity":0,"template":"<mi>β</mi>"},
            {"module":"A","cat":"operator","m":"bad","arity":0,"template":"<script>x</script>"}
        ]"#).unwrap();
        let render = |lex: &RenderLexicon, owner: &str| {
            lex.lookup_for("operator", "k", 0, Some(owner))?.render(&[])
        };
        assert_eq!(render(&lex,"A#k").as_deref(), Some("<mi>old</mi>"));
        lex.index_templates("A", &[]);
        assert!(render(&lex, "A#k").is_none());
        lex.index_templates("A", rules.as_array().unwrap());
        assert!(render(&lex, "B#k").is_none());
        lex.index_templates("B", rules.as_array().unwrap());
        assert_eq!(render(&lex,"A#k").as_deref(), Some("<mi>α</mi>"));
        assert_eq!(render(&lex,"B#k").as_deref(), Some("<mi>β</mi>"));
        assert!(lex.lookup_for("operator", "bad", 0, Some("A#bad")).is_none());
        assert!(lex.lookup_for("relation", "eq", 0, Some("A#eq")).is_none());
        assert!(lex.lookup_for("relation", "eq", 0, None).is_none());
        assert_eq!(lex.len(), 2);
    }

    #[test]
    fn an_empty_snapshot_does_not_resurrect_unqualified_rows() {
        let mut lex = RenderLexicon::parse("operator\told\t0\t<mi>∞</mi>\n");
        assert!(lex.prose_template("old", 0).is_some());
        lex.index_templates("A", &[]);
        assert!(lex.prose_template("old", 0).is_none());
        assert!(lex.lookup_for("operator", "old", 0, Some("A#old")).is_none());
        assert!(lex.lookup_for("operator", "old", 0, Some("B#old")).is_none());
        assert_eq!(lex.len(), 0);
    }

    #[test]
    fn parses_and_applies_mathml_slots() {
        let tsv = "operator\tgenopens\t2\t<mi>GenOpens</mi><mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>\nrelation\tsubseteq\t0\t<mo>⊆</mo>\n";
        let lex = RenderLexicon::parse(tsv);
        assert_eq!(lex.len(), 2);
        assert_eq!(
            lex.apply("operator", "genopens", &["<mi>B</mi>".into(), "<mi>X</mi>".into()])
                .as_deref(),
            Some("<mi>GenOpens</mi><mo>(</mo><mi>B</mi><mo>,</mo><mi>X</mi><mo>)</mo>")
        );
        assert_eq!(lex.apply("relation", "subseteq", &[]).as_deref(), Some("<mo>⊆</mo>"));
    }

    #[test]
    fn ignores_english_templates_even_in_legacy_lexicons() {
        let tsv = "\
const\tRealField\t0\t<mi>ℝ</mi>
verb\tcomplex_has_circle_integral\t4\t<msub><mo>∮</mo><mrow><mo>|</mo><x2/><mo>-</mo><x3/><mo>|</mo><mo>=</mo><x4/></mrow></msub><x1/>
verb_neg\tdivides\t2\t<x1/><mo>∤</mo><x2/>
adj\tcompact\t1\t<x1/><mtext> compact</mtext>
adj_neg\tequal_mod\t3\t<x1/><mo>≢</mo><x2/><mo>(</mo><mi mathvariant=\"normal\">mod</mi><mspace width=\"0.2em\"/><x3/><mo>)</mo>
noun\tdimension\t1\t<mi mathvariant=\"normal\">dim</mi><mo>(</mo><x1/><mo>)</mo>
phrase\tteezero\t0\t<msub><mi>T</mi><mn>0</mn></msub>
structop\tcarrier\t1\t<mo>|</mo><x1/><mo>|</mo>
predicate\topen\t1\t<mi mathvariant=\"normal\">Open</mi><mo>(</mo><x1/><mo>)</mo>
";
        let lex = RenderLexicon::parse(tsv);
        assert_eq!(lex.len(), 3);
        assert_eq!(lex.apply("const", "RealField", &[]).as_deref(), Some("<mi>ℝ</mi>"));
        assert!(lex.lookup("predicate", "open", 1).is_some());
        assert!(lex.lookup("structop", "carrier", 1).is_some());
        assert!(lex.lookup("verb_neg", "divides", 2).is_none());
        assert!(lex.lookup("adj", "compact", 1).is_none());
        assert!(lex.lookup("noun", "dimension", 1).is_none());
        for cat in ["adj", "noun", "phrase", "phrase_neg"] {
            assert!(lex.lookup(cat, "teezero", 0).is_none());
        }
    }

    #[test]
    fn tracks_used_slots_accurately() {
        let tsv = "\
operator\tcomplete_op\t2\t<mo>⟨</mo><x1/><mo>,</mo><x2/><mo>⟩</mo>
operator\tomits_index\t3\t<mo>⟨</mo><x2/><mo>,</mo><x3/><mo>⟩</mo>
const\tRealField\t0\t<mi>ℝ</mi>
";
        let lex = RenderLexicon::parse(tsv);
        let complete = lex.lookup("operator", "complete_op", 2).unwrap();
        assert!(complete.uses_all_slots(2));
        assert!(complete.uses_slot(0));
        assert!(complete.uses_slot(1));
        assert!(!complete.uses_all_slots(3));

        let omits = lex.lookup("operator", "omits_index", 3).unwrap();
        assert!(!omits.uses_slot(0));
        assert!(omits.uses_slot(1));
        assert!(omits.uses_slot(2));
        assert!(!omits.uses_all_slots(3));
        assert_eq!(omits.arity(), 3);

        let zero = lex.lookup("const", "RealField", 0).unwrap();
        assert!(zero.uses_all_slots(0));
    }

    #[test]
    fn rejects_malformed_and_unsafe_templates() {
        let tsv = "\
operator\tbad_close_slot\t4\t<mi>Bad</mi><mo>(</mo><x1/><mo>,</mo><x2/><mo>,</mo><x3/><mo>,</x4><mo>)</mo>
operator\toob_slot\t2\t<x1/><mo>+</mo><x3/>
operator\tzero_slot\t1\t<x0/>
operator\tunbalanced\t1\t<msub><mi>A</mi><x1/>
operator\tscript_tag\t0\t<script>alert(1)</script>
operator\tevent_attr\t0\t<mi onclick=\"alert(1)\">x</mi>
operator\traw_gt\t2\t<x1/><mo>></mo><x2/>
unknowncat\tfoo\t0\t<mi>x</mi>
operator\tgood\t1\t<mi mathvariant=\"normal\">f</mi><mo>(</mo><x1/><mo>)</mo>
";
        let lex = RenderLexicon::parse(tsv);
        assert_eq!(lex.len(), 1);
        assert!(lex.lookup("operator", "good", 1).is_some());
        assert!(lex.lookup("operator", "bad_close_slot", 4).is_none());
        assert!(lex.lookup("operator", "oob_slot", 2).is_none());
        assert!(lex.lookup("operator", "zero_slot", 1).is_none());
        assert!(lex.lookup("operator", "unbalanced", 1).is_none());
        assert!(lex.lookup("operator", "script_tag", 0).is_none());
        assert!(lex.lookup("operator", "event_attr", 0).is_none());
        assert!(lex.lookup("operator", "raw_gt", 2).is_none());
        assert!(lex.lookup("unknowncat", "foo", 0).is_none());
    }
}
