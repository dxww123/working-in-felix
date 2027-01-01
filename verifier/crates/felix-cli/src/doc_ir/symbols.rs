use super::*;

#[derive(Debug, Clone, Default)]
pub(super) struct ModuleSymbols {
    markers: HashMap<String, String>,
    adjectives: HashMap<String, String>,
    adj_markers: HashMap<String, String>,
    struct_ops: HashMap<String, String>,
    typed_consts: HashMap<String, String>,
}

impl ModuleSymbols {
    fn entry_count(&self) -> usize {
        self.markers.len()
            + self.adjectives.len()
            + self.adj_markers.len()
            + self.struct_ops.len()
            + self.typed_consts.len()
    }

    fn merge_from(&mut self, other: &ModuleSymbols) {
        fn merge(dst: &mut HashMap<String, String>, src: &HashMap<String, String>) {
            // Diamond imports often repeat a whole shared vocabulary.
            for (key, value) in src {
                if dst.get(key) != Some(value) {
                    dst.insert(key.clone(), value.clone());
                }
            }
        }
        merge(&mut self.markers, &other.markers);
        merge(&mut self.adjectives, &other.adjectives);
        merge(&mut self.adj_markers, &other.adj_markers);
        merge(&mut self.struct_ops, &other.struct_ops);
        merge(&mut self.typed_consts, &other.typed_consts);
    }

    pub(super) fn resolve_marker(&self, marker: &str) -> Option<&str> {
        self.markers.get(marker).map(String::as_str)
    }

    pub(super) fn resolve_adj(&self, item: &AdjectiveLexicalItem) -> Option<&str> {
        match &item.identity {
            AdjectiveLexicalIdentity::Intrinsic { pattern, marker } => self
                .markers
                .get(&marker.0)
                .or_else(|| self.adjectives.get(&pattern_key(pattern)))
                .map(String::as_str),
            AdjectiveLexicalIdentity::User(pattern) => self
                .adjectives
                .get(&pattern_key(pattern))
                .map(String::as_str),
        }
    }

    pub(super) fn resolve_adj_marker(&self, item: &AdjectiveLexicalItem) -> Option<String> {
        match &item.identity {
            AdjectiveLexicalIdentity::Intrinsic { marker, .. } => Some(marker.0.clone()),
            AdjectiveLexicalIdentity::User(pattern) => {
                let pk = pattern_key(pattern);
                self.adj_markers
                    .get(&pk)
                    .cloned()
                    .or_else(|| {
                        self.adjectives
                            .get(&pk)
                            .and_then(|id| id.rsplit_once('#').map(|(_, m)| m.to_string()))
                    })
                    .or_else(|| {
                        if pattern.0.len() == 1 {
                            if let Some(Token::Command(c)) = &pattern.0[0] {
                                return Some(c.clone());
                            }
                        }
                        None
                    })
            }
        }
    }

    pub(super) fn resolve_struct_op(&self, sym: &str) -> Option<&str> {
        self.struct_ops
            .get(sym)
            .or_else(|| self.markers.get(sym))
            .map(String::as_str)
            .or_else(|| (sym == "carrier").then_some("builtin#struct_agg"))
    }

    pub(super) fn resolve_typed_const(&self, tok: &Token) -> Option<&str> {
        let key = token_key(tok);
        self.typed_consts
            .get(&key)
            .or_else(|| match tok {
                Token::Command(c) | Token::Word(c) | Token::Symbol(c) => self.markers.get(c),
                _ => None,
            })
            .map(String::as_str)
    }
}

pub(super) fn token_key(tok: &Token) -> String {
    match tok {
        Token::Word(w) => format!("w:{}", w.to_ascii_lowercase()),
        Token::Variable(v) => format!("v:{v}"),
        Token::Symbol(s) => format!("s:{s}"),
        Token::Integer(n) => format!("i:{n}"),
        Token::Command(c) => format!("c:{c}"),
        Token::ParenL => "(".to_string(),
        Token::ParenR => ")".to_string(),
        Token::BracketL => "[".to_string(),
        Token::BracketR => "]".to_string(),
        Token::VisibleBraceL => "{".to_string(),
        Token::VisibleBraceR => "}".to_string(),
        Token::InvisibleBraceL => "il".to_string(),
        Token::InvisibleBraceR => "ir".to_string(),
        other => format!("o:{other}"),
    }
}

pub(super) fn pattern_key(pat: &Pattern) -> String {
    let mut out = String::new();
    for (idx, part) in pat.0.iter().enumerate() {
        if idx > 0 {
            out.push(' ');
        }
        match part {
            None => out.push('_'),
            Some(tok) => out.push_str(&token_key(tok)),
        }
    }
    out
}

/// One table per live dependency. Transfer ownership to the final consumer
/// when possible, avoiding a clone along a chain of single imports.
pub(super) struct SymbolExports {
    remaining: Vec<usize>,
    tables: Vec<Option<Arc<ModuleSymbols>>>,
}

impl SymbolExports {
    pub fn new(sources: &[DocSource]) -> Self {
        let mut remaining = vec![0; sources.len()];
        for source in sources {
            for &dep in &source.imports {
                remaining[dep] += 1;
            }
        }
        Self {
            remaining,
            tables: vec![None; sources.len()],
        }
    }

    pub fn retain(&mut self, owner: usize, symbols: ModuleSymbols) {
        if self.remaining[owner] > 0 {
            self.tables[owner] = Some(Arc::new(symbols));
        }
    }

    pub fn imports(&mut self, source: &DocSource) -> ModuleSymbols {
        let mut present = Vec::with_capacity(source.imports.len());
        for &dep in &source.imports {
            self.remaining[dep] -= 1;
            let table = if self.remaining[dep] == 0 {
                self.tables[dep].take()
            } else {
                self.tables[dep].clone()
            };
            present.push(table.expect("exported symbols in dependency order"));
        }
        let Some((largest, _)) = present
            .iter()
            .enumerate()
            .max_by_key(|(_, s)| s.entry_count())
        else {
            return ModuleSymbols::default();
        };
        let mut merged = Arc::unwrap_or_clone(present.swap_remove(largest));
        for other in present {
            merged.merge_from(&other);
        }
        merged
    }
}

pub(super) fn register_marker(mod_id: &str, marker: &str, syms: &mut ModuleSymbols) {
    syms.markers
        .insert(marker.to_owned(), format!("{mod_id}#{marker}"));
}

pub(super) fn register_adjective(
    marker: &str,
    item: &AdjectiveLexicalItem,
    decl_id: String,
    syms: &mut ModuleSymbols,
) {
    let (pattern, name) = match &item.identity {
        AdjectiveLexicalIdentity::User(pat) => (pat, marker),
        AdjectiveLexicalIdentity::Intrinsic { pattern, marker: m } => {
            syms.markers.insert(m.0.clone(), decl_id.clone());
            (pattern, m.0.as_str())
        }
    };
    let key = pattern_key(pattern);
    syms.adjectives.insert(key.clone(), decl_id);
    syms.adj_markers.insert(key, name.to_owned());
}

pub(super) fn register_constant(token: &Token, decl_id: String, syms: &mut ModuleSymbols) {
    syms.typed_consts.insert(token_key(token), decl_id.clone());
    if let Token::Command(c) | Token::Word(c) = token {
        syms.markers.insert(c.clone(), decl_id);
    }
}

pub(super) const PRELUDE_ALIASES: [(&str, &str); 11] = [
    ("emptyset", "emptyset"),
    ("upair", "pairset_iff"),
    ("pair", "pair_eq_iff"),
    ("fst", "fst_eq"),
    ("snd", "snd_eq"),
    ("pow", "pow_iff"),
    ("unions", "unions_iff"),
    ("cumul", "universe_contains"),
    ("lfp", "lfp_fixed"),
    ("choice", "choice_member"),
    ("repl", "universe_replacement_closed"),
];

pub(super) fn register_prelude_builtin_aliases(mod_id: &str, syms: &mut ModuleSymbols) {
    for (op_marker, prop_marker) in PRELUDE_ALIASES {
        let target = format!("{mod_id}#{prop_marker}");
        if syms.markers.contains_key(prop_marker) && !syms.markers.contains_key(op_marker) {
            syms.markers.insert(op_marker.to_string(), target);
        }
    }
}

pub(super) fn register_block_symbols(mod_id: &str, block: &Block, syms: &mut ModuleSymbols) {
    match block {
        Block::Axiom { marker, .. } | Block::Claim { marker, .. } => {
            register_marker(mod_id, &marker.0, syms);
        }
        Block::Defn { marker, defn, .. } | Block::Abbreviation { marker, defn, .. } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            match defn {
                Defn::Predicate { head, .. } => match head {
                    DefnHead::Adj(_, adj) => {
                        register_adjective(&marker.0, &adj.item, decl_id, syms)
                    }
                    DefnHead::Verb(_, verb) => {
                        syms.markers.insert(verb.item.marker.0.clone(), decl_id);
                    }
                    DefnHead::Noun(_, noun) => {
                        syms.markers.insert(noun.item.marker.0.clone(), decl_id);
                    }
                    DefnHead::SymbolicPredicate(_, m, _) => {
                        syms.markers.insert(m.0.clone(), decl_id);
                    }
                    DefnHead::Rel(_, rel, _, _) => {
                        syms.markers.insert(rel.marker.0.clone(), decl_id);
                    }
                },
                Defn::Fun { head, .. } => {
                    syms.markers.insert(head.phrase.marker.0.clone(), decl_id);
                }
                Defn::Op { head, .. } => {
                    syms.markers.insert(head.symbol.marker.0.clone(), decl_id);
                }
                Defn::TypedConstant { token, .. } => register_constant(token, decl_id, syms),
            }
        }
        Block::Signature {
            marker, signature, ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            match &signature.head {
                SignatureHead::TypedConstant { token, .. } => {
                    register_constant(token, decl_id, syms)
                }
                SignatureHead::Adj(_, adj) => {
                    register_adjective(&marker.0, &adj.item, decl_id, syms)
                }
                SignatureHead::Symbolic(pat, _) => {
                    syms.markers.insert(pat.symbol.marker.0.clone(), decl_id);
                }
            }
        }
        Block::Struct {
            marker,
            struct_decl,
            ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            syms.markers
                .insert(struct_decl.name.marker.0.clone(), decl_id.clone());
            for field in &struct_decl.fields {
                let target = match &field.label {
                    Some(lbl) => {
                        let f_id = format!("{mod_id}#{}", lbl.0);
                        syms.markers.insert(lbl.0.clone(), f_id.clone());
                        f_id
                    }
                    None => decl_id.clone(),
                };
                syms.struct_ops.insert(field.symbol.0.clone(), target);
            }
            for (ax_marker, _) in &struct_decl.axioms {
                syms.markers
                    .insert(ax_marker.0.clone(), format!("{mod_id}#{}", ax_marker.0));
            }
            for (parent_app, opt_label) in &struct_decl.parents {
                if let Some(lbl) = opt_label {
                    syms.markers.insert(lbl.0.clone(), decl_id.clone());
                }
                let inherit_m = format!("{}inherit_{}", marker.0, parent_app.phrase.marker.0);
                syms.markers.insert(inherit_m, decl_id.clone());
            }
        }
        Block::Construction {
            marker,
            construction,
            ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            syms.markers
                .insert(construction.head.symbol.marker.0.clone(), decl_id);
        }
        Block::Instance {
            marker, instance, ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            register_constant(&instance.token, decl_id, syms);
        }
        Block::Inductive {
            marker, inductive, ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            syms.markers
                .insert(inductive.head.symbol.marker.0.clone(), decl_id.clone());
            for suffix in ["_dom_subset", "_fixed", "_cases", "_induct"] {
                syms.markers
                    .insert(format!("{}{suffix}", marker.0), decl_id.clone());
            }
            for idx in 1..=inductive.intros.len() {
                syms.markers
                    .insert(format!("{}_intro_{idx}", marker.0), decl_id.clone());
            }
        }
        Block::Datatype {
            marker, datatype, ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            if let Expr::Op(_, item, _) = &datatype.head {
                syms.markers.insert(item.marker.0.clone(), decl_id.clone());
            }
            for (idx, clause) in datatype.clauses.iter().enumerate() {
                if let Expr::Op(_, item, _) = &clause.element {
                    syms.markers.insert(item.marker.0.clone(), decl_id.clone());
                }
                let n = idx + 1;
                syms.markers
                    .insert(format!("{}_intro_{n}", marker.0), decl_id.clone());
                syms.markers
                    .insert(format!("{}_inj_{n}", marker.0), decl_id.clone());
            }
            for suffix in ["_cases", "_induct", "_pred_induct"] {
                syms.markers
                    .insert(format!("{}{suffix}", marker.0), decl_id.clone());
            }
        }
        Block::RecursiveDefinition {
            marker, recursive, ..
        } => {
            let decl_id = format!("{mod_id}#{}", marker.0);
            syms.markers.insert(marker.0.clone(), decl_id.clone());
            match &recursive.head {
                RecursiveHead::Function(pat) => {
                    syms.markers.insert(pat.symbol.marker.0.clone(), decl_id);
                }
                RecursiveHead::Predicate(_, m, _) => {
                    syms.markers.insert(m.0.clone(), decl_id);
                }
            }
        }
        Block::Proof { .. } => {}
    }
}
