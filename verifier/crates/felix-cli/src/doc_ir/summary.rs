//! Presentation-only projections of the scanner and lexical plan. A plain
//! claim needs a target, and a single new surface needs just its lexical
//! identity. Reused notation, compound declarations and unusual headers take
//! the full grammar path so inherited symbols and generated labels stay exact.
use super::*;
use felix_syntax::Lexicon;

enum Head<'a> {
    Proof,
    Marker(&'a str),
    Adjective(&'a str, &'a AdjectiveLexicalItem),
    Constant(&'a str, &'a Token),
    Parse,
}

fn lexical_head<'a>(marker: &'a str, delta: &'a Lexicon) -> Head<'a> {
    if delta.entry_count_hint() != 1 {
        return Head::Parse;
    }
    if let Some(adj) = delta.adj_ls.first().or_else(|| delta.adj_rs.first()) {
        return Head::Adjective(marker, adj);
    }
    if let Some((token, _, _)) = delta.typed_constants.first() {
        return Head::Constant(marker, token);
    }
    let name = delta
        .mixfix_table
        .iter()
        .find_map(|level| level.values().next().map(|item| &item.marker))
        .or_else(|| delta.prefix_predicates.first().map(|(_, m)| m))
        .or_else(|| delta.relation_symbols.first().map(|r| &r.marker))
        .or_else(|| delta.verbs.first().map(|v| &v.marker))
        .or_else(|| delta.nouns.first().map(|n| &n.marker))
        .or_else(|| delta.funs.first().map(|f| &f.marker));
    if name.is_some_and(|m| m.0 == marker) {
        Head::Marker(marker)
    } else {
        Head::Parse
    }
}

fn heads(plan: &PlannedModuleLexicon) -> Vec<Head<'_>> {
    let deltas = plan.chunk_deltas();
    plan.scan()
        .chunks
        .iter()
        .enumerate()
        .map(|(idx, chunk)| {
            let Some(Token::BeginEnv(env)) = chunk.first().map(|t| &t.value) else {
                return Head::Parse;
            };
            if env == "proof" {
                return Head::Proof;
            }
            let Some(Token::Label(marker)) = chunk.get(1).map(|t| &t.value) else {
                return Head::Parse;
            };
            match env.as_str() {
                "axiom" | "claim" | "proposition" | "theorem" | "lemma" | "corollary"
                | "composition" | "classification" => Head::Marker(marker),
                "definition"
                | "abbreviation"
                | "signature"
                | "instance"
                | "construction"
                | "recursive-definition" => match deltas.binary_search_by_key(&idx, |(i, _)| *i) {
                    Ok(pos) => lexical_head(marker, &deltas[pos].1),
                    Err(_) => Head::Parse,
                },
                _ => Head::Parse,
            }
        })
        .collect()
}

pub(super) fn summarize(
    source: &DocSource,
    plan: &PlannedModuleLexicon,
    syms: &mut ModuleSymbols,
    rules: &mut Vec<display::Rule>,
) -> Result<(), ExportError> {
    let mut heads = heads(plan);
    // Reuse selected parsing for annotated heads. Keep upstream proofs and
    // unrelated declarations on the existing summary-only path.
    let chunks = &plan.scan().chunks;
    let mut annotated = HashMap::<usize, Vec<&str>>::new();
    let mut pos = 0;
    for (line, d) in &source.display_comments {
        while pos < chunks.len() && chunks[pos].last().is_none_or(|t| t.location.line <= *line) {
            pos += 1;
        }
        if pos < chunks.len()
            && chunks[pos][0].location.line < *line
            && !matches!(heads[pos], Head::Proof)
        {
            heads[pos] = Head::Parse;
            annotated.entry(pos).or_default().push(d);
        }
    }
    let blocks = if heads.iter().any(|head| matches!(head, Head::Parse)) {
        crate::diagnostics::parse_selected(plan, |i| matches!(heads[i], Head::Parse))
            .map_err(|err| ExportError::parse(plan.path(), err))?
    } else {
        Vec::new()
    };
    let mut blocks = blocks.into_iter();
    let id = &source.id;
    for (index, head) in heads.into_iter().enumerate() {
        match head {
            Head::Proof => continue,
            Head::Marker(marker) => register_marker(id, marker, syms),
            Head::Adjective(marker, item) => {
                register_marker(id, marker, syms);
                register_adjective(marker, item, format!("{id}#{marker}"), syms);
            }
            Head::Constant(marker, token) => {
                register_marker(id, marker, syms);
                register_constant(token, format!("{id}#{marker}"), syms);
            }
            Head::Parse => {
                let block = blocks.next().expect("one block per requested declaration");
                if let Some(comments) = annotated.get(&index) {
                    display::collect(id, &block, comments, rules);
                }
                register_block_symbols(id, &block, syms);
            }
        }
    }
    if source.is_prelude {
        register_prelude_builtin_aliases(id, syms);
        rules.extend(display::primitives(Some((id, syms))));
    }
    Ok(())
}
