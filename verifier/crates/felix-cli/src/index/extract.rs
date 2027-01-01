//! Source delimiters come from the scanner. Titles, phrases, premises and
//! conclusion shapes are presentation data, never inputs to elaboration.
use super::*;
use felix_syntax::scan::ChunkSpan;
use felix_syntax::{
    AdjectiveLexicalIdentity, Block, Chain, Defn, Formula, Lexicon, Located, Pattern, Relation,
    Stmt, Token, VerificationScan,
};

fn pattern(p: &Pattern) -> String {
    p.0.iter()
        .map(|t| {
            t.as_ref()
                .map_or_else(|| "_".into(), Token::to_display_text)
        })
        .collect::<Vec<String>>()
        .join(" ")
}

fn notation(delta: &Lexicon) -> Vec<String> {
    let mut result = Vec::new();
    for (precedence, table) in delta.mixfix_table.iter().enumerate() {
        for item in table.values() {
            result.push(format!(
                "{} ({} slots, {:?}, precedence {precedence})",
                pattern(&item.pattern),
                item.pattern.arity(),
                item.assoc
            ));
        }
    }
    for (spec, _) in &delta.bindings {
        result.push(format!(
            "\\{} ({} slots, index in slot {})",
            spec.command, spec.arity, spec.slot
        ));
    }
    for (constant, _, _) in &delta.typed_constants {
        result.push(format!("{constant} (typed constant)"));
    }
    for (pred, _) in &delta.prefix_predicates {
        result.push(format!("\\{} ({} slots)", pred.command, pred.arity));
    }
    for symbol in &delta.struct_funs {
        result.push(format!("\\{} (field)", symbol.0));
    }
    for symbol in &delta.relation_symbols {
        result.push(format!(
            "_ {} _ ({} parameters)",
            symbol.token, symbol.parameter_arity
        ));
    }
    for v in &delta.verbs {
        result.extend([pattern(&v.sg), pattern(&v.pl)]);
    }
    for adj in delta.adj_ls.iter().chain(&delta.adj_rs) {
        let (AdjectiveLexicalIdentity::User(p)
        | AdjectiveLexicalIdentity::Intrinsic { pattern: p, .. }) = &adj.identity;
        result.push(format!("is {}", pattern(p)));
    }
    for noun in delta
        .nouns
        .iter()
        .chain(&delta.struct_nouns)
        .chain(&delta.funs)
    {
        result.extend([pattern(&noun.pattern.sg), pattern(&noun.pattern.pl)]);
    }
    result.sort();
    result.dedup();
    result
}

fn shape(statement: &Stmt) -> String {
    match statement {
        Stmt::Formula(Formula::Chain(Chain::Base {
            relation: Relation::Symbol(_, symbol, _),
            ..
        })) => format!("relation {}", symbol.token),
        Stmt::Formula(Formula::Predicate(_, predicate, _, _)) => {
            format!("predicate \\{}", predicate.command)
        }
        Stmt::Formula(Formula::Connected(_, conn, _, _))
        | Stmt::Connected {
            connective: conn, ..
        } => format!("{conn:?}"),
        Stmt::Formula(Formula::SetMap(..)) => "map".into(),
        Stmt::Formula(_) => "formula".into(),
        Stmt::VerbPhrase { .. } => "verb phrase".into(),
        Stmt::Noun { .. } => "noun".into(),
        Stmt::Struct(..) | Stmt::ExactStruct(..) => "structure".into(),
        Stmt::Neg(..) => "negation".into(),
        Stmt::Exists(..) => "exists".into(),
        Stmt::QuantPhrase { .. } | Stmt::SymbolicQuantified { .. } => "quantified".into(),
    }
}

fn statement_info(block: &Block) -> (usize, String) {
    match block {
        Block::Axiom { axiom, .. } => (axiom.assumptions.len(), shape(&axiom.statement)),
        Block::Claim { claim, .. } => (claim.assumptions.len(), shape(&claim.statement)),
        Block::Defn { defn, .. } | Block::Abbreviation { defn, .. } => match defn {
            Defn::Predicate { assumptions, .. } => {
                (assumptions.len(), "predicate definition".into())
            }
            Defn::Fun { assumptions, .. } | Defn::Op { assumptions, .. } => {
                (assumptions.len(), "function definition".into())
            }
            Defn::TypedConstant {
                binding: Some(_), ..
            } => (0, "binding command".into()),
            Defn::TypedConstant { .. } => (0, "typed constant".into()),
        },
        Block::Struct { struct_decl, .. } => (struct_decl.assumptions.len(), "structure".into()),
        Block::Construction { construction, .. } => {
            (construction.assumptions.len(), "construction".into())
        }
        Block::Signature { signature, .. } => (signature.assumptions.len(), "signature".into()),
        Block::RecursiveDefinition { recursive, .. } => {
            (recursive.assumptions.len(), "recursive definition".into())
        }
        _ => (0, String::new()),
    }
}

fn body(
    text: &str,
    tokens: &[Located<Token>],
    span: &ChunkSpan,
    premises: usize,
    decl: &mut Declaration,
) -> Result<(), String> {
    decl.statement = text[span.range.clone()].to_owned();
    let Some(label) = tokens
        .iter()
        .position(|t| matches!(t.value, Token::Label(_)))
    else {
        return Ok(());
    };
    let body = &tokens[label + 1..];
    let starts = &span.token_starts[label + 1..];
    // A single "Suppose A and B." can give two AST assumptions.
    let conclusion = if premises == 0 {
        body
    } else {
        felix_syntax::adapt::skip_leading_assumptions(body)
    };
    let prefix = &body[..body.len() - conclusion.len()];
    let mut begin = 0;
    for (i, t) in prefix.iter().enumerate() {
        if matches!(&t.value,Token::Symbol(s) if s==".")
            && (i + 1 == prefix.len()
                || matches!(&prefix[i+1].value, Token::Word(w) if matches!(w.as_str(),"suppose"|"assume"|"let")))
        {
            if !text[starts[i]..].starts_with('.') {
                return Err(format!("invalid premise end at {}", t.location));
            }
            decl.premises
                .push(text[starts[begin]..=starts[i]].to_owned());
            begin = i + 1;
        }
    }
    if !conclusion.is_empty() {
        let close = starts[starts.len() - 1];
        decl.conclusion = text[starts[prefix.len()]..close].trim().to_owned();
    }
    Ok(())
}

pub(super) fn extract(
    module: &mut Module,
    text: &str,
    scan: &VerificationScan,
    parsed: Option<&[Block]>,
    deltas: &[(usize, Lexicon)],
) {
    if let Err(error) = populate(module, text, scan, parsed, deltas) {
        module.issue = error;
        module.declarations.clear();
        module.usages.clear();
    }
}

fn populate(
    module: &mut Module,
    text: &str,
    scan: &VerificationScan,
    parsed: Option<&[Block]>,
    deltas: &[(usize, Lexicon)],
) -> Result<(), String> {
    let mut owner = String::new();
    let mut primary = None;
    module.declarations.clear();
    module.usages.clear();
    for (index, span) in scan.chunk_spans(text).enumerate() {
        let span = span?;
        let chunk = &scan.chunks[index];
        let Some(Located {
            value: Token::BeginEnv(kind),
            location,
            ..
        }) = chunk.first()
        else {
            return Err("missing environment opener in index".into());
        };
        let through_line = span.end_line;
        let through_column = span.end_column;
        if kind != "proof" {
            let mut labels = chunk.iter().filter_map(|t| match &t.value {
                Token::Label(label) => Some((label, &t.location)),
                _ => None,
            });
            owner = labels.next().map_or_else(
                || format!("@{}:{}", location.line, location.column),
                |(name, _)| name.clone(),
            );
            let (premises, shape) = parsed
                .and_then(|p| p.get(index))
                .map(statement_info)
                .unwrap_or_default();
            let notation = deltas
                .binary_search_by_key(&index, |item| item.0)
                .ok()
                .map(|pos| notation(&deltas[pos].1))
                .unwrap_or_default();
            let mut parameters = Vec::new();
            let mut seen = HashSet::new();
            for t in chunk {
                if let Token::Variable(name) = &t.value {
                    if seen.insert(name) {
                        parameters.push(t.value.to_display_text());
                    }
                }
                if parameters.len() >= 128 {
                    break;
                }
            }
            let mut decl = Declaration {
                marker: owner.clone(),
                kind: kind.clone(),
                line: location.line,
                column: location.column,
                through_line,
                through_column,
                notation,
                shape,
                parameters,
                ..Declaration::default()
            };
            body(text, chunk, &span, premises, &mut decl)?;
            primary = Some(module.declarations.len());
            module.declarations.push(decl);
            if kind == "struct" {
                for (label, loc) in labels {
                    module.declarations.push(Declaration {
                        marker: label.clone(),
                        kind: "structure_member".into(),
                        line: loc.line,
                        column: loc.column,
                        through_line,
                        through_column,
                        statement: format!("structure member of {owner}"),
                        ..Declaration::default()
                    });
                }
            }
        } else if let Some(i) = primary {
            let decl = &mut module.declarations[i];
            decl.through_line = through_line;
            decl.through_column = through_column;
            decl.omitted =
                usize::from(chunk.iter().any(
                    |t| matches!(&t.value,Token::Word(w) if w.eq_ignore_ascii_case("omitted")),
                ));
        }
        for token in chunk {
            let (command, refs) = match &token.value {
                Token::CommandReference(command, refs) => (command.as_str(), refs),
                Token::Ref(refs) => ("ref", refs),
                _ => continue,
            };
            for marker in refs {
                module.usages.push(Usage {
                    marker: marker.clone(),
                    owner: owner.clone(),
                    command: command.to_owned(),
                    line: token.location.line,
                    column: token.location.column,
                });
            }
        }
    }
    Ok(())
}

#[test]
fn binding_slots_do_not_count_as_premises() {
    use felix_syntax::{
        adapt_lexicon_for_chunk, scan_complete_verification_text, FelixParser, SourceDescriptor,
    };
    let text = r"\begin{definition}\label{bind_here}
      $\Bind{2}{\BindHere}:\Set\to(\Set\to\Set)\to\Set
        =\fun{I:\Set}{\fun{F:\Set\to\Set}{I}}$.
      \end{definition}";
    let scan = scan_complete_verification_text(SourceDescriptor::anonymous(), text).unwrap();
    let mut lexicon = Lexicon::builtins();
    let chunk = &scan.chunks[0];
    adapt_lexicon_for_chunk(&mut lexicon, chunk).unwrap();
    let block = FelixParser::from_lexicon(&lexicon)
        .parse_block(chunk)
        .unwrap();
    assert_eq!(statement_info(&block), (0, "binding command".into()));
}

#[test]
fn mismatched_source_marks_the_module_failed_without_partial_records() {
    let text = r"\begin{lemma} $x=x$. \end{lemma}";
    let scan = felix_syntax::scan_complete_verification_text(
        felix_syntax::SourceDescriptor::anonymous(),
        &text.repeat(2),
    )
    .unwrap();
    let mut module = Module::default();
    extract(&mut module, text, &scan, None, &[]);
    assert!(!module.issue.is_empty());
    assert!(module.declarations.is_empty());
    assert!(module.usages.is_empty());
}
