//! Dynamic lexicon extraction and adaptation (`Felix.Syntax.Adapt`).
//!
//! Faithfully implements block-level syntax adaptation for all 8 adapting
//! environments (`definition`, `abbreviation`, `signature`, `struct`,
//! `instance`, `construction`, `inductive`, `datatype`, `recursive-definition`),
//! including `\verbbase`, fixity pragmas, `isAdjR` classification,
//! `guessNounPlural`, and `FieldEnvelope` structure operation extraction.

use crate::abstract_ast::{
    AdjectiveLexicalIdentity, AdjectiveLexicalItem, AdjectiveSide, Associativity, ConcreteType,
    LexicalItemSgPl, Marker, MixfixItem, Pattern, PrefixPredicate, RelationSymbol, SgPl,
    StructSymbol, VerbLexicalItem,
};
use crate::lexicon::{
    derive_verb_surfaces, guess_noun_plural, is_adj_r, is_preposition, Lexicon, LexiconMergeError,
    SyntaxBudget,
};
use crate::limits::{ResourceLimit, BLOCK_TOKENS};
use crate::location::Located;
use crate::token::Token;
use std::fmt;

/// Optional fixity override from a `%! infixl/infixr/infix <0..7>` pragma.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceFixity {
    pub assoc: Associativity,
    pub level: usize,
}

impl Default for SourceFixity {
    fn default() -> Self {
        Self {
            assoc: Associativity::NonAssoc,
            level: 9,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SyntaxAdaptError {
    ResourceLimit(ResourceLimit),
    InvalidFixityLevel { level: usize },
    IrrelevantFixity,
    AmbiguousFixity { patterns: Vec<Pattern> },
    FixityOnExistingSyntax { pattern: Pattern },
    MissingSyntaxPragma { pattern: Pattern },
    MultipleNewSyntaxPatternsWithoutPragma { patterns: Vec<Pattern> },
    Conflict(LexiconMergeError),
}

impl fmt::Display for SyntaxAdaptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ResourceLimit(limit) => write!(f, "{limit}"),
            Self::InvalidFixityLevel { level } => write!(
                f,
                "syntax pragma precedence level {level} is out of range (must be 0..=7)"
            ),
            Self::IrrelevantFixity => write!(f, "syntax pragma has no eligible infix declaration"),
            Self::AmbiguousFixity { patterns } => write!(
                f,
                "syntax pragma has multiple eligible infix declarations: {patterns:?}"
            ),
            Self::FixityOnExistingSyntax { pattern } => write!(
                f,
                "syntax pragma cannot redefine fixed or imported syntax: {pattern:?}"
            ),
            Self::MissingSyntaxPragma { pattern } => write!(
                f,
                "new infix expression declaration requires a %! infixl/infixr/infix <0..7> syntax pragma: {pattern:?}"
            ),
            Self::MultipleNewSyntaxPatternsWithoutPragma { patterns } => write!(
                f,
                "multiple new infix expression declarations without a syntax pragma: {patterns:?}"
            ),
            Self::Conflict(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for SyntaxAdaptError {}

/// Inspect a formal block token chunk and extend `lexicon` with any newly
/// declared syntax items. Returns `Ok(true)` if the lexicon changed.
pub fn adapt_lexicon_for_chunk(
    lexicon: &mut Lexicon,
    chunk: &[Located<Token>],
) -> Result<bool, SyntaxAdaptError> {
    adapt_lexicon_for_chunk_with_fixity(lexicon, chunk, None)
}

/// Compute the validated syntax delta introduced by `chunk` relative to `lexicon`.
/// Returns `Ok(None)` when `chunk` introduces no new syntax entries after pruning
/// reused declarations, allowing callers to stay copy-on-write without cloning `lexicon`.
fn compute_chunk_lexicon_delta(
    lexicon: &Lexicon,
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
) -> Result<Option<Lexicon>, SyntaxAdaptError> {
    BLOCK_TOKENS
        .check(chunk.len())
        .map_err(SyntaxAdaptError::ResourceLimit)?;
    if let Some(f) = fixity {
        if f.level > 7 {
            return Err(SyntaxAdaptError::InvalidFixityLevel { level: f.level });
        }
    }
    let mut delta = Lexicon::empty();
    let mut mixfix_log: Vec<(Pattern, String)> = Vec::new();
    adapt_chunk(&mut delta, chunk, None, &mut mixfix_log);
    if delta.is_empty() && fixity.is_none() {
        return Ok(None);
    }
    // A caller-supplied lexicon must be safe to expand for surface lookup.
    let mut syntax = SyntaxBudget::new();
    syntax
        .charge(lexicon)
        .map_err(SyntaxAdaptError::ResourceLimit)?;
    if fixity.is_some() {
        let patterns: Vec<Pattern> = mixfix_log
            .iter()
            .filter(|(pattern, _)| eligible_expression_pattern(pattern))
            .map(|(pattern, _)| pattern.clone())
            .collect();
        let pattern = match patterns.as_slice() {
            [] => return Err(SyntaxAdaptError::IrrelevantFixity),
            [pattern] => pattern.clone(),
            _ => return Err(SyntaxAdaptError::AmbiguousFixity { patterns }),
        };
        if lexicon.has_surface(&pattern) {
            return Err(SyntaxAdaptError::FixityOnExistingSyntax { pattern });
        }
        delta = Lexicon::empty();
        mixfix_log.clear();
        adapt_chunk(&mut delta, chunk, fixity, &mut mixfix_log);
    }
    // Reject duplicate/colliding mixfix registrations within the same chunk
    // instead of letting `BTreeMap` silently overwrite or skip earlier entries.
    let mut seen_in_chunk: std::collections::BTreeMap<&Pattern, &str> =
        std::collections::BTreeMap::new();
    for (pat, marker) in &mixfix_log {
        if let Some(prev_marker) = seen_in_chunk.insert(pat, marker.as_str()) {
            return Err(SyntaxAdaptError::Conflict(LexiconMergeError {
                surface: pat.clone(),
                existing: prev_marker.to_string(),
                incoming: marker.clone(),
            }));
        }
    }
    lexicon.prune_reused_for_adaptation(&mut delta, fixity.is_some());
    if delta.is_empty() {
        return Ok(None);
    }
    // Charge only new syntax, so idempotent reuse remains valid at the limit.
    syntax
        .charge(&delta)
        .map_err(SyntaxAdaptError::ResourceLimit)?;
    if fixity.is_none() {
        let missing: Vec<Pattern> = delta
            .mixfix_table
            .iter()
            .flat_map(|lvl| lvl.keys())
            .filter(|pat| eligible_expression_pattern(pat) && !lexicon.has_surface(pat))
            .cloned()
            .collect();
        if !missing.is_empty() {
            let mut probe = lexicon.clone();
            probe
                .merge_from_reporting_change(&delta)
                .map_err(SyntaxAdaptError::Conflict)?;
            match missing.as_slice() {
                [only] => {
                    return Err(SyntaxAdaptError::MissingSyntaxPragma {
                        pattern: only.clone(),
                    });
                }
                _ => {
                    return Err(SyntaxAdaptError::MultipleNewSyntaxPatternsWithoutPragma {
                        patterns: missing,
                    });
                }
            }
        }
    }
    Ok(Some(delta))
}

/// Validate an optional fixity pragma and check all surface conflicts before
/// publishing any syntax from its declaration. Existing fixed/imported syntax
/// cannot be reinterpreted or overwritten.
pub fn adapt_lexicon_for_chunk_with_fixity(
    lexicon: &mut Lexicon,
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
) -> Result<bool, SyntaxAdaptError> {
    let Some(delta) = compute_chunk_lexicon_delta(lexicon, chunk, fixity)? else {
        return Ok(false);
    };
    lexicon
        .merge_from_reporting_change(&delta)
        .map_err(SyntaxAdaptError::Conflict)
}

/// Copy-on-write variant of `adapt_lexicon_for_chunk_with_fixity` (`R14-G7-P1-5`):
/// clones `base` into `owned` only when `chunk` actually produces a non-empty delta.
pub fn adapt_lexicon_cow_with_fixity(
    base: &Lexicon,
    owned: &mut Option<Lexicon>,
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
) -> Result<bool, SyntaxAdaptError> {
    Ok(adapt_lexicon_cow_delta_with_fixity(base, owned, chunk, fixity)?.is_some())
}

/// Like `adapt_lexicon_cow_with_fixity`, also returning the validated non-empty
/// local `Lexicon` delta introduced by `chunk` so callers can avoid re-running
/// adaptation and can merge transitive module graphs via compact delta bitsets
/// (`R15-G7-P1-3`).
pub fn adapt_lexicon_cow_delta_with_fixity(
    base: &Lexicon,
    owned: &mut Option<Lexicon>,
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
) -> Result<Option<Lexicon>, SyntaxAdaptError> {
    let current = owned.as_ref().unwrap_or(base);
    let Some(delta) = compute_chunk_lexicon_delta(current, chunk, fixity)? else {
        return Ok(None);
    };
    let target = owned.get_or_insert_with(|| base.clone());
    let changed = target
        .merge_from_reporting_change(&delta)
        .map_err(SyntaxAdaptError::Conflict)?;
    if changed {
        Ok(Some(delta))
    } else {
        Ok(None)
    }
}

/// Extract the raw lexical entries produced by `chunk` with `fixity` for
/// error-path conflict provenance lookup. Never runs on the happy path.
pub(crate) fn extract_chunk_lexicon_delta_for_diagnostics(
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
) -> Lexicon {
    let mut delta = Lexicon::empty();
    let mut mixfix_log = Vec::new();
    adapt_chunk(&mut delta, chunk, fixity, &mut mixfix_log);
    delta
}

fn adapt_chunk(
    lexicon: &mut Lexicon,
    chunk: &[Located<Token>],
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let Some(first) = chunk.first() else {
        return false;
    };
    let Token::BeginEnv(env) = &first.value else {
        return false;
    };

    // Strip `\begin{env}`, optional `[title]` (tracking `{...}` brace depth so
    // braced `]` matches TeX and `opt_title` in `concrete/mod.rs`), optional
    // `\label{m}`, and optional `\verbbase{w}`.
    let mut i = 1usize;
    if matches!(chunk.get(i).map(|t| &t.value), Some(Token::BracketL)) {
        i += 1;
        let mut brace_depth = 0usize;
        while i < chunk.len() {
            match &chunk[i].value {
                Token::InvisibleBraceL => brace_depth += 1,
                Token::InvisibleBraceR => brace_depth = brace_depth.saturating_sub(1),
                Token::BeginEnv(e) if e == "text" => brace_depth += 1,
                Token::EndEnv(e) if e == "text" => brace_depth = brace_depth.saturating_sub(1),
                Token::Ref(_) | Token::NamedItem(_) if brace_depth == 0 => return false,
                Token::BracketR if brace_depth == 0 => break,
                _ => {}
            }
            i += 1;
        }
        if i < chunk.len() && chunk[i].value == Token::BracketR && brace_depth == 0 {
            i += 1;
        }
    }
    let mut marker = String::new();
    if let Some(Located {
        value: Token::Label(m),
        ..
    }) = chunk.get(i)
    {
        marker = m.clone();
        i += 1;
    }

    // Optional `\verbbase{word}` immediately after `\label{...}`.
    let mut explicit_verb_base: Option<String> = None;
    if matches!(chunk.get(i).map(|t| &t.value), Some(Token::Command(c)) if c == "verbbase")
        && matches!(
            chunk.get(i + 1).map(|t| &t.value),
            Some(Token::InvisibleBraceL)
        )
    {
        if let Some(Located {
            value: Token::Word(w),
            ..
        }) = chunk.get(i + 2)
        {
            if matches!(
                chunk.get(i + 3).map(|t| &t.value),
                Some(Token::InvisibleBraceR)
            ) {
                explicit_verb_base = Some(w.clone());
                i += 4;
            }
        }
    }

    // Drop trailing `\end{env}`.
    let end = if matches!(chunk.last().map(|t| &t.value), Some(Token::EndEnv(e)) if e == env) {
        chunk.len() - 1
    } else {
        chunk.len()
    };
    if i >= end {
        return false;
    }
    let body = &chunk[i..end];

    match env.as_str() {
        "definition" | "abbreviation" => adapt_defn_or_abbr(
            lexicon,
            body,
            &marker,
            explicit_verb_base.as_deref(),
            fixity,
            mixfix_log,
        ),
        "signature" => adapt_signature(lexicon, body, &marker, fixity, mixfix_log),
        "struct" => adapt_struct(lexicon, body, &marker),
        "instance" => adapt_instance(lexicon, body, &marker),
        "construction" => adapt_construction(lexicon, body, &marker, fixity, mixfix_log),
        "inductive" => adapt_inductive(lexicon, body, &marker, fixity, mixfix_log),
        "datatype" => adapt_datatype(lexicon, body, &marker, fixity, mixfix_log),
        "recursive-definition" => {
            adapt_recursive_definition(lexicon, body, &marker, fixity, mixfix_log)
        }
        _ => false,
    }
}

/// Skip leading assumption sentences (`Let ... .`, `Suppose ... .`, `Assume ... .`)
/// while respecting math environments and `s.t.` abbreviations so `.` inside
/// `$ ... $` (e.g. `\forall x. P`) or `s.t.` does not prematurely end an assumption.
/// Return the source-token suffix after leading assumption *sentences*.
/// A single sentence can elaborate to several assumptions.
pub fn skip_leading_assumptions(mut slice: &[Located<Token>]) -> &[Located<Token>] {
    loop {
        let starts_asm = matches!(
            slice.first().map(|t| &t.value),
            Some(Token::Word(w)) if w == "let" || w == "suppose" || w == "assume"
        );
        if !starts_asm {
            break;
        }
        let mut math_depth = 0usize;
        let mut found_dot = None;
        for (idx, lt) in slice.iter().enumerate() {
            match &lt.value {
                Token::BeginEnv(e) if e == "math" => math_depth += 1,
                Token::EndEnv(e) if e == "math" => math_depth = math_depth.saturating_sub(1),
                Token::Symbol(s) if s == "." && math_depth == 0 => {
                    let is_first_st_dot = idx >= 1
                        && matches!(&slice[idx - 1].value, Token::Word(w) if w == "s")
                        && matches!(slice.get(idx + 1).map(|t| &t.value), Some(Token::Word(w)) if w == "t")
                        && matches!(slice.get(idx + 2).map(|t| &t.value), Some(Token::Symbol(s2)) if s2 == ".");
                    let is_second_st_dot = idx >= 3
                        && matches!(&slice[idx - 3].value, Token::Word(w) if w == "s")
                        && matches!(&slice[idx - 2].value, Token::Symbol(s1) if s1 == ".")
                        && matches!(&slice[idx - 1].value, Token::Word(w) if w == "t");
                    if is_first_st_dot || is_second_st_dot {
                        continue;
                    }
                    found_dot = Some(idx);
                    break;
                }
                _ => {}
            }
        }
        if let Some(dot_idx) = found_dot {
            slice = &slice[dot_idx + 1..];
        } else {
            break;
        }
    }
    slice
}

/// Skip optional `_write` (`[we] say [that]` / `[we] write`) or `then`.
fn skip_write_or_then(mut slice: &[Located<Token>]) -> &[Located<Token>] {
    if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "then") {
        slice = &slice[1..];
    }
    if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "we") {
        if matches!(slice.get(1).map(|t| &t.value), Some(Token::Word(w)) if w == "say" || w == "write")
        {
            slice = &slice[2..];
            if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "that") {
                slice = &slice[1..];
            }
        }
    } else if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "say" || w == "write")
    {
        slice = &slice[1..];
        if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "that") {
            slice = &slice[1..];
        }
    }
    slice
}

fn is_iff_at(slice: &[Located<Token>], pos: usize) -> bool {
    match slice.get(pos).map(|t| &t.value) {
        Some(Token::Word(w)) if w == "iff" || w == "if" || w == "denote" => true,
        Some(Token::Word(w)) if w == "stand" => {
            matches!(slice.get(pos + 1).map(|t| &t.value), Some(Token::Word(w2)) if w2 == "for")
        }
        _ => false,
    }
}

fn is_lexical_phrase_token(tok: &Token, allow_article: bool) -> bool {
    match tok {
        Token::Word(w) => {
            !matches!(
                w.as_str(),
                "is" | "are" | "if" | "iff" | "denote" | "stand" | "let"
            ) && (allow_article || (w != "a" && w != "an"))
        }
        // Mirror Haskell `Adapt.hs:1226-1249`: simple non-structural commands and
        // grouping braces (e.g. `X is \Ttwo{}`) are allowed in lexical phrases.
        Token::Command(c) => !crate::lexicon::is_reserved_text_phrase_command(c),
        Token::InvisibleBraceL | Token::InvisibleBraceR => true,
        _ => false,
    }
}

/// Extract a math segment starting at `slice[0] == BeginEnv("math")`, tracking
/// nested math environments embedded inside `\text{...}`.
/// Returns `(inner_tokens, next_index_after_matching_EndEnv_math)`.
fn extract_math_segment(slice: &[Located<Token>]) -> Option<(&[Located<Token>], usize)> {
    if !matches!(slice.first().map(|t| &t.value), Some(Token::BeginEnv(e)) if e == "math") {
        return None;
    }
    let mut depth = 1usize;
    for (i, lt) in slice.iter().enumerate().skip(1) {
        match &lt.value {
            Token::BeginEnv(e) if e == "math" => depth += 1,
            Token::EndEnv(e) if e == "math" => {
                depth -= 1;
                if depth == 0 {
                    return Some((&slice[1..i], i + 1));
                }
            }
            _ => {}
        }
    }
    None
}

/// Parse concrete type tokens (`\Set`, `\Prop`, `\to`, `(`, `)`) right-associatively
/// using an explicit heap stack so deeply nested type expressions cannot overflow
/// the call stack.
fn parse_concrete_type_tokens(toks: &[Located<Token>]) -> Option<ConcreteType> {
    enum Step {
        ParseType,
        AfterAtom,
        FinishArrow,
        CloseParen,
    }

    let mut pos = 0usize;
    let mut steps = vec![Step::ParseType];
    let mut values: Vec<ConcreteType> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::ParseType => match &toks.get(pos)?.value {
                Token::Command(c) if c == "Set" => {
                    pos += 1;
                    values.push(ConcreteType::Set);
                    steps.push(Step::AfterAtom);
                }
                Token::Command(c) if c == "Prop" => {
                    pos += 1;
                    values.push(ConcreteType::Prop);
                    steps.push(Step::AfterAtom);
                }
                Token::ParenL => {
                    pos += 1;
                    steps.push(Step::AfterAtom);
                    steps.push(Step::CloseParen);
                    steps.push(Step::ParseType);
                }
                _ => return None,
            },
            Step::AfterAtom => {
                if matches!(toks.get(pos).map(|t| &t.value), Some(Token::Command(c)) if c == "to") {
                    pos += 1;
                    steps.push(Step::FinishArrow);
                    steps.push(Step::ParseType);
                }
            }
            Step::FinishArrow => {
                let rhs = values.pop()?;
                let lhs = values.pop()?;
                values.push(ConcreteType::arrow(lhs, rhs));
            }
            Step::CloseParen => {
                if matches!(toks.get(pos).map(|t| &t.value), Some(Token::ParenR)) {
                    pos += 1;
                } else {
                    return None;
                }
            }
        }
    }

    if pos == toks.len() && values.len() == 1 {
        values.pop()
    } else {
        None
    }
}

/// Convert math head tokens into a `Pattern` (`Variable(_)` -> `None`, others -> `Some(tok)`).
/// Rejects empty and bare variable `[Variable]`; normalizes `(x, y)` to the built-in
/// `\pair{_}{_}` surface (matching Haskell `Felix.Syntax.Adapt.hs`), while letting
/// `Lexicon::merge_from_reporting_change` reject all reserved core surfaces explicitly.
fn make_function_pattern(toks: &[Located<Token>]) -> Option<Pattern> {
    if toks.is_empty() {
        return None;
    }
    if toks.len() == 1 && matches!(toks[0].value, Token::Variable(_)) {
        return None;
    }
    // Reject tokens that cannot appear in a function head (e.g. `=`, `:`, `.`).
    if toks.iter().any(|t| {
        matches!(
            &t.value,
            Token::Symbol(s) if s == "=" || s == ":" || s == "."
        )
    }) {
        return None;
    }
    let parts: Vec<Option<Token>> = toks
        .iter()
        .map(|lt| match &lt.value {
            Token::Variable(_) => None,
            other => Some(other.clone()),
        })
        .collect();
    // Reject zero-literal patterns (e.g. `$x y$`) which would match any adjacent expressions.
    if !parts.iter().any(|p| p.is_some()) {
        return None;
    }
    // Normalize `( _ , _ )` to canonical `\pair{_}{_}` matching Haskell `Adapt.hs:334`.
    if matches!(
        parts.as_slice(),
        [
            Some(Token::ParenL),
            None,
            Some(Token::Symbol(s)),
            None,
            Some(Token::ParenR),
        ] if s == ","
    ) {
        return Some(Pattern::from_holey(vec![
            Some(Token::Command("pair".to_string())),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
        ]));
    }
    Some(Pattern::from_holey(parts))
}

/// Matches Haskell `Felix.Syntax.Interface.eligibleExpressionPattern`:
/// an infix operator pattern begins and ends with operand holes (`None`), has
/// at least one concrete token between them, and any internal parameter hole
/// (`None`) is explicitly delimited by `{ _ }`, `[ _ ]`, or `( _ )`.
pub fn eligible_expression_pattern(pat: &Pattern) -> bool {
    let parts = &pat.0;
    if parts.len() < 3 || parts.first() != Some(&None) || parts.last() != Some(&None) {
        return false;
    }
    let middle = &parts[1..parts.len() - 1];
    if !middle.iter().any(|p| p.is_some()) {
        return false;
    }
    let mut i = 0usize;
    while i < middle.len() {
        let delimited = i + 2 < middle.len()
            && matches!(
                (&middle[i], &middle[i + 1], &middle[i + 2]),
                (
                    Some(Token::InvisibleBraceL),
                    None,
                    Some(Token::InvisibleBraceR)
                ) | (Some(Token::BracketL), None, Some(Token::BracketR))
                    | (Some(Token::ParenL), None, Some(Token::ParenR))
            );
        if delimited {
            i += 3;
        } else if middle[i].is_none() {
            return false;
        } else {
            i += 1;
        }
    }
    true
}

fn insert_mixfix(
    lexicon: &mut Lexicon,
    pat: Pattern,
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let effective_fixity = if eligible_expression_pattern(&pat) {
        fixity
    } else {
        None
    };
    let f = effective_fixity.unwrap_or_default();
    let level = f.level.min(9);
    let m = if marker.is_empty() {
        pat.0
            .iter()
            .find_map(|p| match p {
                Some(Token::Command(c)) => Some(c.clone()),
                Some(Token::Symbol(s)) => Some(s.clone()),
                _ => None,
            })
            .unwrap_or_else(|| "op".to_string())
    } else {
        marker.to_string()
    };
    mixfix_log.push((pat.clone(), m.clone()));
    let existing_level = lexicon
        .mixfix_table
        .iter()
        .position(|lvl| lvl.contains_key(&pat));
    if effective_fixity.is_none() && existing_level.is_some() {
        return false;
    }
    let item = MixfixItem {
        pattern: pat.clone(),
        marker: Marker(m),
        assoc: f.assoc,
    };
    if lexicon.mixfix_table[level].get(&pat) == Some(&item) {
        return false;
    }
    if let Some(old_lvl) = existing_level {
        if old_lvl != level {
            lexicon.mixfix_table[old_lvl].remove(&pat);
        }
    }
    lexicon.mixfix_table[level].insert(pat, item);
    true
}

fn insert_typed_constant(
    lexicon: &mut Lexicon,
    tok: Token,
    ty: ConcreteType,
    marker: &str,
) -> bool {
    let m = Marker::from(marker);
    if lexicon
        .typed_constants
        .iter()
        .any(|(t, existing_ty, existing_m)| t == &tok && existing_ty == &ty && existing_m == &m)
    {
        return false;
    }
    lexicon.typed_constants.insert(0, (tok, ty, m));
    true
}

fn insert_adj(lexicon: &mut Lexicon, parts: Vec<Option<Token>>, marker: &str) -> bool {
    let right = is_adj_r(&parts);
    let pat = Pattern::from_holey(parts);
    // Match Haskell `Adapt.hs:297-305` (`ReuseFixedSyntax`): redeclaring intrinsic
    // `equal to _` with `\label{eq}` yields `Intrinsic` so `--parseonly` accepts reuse.
    let is_intrinsic_eq = right
        && marker == "eq"
        && pat.0
            == [
                Some(Token::Word("equal".into())),
                Some(Token::Word("to".into())),
                None,
            ];
    let item = AdjectiveLexicalItem {
        side: if right {
            AdjectiveSide::Right
        } else {
            AdjectiveSide::Left
        },
        identity: if is_intrinsic_eq {
            AdjectiveLexicalIdentity::Intrinsic {
                pattern: pat,
                marker: Marker::from("eq"),
            }
        } else {
            AdjectiveLexicalIdentity::User(pat)
        },
    };
    let target = if right {
        &mut lexicon.adj_rs
    } else {
        &mut lexicon.adj_ls
    };
    if target.contains(&item) {
        return false;
    }
    target.insert(0, item);
    true
}

fn insert_noun(lexicon: &mut Lexicon, parts: Vec<Option<Token>>, marker: &str) -> bool {
    let pl = guess_noun_plural(&parts);
    let sg = Pattern::from_holey(parts);
    let item = LexicalItemSgPl {
        pattern: SgPl { sg, pl },
        marker: Marker(marker.to_string()),
    };
    if lexicon
        .nouns
        .iter()
        .any(|n| n.pattern.sg == item.pattern.sg)
    {
        return false;
    }
    lexicon.nouns.insert(0, item);
    true
}

fn insert_struct_noun(lexicon: &mut Lexicon, parts: Vec<Option<Token>>, marker: &str) -> bool {
    let pl = guess_noun_plural(&parts);
    let sg = Pattern::from_holey(parts);
    let item = LexicalItemSgPl {
        pattern: SgPl { sg, pl },
        marker: Marker(marker.to_string()),
    };
    if lexicon
        .struct_nouns
        .iter()
        .any(|n| n.pattern.sg == item.pattern.sg)
    {
        return false;
    }
    lexicon.struct_nouns.insert(0, item);
    true
}

fn insert_fun_phrase(lexicon: &mut Lexicon, parts: Vec<Option<Token>>, marker: &str) -> bool {
    let pl = guess_noun_plural(&parts);
    let sg = Pattern::from_holey(parts);
    let item = LexicalItemSgPl {
        pattern: SgPl { sg, pl },
        marker: Marker(marker.to_string()),
    };
    if lexicon.funs.iter().any(|f| f.pattern.sg == item.pattern.sg) {
        return false;
    }
    lexicon.funs.insert(0, item);
    true
}

fn insert_verb(
    lexicon: &mut Lexicon,
    parts: Vec<Option<Token>>,
    explicit_base: Option<&str>,
    marker: &str,
) -> bool {
    let Some((sg, pl)) = derive_verb_surfaces(explicit_base, &parts) else {
        return false;
    };
    let item = VerbLexicalItem {
        sg,
        pl,
        marker: Marker(marker.to_string()),
    };
    if lexicon.verbs.iter().any(|v| v.sg == item.sg) {
        return false;
    }
    lexicon.verbs.insert(0, item);
    true
}

fn insert_relation(
    lexicon: &mut Lexicon,
    tok: Token,
    parameter_arity: usize,
    marker: &str,
) -> bool {
    let m = if marker.is_empty() {
        tok.to_display_text()
    } else {
        marker.to_string()
    };
    if lexicon
        .relation_symbols
        .iter()
        .any(|r| r.token == tok && r.parameter_arity == parameter_arity)
    {
        return false;
    }
    lexicon.relation_symbols.insert(
        0,
        RelationSymbol {
            token: tok,
            parameter_arity,
            marker: Marker(m),
        },
    );
    true
}

fn insert_prefix_predicate(lexicon: &mut Lexicon, cmd: String, arity: usize, marker: &str) -> bool {
    let pred = PrefixPredicate {
        command: cmd.clone(),
        arity,
    };
    let m = if marker.is_empty() {
        cmd
    } else {
        marker.to_string()
    };
    if lexicon.prefix_predicates.iter().any(|(p, _)| p == &pred) {
        return false;
    }
    lexicon.prefix_predicates.insert(0, (pred, Marker(m)));
    true
}

/// Collect a lexical phrase starting at `slice` up to a stop predicate.
fn collect_phrase(
    slice: &[Located<Token>],
    allow_article: bool,
    stop: impl Fn(&[Located<Token>], usize) -> bool,
) -> Option<(Vec<Option<Token>>, usize)> {
    let mut parts = Vec::new();
    let mut pos = 0usize;
    while pos < slice.len() {
        if stop(slice, pos) {
            break;
        }
        if matches!(&slice[pos].value, Token::BeginEnv(e) if e == "math")
            && matches!(
                slice.get(pos + 1).map(|t| &t.value),
                Some(Token::Variable(_))
            )
            && matches!(slice.get(pos + 2).map(|t| &t.value), Some(Token::EndEnv(e)) if e == "math")
        {
            parts.push(None);
            pos += 3;
        } else if is_lexical_phrase_token(&slice[pos].value, allow_article) {
            parts.push(Some(slice[pos].value.clone()));
            pos += 1;
        } else {
            return None;
        }
    }
    // Reject empty or zero-literal (all-hole) lexical phrases, which would inject
    // unit cycles (`Term -> Fun -> Term`) or binary Catalan ambiguities (`Term -> Term Term`).
    if parts.is_empty() || !parts.iter().any(|p| p.is_some()) || !stop(slice, pos) {
        return None;
    }
    Some((parts, pos))
}

fn adapt_defn_or_abbr(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    explicit_verb_base: Option<&str>,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let slice = skip_write_or_then(skip_leading_assumptions(body));

    // A declared binder is a checked typed definition. Only its fixed
    // argument shape is exported to the grammar.
    if let Some((math, _)) = extract_math_segment(slice) {
        if matches!(math.first().map(|t| &t.value), Some(Token::Command(c)) if c == "Bind") {
            let [_, left, number, right, open, name, close, colon, tail @ ..] = math else {
                return false;
            };
            let (
                Token::InvisibleBraceL,
                Token::Integer(slot),
                Token::InvisibleBraceR,
                Token::InvisibleBraceL,
                Token::Command(command),
                Token::InvisibleBraceR,
                Token::Symbol(sep),
            ) = (
                &left.value,
                &number.value,
                &right.value,
                &open.value,
                &name.value,
                &close.value,
                &colon.value,
            )
            else {
                return false;
            };
            if sep != ":" {
                return false;
            }
            let Some(eq) = tail
                .iter()
                .position(|t| matches!(&t.value, Token::Symbol(s) if s == "="))
            else {
                return false;
            };
            let Some(ty) = parse_concrete_type_tokens(&tail[..eq]) else {
                return false;
            };
            let Ok(slot) = usize::try_from(*slot) else {
                return false;
            };
            let Some(spec) = crate::abstract_ast::BindingNotation::new(command, marker, slot, &ty)
            else {
                return false;
            };
            lexicon.bindings.push((spec, ty));
            return true;
        }
    }

    // 1. Typed constant definition: `$ (Var|Cmd) : <concreteType> = ... $`
    if let Some((math_toks, _)) = extract_math_segment(slice) {
        if math_toks.len() >= 4
            && matches!(math_toks[0].value, Token::Variable(_) | Token::Command(_))
            && matches!(&math_toks[1].value, Token::Symbol(s) if s == ":")
        {
            if let Some(eq_idx) = math_toks
                .iter()
                .position(|t| matches!(&t.value, Token::Symbol(s) if s == "="))
            {
                if eq_idx > 2 {
                    if let Some(ty) = parse_concrete_type_tokens(&math_toks[2..eq_idx]) {
                        return insert_typed_constant(
                            lexicon,
                            math_toks[0].value.clone(),
                            ty,
                            marker,
                        );
                    }
                }
            }
        }
    }

    // 2, 3, 4. `$ Var $ (is|denotes) ...` or `$ Var $ <verbPat> iff`
    if let Some((math_toks, after_math)) = extract_math_segment(slice) {
        if math_toks.len() == 1 && matches!(math_toks[0].value, Token::Variable(_)) {
            let rest = &slice[after_math..];
            if matches!(rest.first().map(|t| &t.value), Some(Token::Word(w)) if w == "is" || w == "denotes")
            {
                let after_is = &rest[1..];
                // 2. Noun: `$ Var $ is (a|an) <pat> iff`
                if matches!(after_is.first().map(|t| &t.value), Some(Token::Word(w)) if w == "a" || w == "an")
                {
                    if let Some((parts, _)) = collect_phrase(&after_is[1..], false, is_iff_at) {
                        return insert_noun(lexicon, parts, marker);
                    }
                }
                // 3. Adjective: `$ Var $ is <pat> iff`
                if let Some((parts, _)) = collect_phrase(after_is, false, is_iff_at) {
                    return insert_adj(lexicon, parts, marker);
                }
            }
            // 4. Verb: `$ Var $ <verbPat> iff`
            if let Some((parts, _)) = collect_phrase(rest, true, is_iff_at) {
                return insert_verb(lexicon, parts, explicit_verb_base, marker);
            }
        }
    }

    let stop_fun = |s: &[Located<Token>], p: usize| {
        matches!(
            s.get(p).map(|t| &t.value),
            Some(Token::Word(w)) if w == "is" || w == "denotes"
        ) || matches!(s.get(p).map(|t| &t.value), Some(Token::Symbol(sym)) if sym == ",")
    };

    // 5. Functional noun with leading `"the"`: `the <pat> (is | denotes | ,)`
    if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "the") {
        if let Some((parts, _)) = collect_phrase(&slice[1..], false, stop_fun) {
            return insert_fun_phrase(lexicon, parts, marker);
        }
    }

    // 6, 7, 8. Symbolic math head
    if let Some((math_toks, after_math)) = extract_math_segment(slice) {
        // 6. Relation symbol: `$ Var (Cmd|Sym) ({ Var })* Var $ iff`
        if math_toks.len() >= 3
            && is_iff_at(slice, after_math)
            && matches!(math_toks[0].value, Token::Variable(_))
            && matches!(math_toks[1].value, Token::Command(_) | Token::Symbol(_))
            && matches!(math_toks.last().unwrap().value, Token::Variable(_))
        {
            let middle = &math_toks[2..math_toks.len() - 1];
            let mut arity = 0usize;
            let mut ok = true;
            let mut mpos = 0usize;
            while mpos < middle.len() {
                if mpos + 2 < middle.len()
                    && middle[mpos].value == Token::InvisibleBraceL
                    && matches!(middle[mpos + 1].value, Token::Variable(_))
                    && middle[mpos + 2].value == Token::InvisibleBraceR
                {
                    arity += 1;
                    mpos += 3;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return insert_relation(lexicon, math_toks[1].value.clone(), arity, marker);
            }
        }

        // 7. Function symbol: `$ <pat> = ... $`
        if let Some(eq_idx) =
            find_top_level_token(math_toks, |t| matches!(t, Token::Symbol(s) if s == "="))
        {
            if let Some(pat) = make_function_pattern(&math_toks[..eq_idx]) {
                return insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
            }
        }

        // 8. Prefix predicate: `$ \Cmd ({ Var })* $ iff`
        if is_iff_at(slice, after_math) {
            if let Some((cmd, arity)) = match_prefix_predicate(math_toks) {
                return insert_prefix_predicate(lexicon, cmd, arity, marker);
            }
        }
    }

    false
}

fn match_prefix_predicate(math_toks: &[Located<Token>]) -> Option<(String, usize)> {
    let Token::Command(cmd) = &math_toks.first()?.value else {
        return None;
    };
    let mut arity = 0usize;
    let mut pos = 1usize;
    while pos < math_toks.len() {
        if pos + 2 < math_toks.len()
            && math_toks[pos].value == Token::InvisibleBraceL
            && matches!(math_toks[pos + 1].value, Token::Variable(_))
            && math_toks[pos + 2].value == Token::InvisibleBraceR
        {
            arity += 1;
            pos += 3;
        } else {
            return None;
        }
    }
    Some((cmd.clone(), arity))
}

fn adapt_signature(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let slice = skip_write_or_then(skip_leading_assumptions(body));
    let Some((math_toks, after_math)) = extract_math_segment(slice) else {
        return false;
    };

    // 1. Typed constant signature: `$ (Var|Cmd) : <concreteType> $`
    if math_toks.len() >= 3
        && matches!(math_toks[0].value, Token::Variable(_) | Token::Command(_))
        && matches!(&math_toks[1].value, Token::Symbol(s) if s == ":")
    {
        if let Some(ty) = parse_concrete_type_tokens(&math_toks[2..]) {
            return insert_typed_constant(lexicon, math_toks[0].value.clone(), ty, marker);
        }
    }

    // 2. Signature adjective: `$ Var $ can be <pat> .`
    if math_toks.len() == 1 && matches!(math_toks[0].value, Token::Variable(_)) {
        let rest = &slice[after_math..];
        if matches!(rest.first().map(|t| &t.value), Some(Token::Word(w)) if w == "can")
            && matches!(rest.get(1).map(|t| &t.value), Some(Token::Word(w)) if w == "be")
        {
            let stop_dot = |s: &[Located<Token>], p: usize| matches!(s.get(p).map(|t| &t.value), Some(Token::Symbol(sym)) if sym == ".");
            if let Some((parts, _)) = collect_phrase(&rest[2..], false, stop_dot) {
                return insert_adj(lexicon, parts, marker);
            }
        }
    }

    // 3. Symbolic signature: `$ <pat> $ is a(n) ...`
    if let Some(pat) = make_function_pattern(math_toks) {
        return insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
    }
    false
}

fn adapt_struct(lexicon: &mut Lexicon, body: &[Located<Token>], marker: &str) -> bool {
    let mut changed = false;
    let slice = skip_leading_assumptions(body);

    // Extract structure noun: `(a|an) <prefix> $ Var $ <suffix> (is | consists of)`
    if matches!(slice.first().map(|t| &t.value), Some(Token::Word(w)) if w == "a" || w == "an") {
        let mut parts = Vec::new();
        let mut pos = 1usize;
        let mut saw_subject_var = false;
        while pos < slice.len() {
            if matches!(&slice[pos].value, Token::Word(w) if w == "is" || w == "consists") {
                break;
            }
            if matches!(&slice[pos].value, Token::BeginEnv(e) if e == "math")
                && matches!(
                    slice.get(pos + 1).map(|t| &t.value),
                    Some(Token::Variable(_))
                )
                && matches!(slice.get(pos + 2).map(|t| &t.value), Some(Token::EndEnv(e)) if e == "math")
            {
                let followed_by_hyphen = matches!(
                    slice.get(pos + 3).map(|t| &t.value),
                    Some(Token::Word(w)) if w.starts_with('-')
                );
                if !saw_subject_var && !followed_by_hyphen {
                    // First non-hyphenated `$ Var $` is the subject variable, omitted from the stored pattern.
                    saw_subject_var = true;
                } else {
                    parts.push(None);
                }
                pos += 3;
            } else if is_lexical_phrase_token(&slice[pos].value, false) {
                parts.push(Some(slice[pos].value.clone()));
                pos += 1;
            } else {
                break;
            }
        }
        if saw_subject_var && !parts.is_empty() && parts.iter().any(|p| p.is_some()) {
            changed |= insert_struct_noun(lexicon, parts, marker);
        }
    }

    // Extract structure field operations from `(equipped|together) with \begin{enumerate} ... \end{enumerate}`
    let mut pos = 0usize;
    while pos + 2 < body.len() {
        let is_equipped = matches!(&body[pos].value, Token::Word(w) if w == "equipped" || w == "together")
            && matches!(&body[pos + 1].value, Token::Word(w) if w == "with")
            && matches!(&body[pos + 2].value, Token::BeginEnv(e) if e == "enumerate");
        if is_equipped {
            let mut j = pos + 3;
            while j < body.len() {
                if matches!(&body[j].value, Token::EndEnv(e) if e == "enumerate") {
                    break;
                }
                if matches!(&body[j].value, Token::Command(c) if c == "item") {
                    // Advance to first `BeginEnv("math")` before next `\item` or `\end{enumerate}`.
                    let mut k = j + 1;
                    while k < body.len() {
                        if matches!(&body[k].value, Token::Command(c) if c == "item")
                            || matches!(&body[k].value, Token::EndEnv(e) if e == "enumerate")
                        {
                            break;
                        }
                        if matches!(&body[k].value, Token::BeginEnv(e) if e == "math") {
                            if let Some(Located {
                                value: Token::Command(cmd),
                                ..
                            }) = body.get(k + 1)
                            {
                                let sym = StructSymbol(cmd.clone());
                                if !lexicon.struct_funs.contains(&sym) {
                                    lexicon.struct_funs.insert(0, sym);
                                    changed = true;
                                }
                            }
                            break;
                        }
                        k += 1;
                    }
                }
                j += 1;
            }
            break;
        }
        pos += 1;
    }

    changed
}

fn adapt_instance(lexicon: &mut Lexicon, body: &[Located<Token>], marker: &str) -> bool {
    let slice = skip_leading_assumptions(body);
    // 1. Equation form: `The <prefix> $c = expr$ <suffix>.`
    //    Scan math segments BEFORE top-level `is`/`denotes`/`such that`/`s.t.`
    //    for `[Var|Cmd, "=", ...]` so prefix parameters (e.g. `The $R$-module $M = ...$`)
    //    are skipped while Form 2's RHS / iota clauses are never misread as Form 1.
    let mut i = 0usize;
    while i < slice.len() {
        let stops_head = matches!(
            &slice[i].value,
            Token::Word(w) if w == "is" || w == "denotes"
        ) || (matches!(&slice[i].value, Token::Word(w) if w == "such")
            && matches!(slice.get(i + 1).map(|t| &t.value), Some(Token::Word(w)) if w == "that"))
            || (matches!(&slice[i].value, Token::Word(w) if w == "s")
                && matches!(slice.get(i + 1).map(|t| &t.value), Some(Token::Symbol(s)) if s == ".")
                && matches!(slice.get(i + 2).map(|t| &t.value), Some(Token::Word(w)) if w == "t")
                && matches!(slice.get(i + 3).map(|t| &t.value), Some(Token::Symbol(s)) if s == "."));
        if stops_head {
            break;
        }
        if let Some((math_toks, consumed)) = extract_math_segment(&slice[i..]) {
            if let Some(first) = math_toks.first() {
                if matches!(first.value, Token::Variable(_) | Token::Command(_))
                    && matches!(math_toks.get(1).map(|t| &t.value), Some(Token::Symbol(s)) if s == "=")
                {
                    return insert_typed_constant(
                        lexicon,
                        first.value.clone(),
                        ConcreteType::Set,
                        marker,
                    );
                }
            }
            i += consumed;
        } else {
            i += 1;
        }
    }

    // 2. Natural form: `The <prefix> $c$ <suffix> is $expr$.`
    //    Stop at top-level `is`, skipping hyphenated parameter math (`$R$-module`)
    //    and prepositional parameter math (`over $R$`).
    let mut pos = 0usize;
    let mut fallback: Option<Token> = None;
    while pos < slice.len() {
        if matches!(&slice[pos].value, Token::Word(w) if w == "is") {
            break;
        }
        if let Some((math_toks, consumed)) = extract_math_segment(&slice[pos..]) {
            if math_toks.len() == 1
                && matches!(math_toks[0].value, Token::Variable(_) | Token::Command(_))
            {
                let followed_by_hyphen = matches!(
                    slice.get(pos + consumed).map(|t| &t.value),
                    Some(Token::Word(w)) if w.starts_with('-')
                );
                let preceded_by_prep =
                    pos > 0 && matches!(&slice[pos - 1].value, Token::Word(w) if is_preposition(w));
                if !followed_by_hyphen && !preceded_by_prep {
                    return insert_typed_constant(
                        lexicon,
                        math_toks[0].value.clone(),
                        ConcreteType::Set,
                        marker,
                    );
                }
                if fallback.is_none() {
                    fallback = Some(math_toks[0].value.clone());
                }
            }
            pos += consumed;
        } else {
            pos += 1;
        }
    }
    if let Some(tok) = fallback {
        return insert_typed_constant(lexicon, tok, ConcreteType::Set, marker);
    }
    false
}

/// Find the first token matching `pred` at delimiter nesting depth 0
/// (outside `(...)`, `[...]`, `{...}`, `\{...\}`).
fn find_top_level_token(toks: &[Located<Token>], pred: impl Fn(&Token) -> bool) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, lt) in toks.iter().enumerate() {
        match &lt.value {
            Token::ParenL | Token::BracketL | Token::InvisibleBraceL | Token::VisibleBraceL => {
                depth += 1;
            }
            Token::ParenR | Token::BracketR | Token::InvisibleBraceR | Token::VisibleBraceR => {
                depth = depth.saturating_sub(1);
            }
            tok if depth == 0 && pred(tok) => return Some(idx),
            _ => {}
        }
    }
    None
}

fn adapt_construction(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let slice = skip_leading_assumptions(body);
    let mut i = 0usize;
    while i < slice.len() {
        if let Some((math_toks, consumed)) = extract_math_segment(&slice[i..]) {
            let is_hyphenated_prefix = matches!(
                slice.get(i + consumed).map(|t| &t.value),
                Some(Token::Symbol(s)) if s == "-"
            ) || matches!(
                slice.get(i + consumed).map(|t| &t.value),
                Some(Token::Word(w)) if w.starts_with('-')
            );
            if !is_hyphenated_prefix {
                if let Some(eq_idx) =
                    find_top_level_token(math_toks, |t| matches!(t, Token::Symbol(s) if s == "="))
                {
                    if let Some(pat) = make_function_pattern(&math_toks[..eq_idx]) {
                        return insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
                    }
                }
            }
            i += consumed;
            continue;
        }
        i += 1;
    }
    false
}

fn adapt_inductive(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let slice = skip_leading_assumptions(body);
    let Some(def_pos) = slice
        .iter()
        .position(|t| matches!(&t.value, Token::Word(w) if w == "define"))
    else {
        return false;
    };
    let Some((math_toks, _)) = extract_math_segment(&slice[def_pos + 1..]) else {
        return false;
    };
    if let Some(sub_idx) = find_top_level_token(
        math_toks,
        |t| matches!(t, Token::Command(c) if c == "subseteq"),
    ) {
        if let Some(pat) = make_function_pattern(&math_toks[..sub_idx]) {
            return insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
        }
    }
    false
}

fn has_matching_outer_parens(toks: &[Located<Token>]) -> bool {
    if toks.len() < 2
        || toks.first().map(|t| &t.value) != Some(&Token::ParenL)
        || toks.last().map(|t| &t.value) != Some(&Token::ParenR)
    {
        return false;
    }
    let mut depth = 0usize;
    for (idx, lt) in toks.iter().enumerate() {
        match lt.value {
            Token::ParenL => depth += 1,
            Token::ParenR => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
                if depth == 0 && idx + 1 < toks.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn is_iff_kw_at(slice: &[Located<Token>], pos: usize) -> bool {
    matches!(slice.get(pos).map(|t| &t.value), Some(Token::Word(w)) if w == "iff")
        || (matches!(slice.get(pos).map(|t| &t.value), Some(Token::Word(w)) if w == "if")
            && matches!(slice.get(pos + 1).map(|t| &t.value), Some(Token::Word(w)) if w == "and")
            && matches!(slice.get(pos + 2).map(|t| &t.value), Some(Token::Word(w)) if w == "only")
            && matches!(slice.get(pos + 3).map(|t| &t.value), Some(Token::Word(w)) if w == "if"))
}

fn adapt_datatype(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let mut changed = false;
    let slice = skip_leading_assumptions(body);

    // Main datatype head after `define`
    if let Some(def_pos) = slice
        .iter()
        .position(|t| matches!(&t.value, Token::Word(w) if w == "define"))
    {
        if let Some((math_toks, _)) = extract_math_segment(&slice[def_pos + 1..]) {
            if let Some(pat) = make_function_pattern(math_toks) {
                changed |= insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
            }
        }
    }

    // Constructor clauses inside `\begin{enumerate}...\end{enumerate}`
    if let Some(enum_pos) = slice
        .iter()
        .position(|t| matches!(&t.value, Token::BeginEnv(e) if e == "enumerate"))
    {
        let mut i = enum_pos + 1;
        while i < slice.len() {
            if matches!(&slice[i].value, Token::EndEnv(e) if e == "enumerate") {
                break;
            }
            if matches!(
                &slice[i].value,
                Token::Command(c) if c == "item"
            ) || matches!(&slice[i].value, Token::NamedItem(_))
            {
                if let Some((math_toks, consumed)) = extract_math_segment(&slice[i + 1..]) {
                    if let Some(in_idx) = math_toks
                        .iter()
                        .position(|t| matches!(&t.value, Token::Command(c) if c == "in"))
                    {
                        let mut ctor_toks = &math_toks[..in_idx];
                        while has_matching_outer_parens(ctor_toks) {
                            let inner = &ctor_toks[1..ctor_toks.len() - 1];
                            if find_top_level_token(
                                inner,
                                |t| matches!(t, Token::Symbol(s) if s == ","),
                            )
                            .is_some()
                            {
                                // Preserve tuple constructors `(x, y)` / `(x, y, z)` so they
                                // normalize to `\pair` or hit reserved tuple rejection instead
                                // of registering bare infix `,`.
                                break;
                            }
                            ctor_toks = inner;
                        }
                        if let Some(pat) = make_function_pattern(ctor_toks) {
                            changed |= insert_mixfix(lexicon, pat, "", fixity, mixfix_log);
                        }
                    }
                    i += 1 + consumed;
                    continue;
                }
            }
            i += 1;
        }
    }
    changed
}

fn adapt_recursive_definition(
    lexicon: &mut Lexicon,
    body: &[Located<Token>],
    marker: &str,
    fixity: Option<SourceFixity>,
    mixfix_log: &mut Vec<(Pattern, String)>,
) -> bool {
    let slice = skip_leading_assumptions(body);
    let Some(def_pos) = slice
        .iter()
        .position(|t| matches!(&t.value, Token::Word(w) if w == "define"))
    else {
        return false;
    };
    let Some((head_toks, _)) = extract_math_segment(&slice[def_pos + 1..]) else {
        return false;
    };

    // Inspect first clause to distinguish `Equivalence` (`$lhs$ iff <stmt>.`)
    // from `Equation` (`$lhs = rhs$.`) without being fooled by `=` inside a
    // recursive predicate clause body or nested formula.
    let mut is_equivalence_clause = false;
    let mut is_equation_clause = false;
    if let Some(enum_pos) = slice
        .iter()
        .position(|t| matches!(&t.value, Token::BeginEnv(e) if e == "enumerate"))
    {
        for i in (enum_pos + 1)..slice.len() {
            if matches!(&slice[i].value, Token::Command(c) if c == "item")
                || matches!(&slice[i].value, Token::NamedItem(_))
            {
                let after_item = &slice[i + 1..];
                if let Some((clause_math, after_math)) = extract_math_segment(after_item) {
                    if is_iff_kw_at(after_item, after_math) {
                        is_equivalence_clause = true;
                    } else if clause_math
                        .iter()
                        .any(|t| matches!(&t.value, Token::Symbol(s) if s == "="))
                    {
                        is_equation_clause = true;
                    }
                }
                break;
            }
        }
    }

    if is_equation_clause && !is_equivalence_clause {
        if let Some(pat) = make_function_pattern(head_toks) {
            return insert_mixfix(lexicon, pat, marker, fixity, mixfix_log);
        }
    } else if let Some((cmd, arity)) = match_prefix_predicate(head_toks) {
        return insert_prefix_predicate(lexicon, cmd, arity, marker);
    }
    false
}
