//! Extensible Felix Lexicon (`Felix.Syntax.Lexicon`) and built-in operators,
//! relations, connectives, and mixfix precedence table.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::OnceLock;

use crate::abstract_ast::{
    AdjectiveLexicalIdentity, AdjectiveLexicalItem, AdjectiveSide, Associativity, BindingNotation,
    ConcreteType, Connective, LexicalItemSgPl, Marker, MixfixItem, Pattern, PrefixPredicate,
    RelationSymbol, SgPl, StructSymbol, VerbLexicalItem,
};
use crate::limits::{Budget, ResourceLimit, PATTERN_WIDTH, SYNTAX_ENTRIES, SYNTAX_SYMBOLS};
use crate::token::Token;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConnectiveSyntax {
    PrefixNegation(Token),
    InfixConnective {
        token: Token,
        assoc: Associativity,
        connective: Connective,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lexicon {
    pub mixfix_table: Vec<BTreeMap<Pattern, MixfixItem>>,
    /// Typed constants `(token, concrete_type, marker)` (`R13-G6-B21`).
    pub typed_constants: Vec<(Token, crate::abstract_ast::ConcreteType, Marker)>,
    pub bindings: Vec<(BindingNotation, ConcreteType)>,
    pub connectives: Vec<Vec<ConnectiveSyntax>>,
    pub prefix_predicates: Vec<(PrefixPredicate, Marker)>,
    pub struct_funs: Vec<StructSymbol>,
    pub relation_symbols: Vec<RelationSymbol>,
    pub verbs: Vec<VerbLexicalItem>,
    pub adj_ls: Vec<AdjectiveLexicalItem>,
    pub adj_rs: Vec<AdjectiveLexicalItem>,
    pub nouns: Vec<LexicalItemSgPl>,
    pub struct_nouns: Vec<LexicalItemSgPl>,
    pub funs: Vec<LexicalItemSgPl>,
}

impl ConcreteType {
    /// A binder consumes zero or more ordinary set arguments and one
    /// function (or predicate) of a set. The extra slot names its parameter.
    fn binding_arity(&self) -> Option<usize> {
        use ConcreteType::*;
        let mut ty = self;
        let mut arity = 2;
        while let Arrow(domain, target) = ty {
            match domain.as_ref() {
                Set => {
                    arity += 1;
                    ty = target;
                }
                Arrow(index, body)
                    if matches!(index.as_ref(), Set)
                        && matches!(body.as_ref(), Set | Prop)
                        && matches!(target.as_ref(), Set | Prop) =>
                {
                    return Some(arity)
                }
                _ => return None,
            }
        }
        None
    }
}

impl BindingNotation {
    fn checked_arity(command: &str, marker: &str, slot: usize, ty: &ConcreteType) -> Option<usize> {
        let arity = ty.binding_arity()?;
        ((1..arity).contains(&slot) && !marker.is_empty() && !is_reserved_core_command(command))
            .then_some(arity)
    }

    pub(crate) fn new(command: &str, marker: &str, slot: usize, ty: &ConcreteType) -> Option<Self> {
        let arity = Self::checked_arity(command, marker, slot, ty)?;
        Some(Self {
            command: command.into(),
            marker: Marker::from(marker),
            slot,
            arity,
        })
    }

    pub(crate) fn valid_for(&self, ty: &ConcreteType) -> bool {
        Self::checked_arity(&self.command, &self.marker.0, self.slot, ty) == Some(self.arity)
    }
}

/// Two imported declarations give one parser surface different meanings.
/// Failed merges leave the destination lexicon unchanged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexiconMergeError {
    pub surface: Pattern,
    pub existing: String,
    pub incoming: String,
}

impl fmt::Display for LexiconMergeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "conflicting syntax for")?;
        for token in &self.surface.0 {
            match token {
                Some(token) => write!(f, " {token}")?,
                None => write!(f, " _")?,
            }
        }
        write!(f, ": {} conflicts with {}", self.existing, self.incoming)
    }
}

impl std::error::Error for LexiconMergeError {}

/// Borrowed canonical entries retain every property affecting parsing or
/// resolution, including precedence. Their surface index is shared by merge
/// validation instead of implementing a different first-wins policy per kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LexicalEntry<'a> {
    Binding(&'a (BindingNotation, ConcreteType)),
    Expression(usize, &'a MixfixItem),
    Constant(&'a (Token, crate::abstract_ast::ConcreteType, Marker)),
    Connective(usize, &'a ConnectiveSyntax),
    PrefixPredicate(&'a (PrefixPredicate, Marker)),
    StructureOperation(&'a StructSymbol),
    Relation(&'a RelationSymbol),
    Verb(&'a VerbLexicalItem),
    Adjective(&'a AdjectiveLexicalItem),
    Noun(&'a LexicalItemSgPl),
    StructureNoun(&'a LexicalItemSgPl),
    FunctionPhrase(&'a LexicalItemSgPl),
}

impl LexicalEntry<'_> {
    fn describe(&self) -> String {
        match self {
            LexicalEntry::Binding((spec, ty)) => {
                format!(
                    "binding command `\\{}` (`{}`, type {ty})",
                    spec.command, spec.marker.0
                )
            }
            LexicalEntry::Expression(level, item) => {
                let assoc = match item.assoc {
                    Associativity::LeftAssoc => "left-associative",
                    Associativity::RightAssoc => "right-associative",
                    Associativity::NonAssoc => "non-associative",
                };
                format!("operator `{}` (precedence {level}, {assoc})", item.marker.0)
            }
            LexicalEntry::Constant((_, ty, marker)) => {
                format!("constant `{}` (type {ty})", marker.0)
            }
            LexicalEntry::Connective(level, syn) => match syn {
                ConnectiveSyntax::PrefixNegation(tok) => {
                    format!("prefix connective `{tok}` (precedence {level})")
                }
                ConnectiveSyntax::InfixConnective { token, .. } => {
                    format!("connective `{token}` (precedence {level})")
                }
            },
            LexicalEntry::PrefixPredicate((pred, marker)) => {
                format!("predicate `\\{}` (`{}`)", pred.command, marker.0)
            }
            LexicalEntry::StructureOperation(sym) => {
                format!("structure field `\\{}`", sym.0)
            }
            LexicalEntry::Relation(rel) => format!("relation `{}`", rel.marker.0),
            LexicalEntry::Verb(verb) => format!("verb `{}`", verb.marker.0),
            LexicalEntry::Adjective(adj) => match &adj.identity {
                AdjectiveLexicalIdentity::Intrinsic { marker, .. } => {
                    format!("adjective `{}`", marker.0)
                }
                AdjectiveLexicalIdentity::User(pat) => {
                    let parts: Vec<String> = pat
                        .0
                        .iter()
                        .map(|t| match t {
                            Some(tok) => tok.to_display_text(),
                            None => "_".to_owned(),
                        })
                        .collect();
                    format!("adjective `{}`", parts.join(" "))
                }
            },
            LexicalEntry::Noun(item) => format!("noun `{}`", item.marker.0),
            LexicalEntry::StructureNoun(item) => format!("structure noun `{}`", item.marker.0),
            LexicalEntry::FunctionPhrase(item) => format!("function phrase `{}`", item.marker.0),
        }
    }
}

type SurfaceTable<'a> = std::collections::HashMap<std::borrow::Cow<'a, Pattern>, LexicalEntry<'a>>;

/// Count declarations and symbols before a lexicon is used to generate rules.
/// A graph charges each local delta once, regardless of how many import paths
/// carry it. Standalone callers can supply their own, manually built lexicons.
pub(crate) struct SyntaxBudget {
    entries: Budget,
    symbols: Budget,
}

impl SyntaxBudget {
    pub(crate) fn new() -> Self {
        Self {
            entries: SYNTAX_ENTRIES.budget(),
            symbols: SYNTAX_SYMBOLS.budget(),
        }
    }

    pub(crate) fn charge(&mut self, lexicon: &Lexicon) -> Result<(), ResourceLimit> {
        use LexicalEntry::*;

        self.entries.consume(lexicon.entry_count_hint())?;
        // Precedence levels generate nonterminals even when empty.
        PATTERN_WIDTH.check(lexicon.mixfix_table.len() + lexicon.connectives.len())?;
        let mut charge_width = |width| {
            PATTERN_WIDTH.check(width)?;
            self.symbols.consume(width)
        };
        for entry in lexicon.entries() {
            match entry {
                Binding((spec, _)) => charge_width(spec.arity.saturating_mul(3).saturating_add(1))?,
                Expression(_, item) => charge_width(item.pattern.0.len())?,
                PrefixPredicate((pred, _)) => {
                    charge_width(pred.arity.saturating_mul(3).saturating_add(1))?
                }
                Relation(rel) => {
                    charge_width(rel.parameter_arity.saturating_mul(3).saturating_add(3))?
                }
                Verb(v) => {
                    charge_width(v.sg.0.len())?;
                    charge_width(v.pl.0.len())?;
                }
                Adjective(adj) => match &adj.identity {
                    AdjectiveLexicalIdentity::User(p)
                    | AdjectiveLexicalIdentity::Intrinsic { pattern: p, .. } => {
                        charge_width(p.0.len())?
                    }
                },
                StructureNoun(item) => {
                    // Math-mode prose words can expand into a terminal per character.
                    charge_width(
                        item.pattern
                            .sg
                            .0
                            .iter()
                            .map(|part| match part {
                                Some(Token::Word(w)) => w.len(),
                                _ => 1,
                            })
                            .sum(),
                    )?;
                    charge_width(item.pattern.pl.0.len())?;
                }
                Noun(item) | FunctionPhrase(item) => {
                    charge_width(item.pattern.sg.0.len())?;
                    charge_width(item.pattern.pl.0.len())?;
                }
                Constant(_) | Connective(_, _) | StructureOperation(_) => charge_width(1)?,
            }
        }
        Ok(())
    }
}

impl<'a> LexicalEntry<'a> {
    /// Visit each canonical surface pattern without cloning when already stored inline (`R15-G7-P1-3`).
    fn for_each_surface(&self, mut f: impl FnMut(std::borrow::Cow<'a, Pattern>)) {
        use std::borrow::Cow;
        match self {
            Self::Expression(_, item) => f(Cow::Borrowed(&item.pattern)),
            Self::Binding((spec, _)) => {
                let token = Token::Command(spec.command.clone());
                f(Cow::Owned(Pattern(vec![Some(token.clone())])));
                let mut parts = vec![Some(token)];
                for _ in 0..spec.arity {
                    parts.extend([
                        Some(Token::InvisibleBraceL),
                        None,
                        Some(Token::InvisibleBraceR),
                    ]);
                }
                f(Cow::Owned(Pattern(parts)));
            }
            Self::Constant((token, _, _)) => f(Cow::Owned(Pattern(vec![Some(token.clone())]))),
            Self::Connective(_, ConnectiveSyntax::PrefixNegation(tok)) => {
                f(Cow::Owned(Pattern(vec![Some(tok.clone()), None])))
            }
            Self::Connective(_, ConnectiveSyntax::InfixConnective { token, .. }) => {
                f(Cow::Owned(Pattern(vec![None, Some(token.clone()), None])))
            }
            Self::PrefixPredicate((pred, _)) => {
                let mut parts = vec![Some(Token::Command(pred.command.clone()))];
                for _ in 0..pred.arity {
                    parts.extend([
                        Some(Token::InvisibleBraceL),
                        None,
                        Some(Token::InvisibleBraceR),
                    ]);
                }
                f(Cow::Owned(Pattern(parts)));
                if pred.arity != 0 {
                    f(Cow::Owned(Pattern(vec![Some(Token::Command(
                        pred.command.clone(),
                    ))])));
                }
            }
            Self::StructureOperation(symbol) => {
                f(Cow::Owned(Pattern(vec![Some(Token::Command(
                    symbol.0.clone(),
                ))])));
                f(Cow::Owned(Pattern(vec![
                    Some(Token::Command(symbol.0.clone())),
                    Some(Token::BracketL),
                    None,
                    Some(Token::BracketR),
                ])));
            }
            Self::Relation(rel) => {
                let mut parts = vec![None, Some(rel.token.clone())];
                for _ in 0..rel.parameter_arity {
                    parts.extend([
                        Some(Token::InvisibleBraceL),
                        None,
                        Some(Token::InvisibleBraceR),
                    ]);
                }
                parts.push(None);
                f(Cow::Owned(Pattern(parts)));
                if rel.parameter_arity != 0 {
                    f(Cow::Owned(Pattern(vec![
                        None,
                        Some(rel.token.clone()),
                        None,
                    ])));
                }
            }
            Self::Verb(verb) => {
                f(Cow::Borrowed(&verb.sg));
                f(Cow::Borrowed(&verb.pl));
            }
            Self::Adjective(adj) => match &adj.identity {
                AdjectiveLexicalIdentity::User(pattern)
                | AdjectiveLexicalIdentity::Intrinsic { pattern, .. } => f(Cow::Borrowed(pattern)),
            },
            Self::Noun(item) | Self::StructureNoun(item) => {
                f(Cow::Borrowed(&item.pattern.sg));
                f(Cow::Borrowed(&item.pattern.pl));
            }
            Self::FunctionPhrase(item) => f(Cow::Borrowed(&item.pattern.sg)),
        }
    }

    fn surfaces(&self) -> Vec<Pattern> {
        let mut out = Vec::new();
        self.for_each_surface(|cow| out.push(cow.into_owned()));
        out
    }
}

fn bin_op(tok: Token, assoc: Associativity, marker: &str) -> MixfixItem {
    MixfixItem {
        pattern: Pattern::from_holey(vec![None, Some(tok), None]),
        marker: Marker::from(marker),
        assoc,
    }
}

fn cmd_ident(cmd: &str) -> MixfixItem {
    MixfixItem {
        pattern: Pattern::from_holey(vec![Some(Token::Command(cmd.to_string()))]),
        marker: Marker::from(cmd),
        assoc: Associativity::NonAssoc,
    }
}

fn unary_cmd(cmd: &str) -> MixfixItem {
    MixfixItem {
        pattern: Pattern::from_holey(vec![
            Some(Token::Command(cmd.to_string())),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
        ]),
        marker: Marker::from(cmd),
        assoc: Associativity::NonAssoc,
    }
}

fn binary_cmd(cmd: &str) -> MixfixItem {
    MixfixItem {
        pattern: Pattern::from_holey(vec![
            Some(Token::Command(cmd.to_string())),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
        ]),
        marker: Marker::from(cmd),
        assoc: Associativity::NonAssoc,
    }
}

/// Structural Felix commands disallowed inside text-phrase lexicon entries
/// (`Verb`, `Adjective`, `Noun`, `StructureNoun`, `FunctionPhrase`). Ordinary
/// display/math commands (such as `\in` in `\in-transitive` or `\Ttwo{}` per
/// Haskell `Adapt.hs:1230-1240`) remain allowed.
pub(crate) fn is_reserved_text_phrase_command(cmd: &str) -> bool {
    matches!(
        cmd,
        "label"
            | "ref"
            | "auto"
            | "obv"
            | "caseOf"
            | "hyperref"
            | "import"
            | "begin"
            | "end"
            | "text"
            | "item"
            | "verbbase"
            | "explanation"
            | "left"
            | "right"
    )
}

/// Core hardcoded LaTeX commands and built-in logical/relational heads that
/// cannot be claimed by user mixfix, typed-constant, prefix-predicate, or
/// structure-field declarations.
pub fn is_reserved_core_command(cmd: &str) -> bool {
    matches!(
        cmd,
        "forall"
            | "exists"
            | "bot"
            | "top"
            | "not"
            | "to"
            | "Set"
            | "Prop"
            | "fun"
            | "Bind"
            | "Apply"
            | "Select"
            | "structure"
            | "reduct"
            | "mathrel"
            | "mid"
            | "middle"
            | "opaqueInteger"
            | "implies"
            | "iff"
            | "land"
            | "lor"
            | "lnot"
            | "in"
            | "notin"
            | "neq"
            | "rless"
            | "label"
            | "ref"
            | "auto"
            | "obv"
            | "caseOf"
            | "hyperref"
            | "import"
            | "begin"
            | "end"
            | "text"
            | "item"
            | "verbbase"
            | "explanation"
            | "left"
            | "right"
    )
}

fn is_comma_separated_holes(parts: &[Option<Token>]) -> bool {
    if parts.is_empty() || parts.len().is_multiple_of(2) {
        return false;
    }
    for (idx, part) in parts.iter().enumerate() {
        if idx.is_multiple_of(2) {
            if part.is_some() {
                return false;
            }
        } else if !matches!(part, Some(Token::Symbol(s)) if s == ",") {
            return false;
        }
    }
    true
}

/// Patterns reserved by the core expression/numeric grammar that cannot be
/// claimed or shadowed by user mixfix declarations.
pub fn is_reserved_mixfix_pattern(pat: &Pattern) -> bool {
    let parts = pat.0.as_slice();
    match parts {
        [Some(Token::Integer(_))] => return true,
        [Some(Token::Symbol(s)), None] if s == "-" => return true,
        [Some(Token::Symbol(s)), Some(Token::Integer(_))] if s == "-" => return true,
        // Parenthesized expression `( _ )` and tuples `( _ , _ [, _]* )`
        [Some(Token::ParenL), mid @ .., Some(Token::ParenR)] if is_comma_separated_holes(mid) => {
            return true;
        }
        // Finite set literals `\{ \}` and `\{ _ [, _]* \}`
        [Some(Token::VisibleBraceL), mid @ .., Some(Token::VisibleBraceR)]
            if mid.is_empty() || is_comma_separated_holes(mid) =>
        {
            return true;
        }
        // Set comprehension / separation `\{ _ | _ \}`
        [Some(Token::VisibleBraceL), None, Some(Token::Symbol(s)), None, Some(Token::VisibleBraceR)]
            if s == "|" =>
        {
            return true;
        }
        // Function application `_ ( _ [, _]* )`
        [None, Some(Token::ParenL), mid @ .., Some(Token::ParenR)]
            if is_comma_separated_holes(mid) =>
        {
            return true;
        }
        _ => {}
    }
    let mut delim_depth = 0usize;
    for part in parts {
        match part {
            Some(Token::Command(c)) if is_reserved_core_command(c) => return true,
            Some(
                Token::ParenL | Token::BracketL | Token::InvisibleBraceL | Token::VisibleBraceL,
            ) => {
                delim_depth += 1;
            }
            Some(
                Token::ParenR | Token::BracketR | Token::InvisibleBraceR | Token::VisibleBraceR,
            ) => {
                delim_depth = delim_depth.saturating_sub(1);
            }
            Some(Token::Symbol(s)) => {
                // Always-structural assignment/alignment/equality punctuation cannot appear
                // anywhere in a user expression pattern; `,`, `:`, `.`, `|` cannot appear at
                // top level outside enclosing brackets/delimiters.
                if matches!(s.as_str(), "=" | ":=" | "&" | "&=" | ";") {
                    return true;
                }
                if delim_depth == 0 && is_reserved_structural_relation_symbol(s) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn is_reserved_structural_relation_symbol(sym: &str) -> bool {
    matches!(sym, "," | ":" | "." | "|" | "&" | "&=" | ";" | ":=" | "=")
}

/// Validate that a newly incoming lexical entry does not claim reserved core
/// syntax unless it is an exact built-in entry from `Lexicon::fixed_builtins()`.
fn check_reserved_entry(entry: &LexicalEntry<'_>) -> Result<(), LexiconMergeError> {
    let fixed = Lexicon::fixed_builtins();
    let reject = |surface: Pattern| {
        Err(LexiconMergeError {
            surface,
            existing: "reserved core syntax".to_string(),
            incoming: entry.describe(),
        })
    };
    match entry {
        LexicalEntry::Expression(_, item) => {
            if !item.pattern.0.iter().any(|p| p.is_some())
                || is_reserved_mixfix_pattern(&item.pattern)
            {
                return reject(item.pattern.clone());
            }
        }
        LexicalEntry::Binding((spec, ty)) => {
            if !spec.valid_for(ty) {
                return reject(Pattern(vec![Some(Token::Command(spec.command.clone()))]));
            }
        }
        LexicalEntry::Constant((tok, _, _)) => {
            if matches!(tok, Token::Command(c) if is_reserved_core_command(c)) {
                return reject(Pattern(vec![Some(tok.clone())]));
            }
        }
        LexicalEntry::PrefixPredicate((pred, _)) => {
            if is_reserved_core_command(&pred.command) {
                return reject(
                    entry.surfaces().into_iter().next().unwrap_or_else(|| {
                        Pattern(vec![Some(Token::Command(pred.command.clone()))])
                    }),
                );
            }
        }
        LexicalEntry::StructureOperation(sym) => {
            if is_reserved_core_command(&sym.0) {
                return reject(Pattern(vec![Some(Token::Command(sym.0.clone()))]));
            }
        }
        LexicalEntry::Relation(rel) => {
            let reserved_tok = match &rel.token {
                Token::Command(c) => is_reserved_core_command(c),
                Token::Symbol(s) => is_reserved_structural_relation_symbol(s),
                _ => false,
            };
            if reserved_tok && !fixed.relation_symbols.contains(rel) {
                return reject(
                    entry
                        .surfaces()
                        .into_iter()
                        .next()
                        .unwrap_or_else(|| Pattern(vec![None, Some(rel.token.clone()), None])),
                );
            }
        }
        LexicalEntry::Connective(lvl, conn) => {
            let tok = match conn {
                ConnectiveSyntax::PrefixNegation(t) => t,
                ConnectiveSyntax::InfixConnective { token, .. } => token,
            };
            let is_fixed = fixed
                .connectives
                .get(*lvl)
                .is_some_and(|g| g.contains(conn));
            if !is_fixed && matches!(tok, Token::Command(c) if is_reserved_core_command(c)) {
                return reject(
                    entry
                        .surfaces()
                        .into_iter()
                        .next()
                        .unwrap_or_else(|| Pattern(vec![Some(tok.clone())])),
                );
            }
        }
        LexicalEntry::Verb(_)
        | LexicalEntry::Adjective(_)
        | LexicalEntry::Noun(_)
        | LexicalEntry::StructureNoun(_)
        | LexicalEntry::FunctionPhrase(_) => {
            let is_fixed_entry = match entry {
                LexicalEntry::Verb(v) => fixed.verbs.contains(v),
                LexicalEntry::Adjective(a) => fixed.adj_ls.contains(a) || fixed.adj_rs.contains(a),
                LexicalEntry::Noun(n) => fixed.nouns.contains(n),
                LexicalEntry::StructureNoun(n) => fixed.struct_nouns.contains(n),
                LexicalEntry::FunctionPhrase(f) => fixed.funs.contains(f),
                _ => false,
            };
            for surface in entry.surfaces() {
                if !surface.0.iter().any(|p| p.is_some()) {
                    return reject(surface);
                }
                if !is_fixed_entry {
                    for slot in &surface.0 {
                        if matches!(slot, Some(Token::Command(c)) if is_reserved_text_phrase_command(c))
                        {
                            return reject(surface);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

impl Lexicon {
    /// An empty declaration delta, without implicit built-in syntax.
    pub(crate) fn empty() -> Self {
        Self {
            mixfix_table: vec![BTreeMap::new(); 10],
            typed_constants: Vec::new(),
            bindings: Vec::new(),
            connectives: Vec::new(),
            prefix_predicates: Vec::new(),
            struct_funs: Vec::new(),
            relation_symbols: Vec::new(),
            verbs: Vec::new(),
            adj_ls: Vec::new(),
            adj_rs: Vec::new(),
            nouns: Vec::new(),
            struct_nouns: Vec::new(),
            funs: Vec::new(),
        }
    }

    /// Complete built-in Felix lexicon matching `Felix.Syntax.Lexicon.builtins`.
    pub fn builtins() -> Self {
        let levels: Vec<Vec<MixfixItem>> = vec![
            vec![],
            vec![
                bin_op(Token::Symbol("+".into()), Associativity::LeftAssoc, "add"),
                bin_op(
                    Token::Command("union".into()),
                    Associativity::LeftAssoc,
                    "union",
                ),
                bin_op(Token::Symbol("-".into()), Associativity::LeftAssoc, "minus"),
                bin_op(
                    Token::Command("rminus".into()),
                    Associativity::LeftAssoc,
                    "rminus",
                ),
                bin_op(
                    Token::Command("monus".into()),
                    Associativity::LeftAssoc,
                    "monus",
                ),
            ],
            vec![bin_op(
                Token::Command("relcomp".into()),
                Associativity::LeftAssoc,
                "relcomp",
            )],
            vec![bin_op(
                Token::Command("circ".into()),
                Associativity::LeftAssoc,
                "circ",
            )],
            vec![
                bin_op(
                    Token::Command("mul".into()),
                    Associativity::LeftAssoc,
                    "mul",
                ),
                bin_op(
                    Token::Command("inter".into()),
                    Associativity::LeftAssoc,
                    "inter",
                ),
                bin_op(
                    Token::Command("rmul".into()),
                    Associativity::LeftAssoc,
                    "rmul",
                ),
            ],
            vec![bin_op(
                Token::Command("setminus".into()),
                Associativity::LeftAssoc,
                "setminus",
            )],
            vec![bin_op(
                Token::Command("times".into()),
                Associativity::RightAssoc,
                "times",
            )],
            vec![],
            vec![
                binary_cmd("rfrac"),
                binary_cmd("exp"),
                binary_cmd("repl"),
                binary_cmd("sep"),
                binary_cmd("lfp"),
                unary_cmd("unions"),
                unary_cmd("choice"),
                unary_cmd("cumul"),
                unary_cmd("fst"),
                unary_cmd("snd"),
                unary_cmd("pow"),
                unary_cmd("neg"),
                unary_cmd("inv"),
                unary_cmd("abs"),
                binary_cmd("cons"),
                binary_cmd("pair"),
                binary_cmd("upair"),
            ],
            vec![
                cmd_ident("emptyset"),
                cmd_ident("naturals"),
                cmd_ident("naturalsPlus"),
                cmd_ident("integers"),
                cmd_ident("rationals"),
                cmd_ident("reals"),
                cmd_ident("unit"),
                cmd_ident("zero"),
            ],
        ];

        let mixfix_table = levels
            .into_iter()
            .map(|lvl| {
                lvl.into_iter()
                    .map(|item| (item.pattern.clone(), item))
                    .collect()
            })
            .collect();

        let connectives = vec![
            vec![ConnectiveSyntax::InfixConnective {
                token: Token::Command("iff".into()),
                assoc: Associativity::NonAssoc,
                connective: Connective::Equivalence,
            }],
            vec![ConnectiveSyntax::InfixConnective {
                token: Token::Command("implies".into()),
                assoc: Associativity::RightAssoc,
                connective: Connective::Implication,
            }],
            vec![ConnectiveSyntax::InfixConnective {
                token: Token::Command("lor".into()),
                assoc: Associativity::LeftAssoc,
                connective: Connective::Disjunction,
            }],
            vec![ConnectiveSyntax::InfixConnective {
                token: Token::Command("land".into()),
                assoc: Associativity::LeftAssoc,
                connective: Connective::Conjunction,
            }],
            vec![ConnectiveSyntax::PrefixNegation(Token::Command(
                "lnot".into(),
            ))],
        ];

        let relation_symbols = vec![
            RelationSymbol {
                token: Token::Symbol("=".into()),
                parameter_arity: 0,
                marker: Marker::from("eq"),
            },
            RelationSymbol {
                token: Token::Command("rless".into()),
                parameter_arity: 0,
                marker: Marker::from("rless"),
            },
            RelationSymbol {
                token: Token::Command("neq".into()),
                parameter_arity: 0,
                marker: Marker::from("neq"),
            },
            RelationSymbol {
                token: Token::Command("in".into()),
                parameter_arity: 0,
                marker: Marker::from("elem"),
            },
            RelationSymbol {
                token: Token::Command("notin".into()),
                parameter_arity: 0,
                marker: Marker::from("notelem"),
            },
        ];

        let prefix_predicates = vec![
            (
                PrefixPredicate {
                    command: "Cong".into(),
                    arity: 4,
                },
                Marker::from("cong"),
            ),
            (
                PrefixPredicate {
                    command: "Betw".into(),
                    arity: 3,
                },
                Marker::from("betw"),
            ),
        ];

        let adj_rs = vec![AdjectiveLexicalItem {
            side: AdjectiveSide::Right,
            identity: AdjectiveLexicalIdentity::Intrinsic {
                pattern: Pattern::from_holey(vec![
                    Some(Token::Word("equal".into())),
                    Some(Token::Word("to".into())),
                    None,
                ]),
                marker: Marker::from("eq"),
            },
        }];

        let verbs = vec![VerbLexicalItem {
            sg: Pattern::from_holey(vec![Some(Token::Word("equals".into())), None]),
            pl: Pattern::from_holey(vec![Some(Token::Word("equal".into())), None]),
            marker: Marker::from("eq"),
        }];

        let nouns = vec![
            LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern::from_holey(vec![Some(Token::Word("set".into()))]),
                    pl: Pattern::from_holey(vec![Some(Token::Word("sets".into()))]),
                },
                marker: Marker::from("set"),
            },
            LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern::from_holey(vec![Some(Token::Word("point".into()))]),
                    pl: Pattern::from_holey(vec![Some(Token::Word("points".into()))]),
                },
                marker: Marker::from("point"),
            },
            LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern::from_holey(vec![
                        Some(Token::Word("element".into())),
                        Some(Token::Word("of".into())),
                        None,
                    ]),
                    pl: Pattern::from_holey(vec![
                        Some(Token::Word("elements".into())),
                        Some(Token::Word("of".into())),
                        None,
                    ]),
                },
                marker: Marker::from("elem"),
            },
        ];

        let struct_nouns = vec![
            LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern::from_holey(vec![Some(Token::Word("record".into()))]),
                    pl: Pattern::from_holey(vec![Some(Token::Word("records".into()))]),
                },
                marker: Marker::from("record"),
            },
            LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern::from_holey(vec![
                        Some(Token::Word("onesorted".into())),
                        Some(Token::Word("structure".into())),
                    ]),
                    pl: Pattern::from_holey(vec![
                        Some(Token::Word("onesorted".into())),
                        Some(Token::Word("structures".into())),
                    ]),
                },
                marker: Marker::from("onesorted_structure"),
            },
        ];

        Self {
            mixfix_table,
            typed_constants: Vec::new(),
            bindings: Vec::new(),
            connectives,
            prefix_predicates,
            struct_funs: vec![StructSymbol("carrier".into())],
            relation_symbols,
            verbs,
            adj_ls: Vec::new(),
            adj_rs,
            nouns,
            struct_nouns,
            funs: Vec::new(),
        }
    }

    fn fixed_builtins() -> &'static Lexicon {
        static BUILTINS: OnceLock<Lexicon> = OnceLock::new();
        BUILTINS.get_or_init(Lexicon::builtins)
    }

    /// Cheap O(1) total entry count across all lexicon tables, used to seed
    /// multi-import merges from the largest parent (`R14-G7-P1-5`).
    pub fn entry_count_hint(&self) -> usize {
        self.mixfix_table.iter().map(BTreeMap::len).sum::<usize>()
            + self.typed_constants.len()
            + self.bindings.len()
            + self.connectives.iter().map(Vec::len).sum::<usize>()
            + self.prefix_predicates.len()
            + self.struct_funs.len()
            + self.relation_symbols.len()
            + self.verbs.len()
            + self.adj_ls.len()
            + self.adj_rs.len()
            + self.nouns.len()
            + self.struct_nouns.len()
            + self.funs.len()
    }

    fn entries(&self) -> impl Iterator<Item = LexicalEntry<'_>> {
        self.mixfix_table
            .iter()
            .enumerate()
            .flat_map(|(level, table)| {
                table
                    .values()
                    .map(move |item| LexicalEntry::Expression(level, item))
            })
            .chain(self.typed_constants.iter().map(LexicalEntry::Constant))
            .chain(self.bindings.iter().map(LexicalEntry::Binding))
            .chain(
                self.connectives
                    .iter()
                    .enumerate()
                    .flat_map(|(level, group)| {
                        group
                            .iter()
                            .map(move |conn| LexicalEntry::Connective(level, conn))
                    }),
            )
            .chain(
                self.prefix_predicates
                    .iter()
                    .map(LexicalEntry::PrefixPredicate),
            )
            .chain(
                self.struct_funs
                    .iter()
                    .map(LexicalEntry::StructureOperation),
            )
            .chain(self.relation_symbols.iter().map(LexicalEntry::Relation))
            .chain(self.verbs.iter().map(LexicalEntry::Verb))
            .chain(
                self.adj_ls
                    .iter()
                    .chain(&self.adj_rs)
                    .map(LexicalEntry::Adjective),
            )
            .chain(self.nouns.iter().map(LexicalEntry::Noun))
            .chain(self.struct_nouns.iter().map(LexicalEntry::StructureNoun))
            .chain(self.funs.iter().map(LexicalEntry::FunctionPhrase))
    }

    /// Look up the actual two-argument command, including the brace delimiters.
    /// A citation label of the same spelling never supplies an operator.
    pub(crate) fn binary_command_marker(&self, name: &str) -> Option<Marker> {
        let pattern = binary_cmd(name).pattern;
        self.mixfix_table
            .iter()
            .find_map(|level| level.get(&pattern))
            .map(|item| item.marker.clone())
    }

    /// Return true iff any lexical category in `self` already reserves `surface`.
    pub(crate) fn has_surface(&self, surface: &Pattern) -> bool {
        self.entries()
            .any(|entry| entry.surfaces().iter().any(|s| s == surface))
    }

    /// Drop entries from `delta` that cleanly reuse an existing entry in `self`
    /// without altering its syntax (matching Haskell `ReuseFixedSyntax` and
    /// `ReuseImportedSyntax` in `Felix.Parse`). Any genuine conflict remains in
    /// `delta` so `merge_from_reporting_change` rejects it transactionally.
    pub(crate) fn prune_reused_for_adaptation(
        &self,
        delta: &mut Lexicon,
        has_explicit_fixity: bool,
    ) {
        let fixed = Self::fixed_builtins();
        for (lvl_idx, table) in delta.mixfix_table.iter_mut().enumerate() {
            table.retain(|pat, item| {
                let reuses_fixed = fixed.mixfix_table.iter().any(|lvl| lvl.contains_key(pat))
                    && self.mixfix_table.iter().any(|lvl| lvl.contains_key(pat));
                let reuses_identical_entry = self
                    .mixfix_table
                    .get(lvl_idx)
                    .and_then(|lvl| lvl.get(pat))
                    .is_some_and(|ex| ex == item);
                // Match Haskell `Parse.hs:2380-2388` (`ReuseImportedSyntax`): redeclaring
                // an imported infix operator (level 0..7) with the same marker and NO
                // explicit fixity pragma reuses the imported syntax.
                let reuses_imported_any_level = !has_explicit_fixity
                    && self.mixfix_table.iter().any(|lvl| {
                        lvl.get(pat).is_some_and(|ex| {
                            ex.marker == item.marker && ex.pattern == item.pattern
                        })
                    });
                !(reuses_fixed || reuses_identical_entry || reuses_imported_any_level)
            });
        }
        delta
            .adj_rs
            .retain(|a| !(fixed.adj_rs.contains(a) && self.adj_rs.contains(a)));
        delta
            .adj_ls
            .retain(|a| !(fixed.adj_ls.contains(a) && self.adj_ls.contains(a)));
        delta.prefix_predicates.retain(|(pred, _)| {
            !(fixed.prefix_predicates.iter().any(|(p, _)| p == pred)
                && self.prefix_predicates.iter().any(|(p, _)| p == pred))
        });
        delta.relation_symbols.retain(|rel| {
            !(fixed
                .relation_symbols
                .iter()
                .any(|r| r.token == rel.token && r.parameter_arity == rel.parameter_arity)
                && self
                    .relation_symbols
                    .iter()
                    .any(|r| r.token == rel.token && r.parameter_arity == rel.parameter_arity))
        });
        delta.verbs.retain(|v| {
            !(fixed.verbs.iter().any(|fv| fv.sg == v.sg && fv.pl == v.pl)
                && self.verbs.iter().any(|sv| sv.sg == v.sg && sv.pl == v.pl))
        });
        delta.nouns.retain(|n| {
            !(fixed.nouns.iter().any(|fn_| fn_.pattern == n.pattern)
                && self.nouns.iter().any(|sn| sn.pattern == n.pattern))
        });
        delta.struct_nouns.retain(|n| {
            !(fixed
                .struct_nouns
                .iter()
                .any(|fn_| fn_.pattern == n.pattern)
                && self.struct_nouns.iter().any(|sn| sn.pattern == n.pattern))
        });
        delta.funs.retain(|f| {
            !(fixed.funs.iter().any(|ff| ff.pattern == f.pattern)
                && self.funs.iter().any(|sf| sf.pattern == f.pattern))
        });
    }

    /// Returns `true` when this lexicon contains zero entries in any category (`R12-G7-4`).
    pub fn is_empty(&self) -> bool {
        self.mixfix_table.iter().all(BTreeMap::is_empty)
            && self.typed_constants.is_empty()
            && self.bindings.is_empty()
            && self.prefix_predicates.is_empty()
            && self.struct_funs.is_empty()
            && self.connectives.iter().all(Vec::is_empty)
            && self.relation_symbols.is_empty()
            && self.adj_ls.is_empty()
            && self.adj_rs.is_empty()
            && self.verbs.is_empty()
            && self.nouns.is_empty()
            && self.struct_nouns.is_empty()
            && self.funs.is_empty()
    }

    /// Compute the minimum required immediately following braced `{...}` argument
    fn for_each_math_command_arity<'a>(&'a self, mut record: impl FnMut(&'a str, usize, bool)) {
        for lvl in &self.mixfix_table {
            for pat in lvl.keys() {
                let slots = &pat.0;
                for (i, slot) in slots.iter().enumerate() {
                    if let Some(Token::Command(c)) = slot {
                        let mut k = i + 1;
                        let mut takes_opt_bracket = false;
                        // Skip an optional balanced `[...]` parameter group immediately following
                        // `cmd` (e.g. `\indexx[k]{x}`) before counting mandatory `{...}` groups.
                        if k < slots.len() && matches!(slots[k], Some(Token::BracketL)) {
                            let mut brd = 1usize;
                            let mut j = k + 1;
                            while j < slots.len() && brd > 0 {
                                match &slots[j] {
                                    Some(Token::BracketL) => brd += 1,
                                    Some(Token::BracketR) => brd -= 1,
                                    _ => {}
                                }
                                j += 1;
                            }
                            if brd == 0 {
                                takes_opt_bracket = true;
                                k = j;
                            }
                        }
                        let mut groups = 0usize;
                        while k < slots.len() && matches!(slots[k], Some(Token::InvisibleBraceL)) {
                            let mut bd = 1usize;
                            k += 1;
                            while k < slots.len() && bd > 0 {
                                match &slots[k] {
                                    Some(Token::InvisibleBraceL) => bd += 1,
                                    Some(Token::InvisibleBraceR) => bd -= 1,
                                    _ => {}
                                }
                                k += 1;
                            }
                            if bd == 0 {
                                groups += 1;
                            } else {
                                break;
                            }
                        }
                        // For prefix `Command` patterns starting at slot 0, also count
                        // consecutive immediate unbraced `None` holes (`R15-G2-P2-2`) so
                        // macros like `\foo #1` cannot be emitted bare in prose math.
                        if i == 0 {
                            while k < slots.len() && slots[k].is_none() {
                                groups += 1;
                                k += 1;
                            }
                        }
                        record(c, groups, takes_opt_bracket);
                    }
                }
            }
        }
        for (spec, _) in &self.bindings {
            record(&spec.command, spec.arity, false);
        }
        for (t, _, _) in &self.typed_constants {
            if let Token::Command(c) = t {
                record(c, 0, false);
            }
        }
        for (pp, _) in &self.prefix_predicates {
            record(&pp.command, pp.arity, false);
        }
        for sf in &self.struct_funs {
            record(&sf.0, 0, true);
        }
        for lvl in &self.connectives {
            for c in lvl {
                match c {
                    ConnectiveSyntax::PrefixNegation(Token::Command(s))
                    | ConnectiveSyntax::InfixConnective {
                        token: Token::Command(s),
                        ..
                    } => record(s, 0, false),
                    _ => {}
                }
            }
        }
        for r in &self.relation_symbols {
            if let Token::Command(c) = &r.token {
                record(c, r.parameter_arity, false);
            }
        }
    }

    /// Return `(required_braced_args, takes_optional_bracket)` for a **math-mode** command
    /// registered in this lexicon (ignoring English prose lexical phrases).
    /// Takes `max` across duplicate/overlapping patterns so a zero-arg entry cannot
    /// downgrade a macro's required argument count (`R15-G2-P2-2`).
    pub fn math_command_info(&self, cmd: &str) -> Option<(usize, bool)> {
        let mut best: Option<(usize, bool)> = None;
        self.for_each_math_command_arity(|c, n, opt_br| {
            if c == cmd {
                best = Some(match best {
                    Some((prev_n, prev_opt)) => (prev_n.max(n), prev_opt || opt_br),
                    None => (n, opt_br),
                });
            }
        });
        best
    }

    /// Return the required immediate braced argument count for a **math-mode** command
    /// registered in this lexicon (ignoring English text lexical phrases such as
    /// adjectives/nouns/verbs, `R13-G2-F3`, `R15-G2-P2-2`).
    pub fn math_command_min_braced_args(&self, cmd: &str) -> Option<usize> {
        self.math_command_info(cmd).map(|(n, _)| n)
    }

    /// Build a zero-copy `HashMap<&str, (usize, bool)>` index mapping all **math-mode**
    /// commands to `(required_braced_args, takes_optional_bracket)` for batch prose-math
    /// validation without cloning command strings (`R17-G7-P2-3`).
    pub fn build_math_command_info_ref_index(
        &self,
    ) -> std::collections::HashMap<&str, (usize, bool)> {
        let mut idx: std::collections::HashMap<&str, (usize, bool)> =
            std::collections::HashMap::new();
        self.for_each_math_command_arity(|cmd, n, opt_br| {
            idx.entry(cmd)
                .and_modify(|(prev_n, prev_opt)| {
                    *prev_n = (*prev_n).max(n);
                    *prev_opt = *prev_opt || opt_br;
                })
                .or_insert((n, opt_br));
        });
        idx
    }

    /// Build a fast `HashMap<String, (usize, bool)>` index mapping all **math-mode** commands
    /// to `(required_braced_args, takes_optional_bracket)` for batch prose-math validation.
    pub fn build_math_command_info_index(
        &self,
    ) -> std::collections::HashMap<String, (usize, bool)> {
        self.build_math_command_info_ref_index()
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect()
    }

    /// Build a fast `HashMap<String, usize>` index of all **math-mode** commands and
    /// their minimum required braced argument counts for batch prose-math validation
    /// (`R13-G7-P3-6`).
    pub fn build_math_command_index(&self) -> std::collections::HashMap<String, usize> {
        self.build_math_command_info_index()
            .into_iter()
            .map(|(k, (n, _))| (k, n))
            .collect()
    }

    /// Returns `true` if `cmd` (without leading `\`) is registered as a math-mode
    /// command in this lexicon (`R13-G2-F3`).
    pub fn contains_command(&self, cmd: &str) -> bool {
        self.math_command_min_braced_args(cmd).is_some()
    }

    /// Returns `true` if any entry in this lexicon introduces `surface`.
    /// Used only on conflict error paths to locate offending provider modules.
    pub fn contains_surface(&self, target: &Pattern) -> bool {
        self.entry_for_surface(target).is_some()
    }

    /// Return the canonical lexical entry introducing `target` in this lexicon, if any.
    /// Used strictly on conflict error paths.
    pub(crate) fn entry_for_surface<'a>(&'a self, target: &Pattern) -> Option<LexicalEntry<'a>> {
        for entry in self.entries() {
            let mut matched = false;
            entry.for_each_surface(|surface| {
                if surface.as_ref() == target {
                    matched = true;
                }
            });
            if matched {
                return Some(entry);
            }
        }
        None
    }

    /// Returns `true` iff this lexicon introduces `expected` for `target`.
    /// Used strictly on conflict error paths.
    pub(crate) fn contains_entry_for_surface(
        &self,
        target: &Pattern,
        expected: &LexicalEntry<'_>,
    ) -> bool {
        for entry in self.entries() {
            let mut matched = false;
            entry.for_each_surface(|surface| {
                if surface.as_ref() == target {
                    matched = true;
                }
            });
            if matched && &entry == expected {
                return true;
            }
        }
        false
    }

    /// Merge imported syntax transactionally. Repeated identical entries are
    /// idempotent; conflicting meanings for any shared surface are rejected in
    /// either import order, before any entry is published.
    pub fn merge_from(&mut self, other: &Lexicon) -> Result<(), LexiconMergeError> {
        self.merge_from_reporting_change(other).map(|_| ())
    }

    pub(crate) fn merge_from_reporting_change(
        &mut self,
        other: &Lexicon,
    ) -> Result<bool, LexiconMergeError> {
        if other.is_empty() {
            return Ok(false);
        }
        self.merge_from_many(&[other])
    }

    fn index_surfaces<'a>(
        others: impl Iterator<Item = (usize, &'a Lexicon)>,
    ) -> Result<SurfaceTable<'a>, (usize, LexiconMergeError)> {
        let mut other_surfaces = SurfaceTable::new();
        for (index, other) in others {
            if other.is_empty() {
                continue;
            }
            for entry in other.entries() {
                check_reserved_entry(&entry).map_err(|e| (index, e))?;
                let mut conflict: Option<LexiconMergeError> = None;
                entry.for_each_surface(|surface| {
                    if conflict.is_some() {
                        return;
                    }
                    if let Some(existing) = other_surfaces.get(surface.as_ref()) {
                        if existing != &entry {
                            conflict = Some(LexiconMergeError {
                                surface: surface.into_owned(),
                                existing: existing.describe(),
                                incoming: entry.describe(),
                            });
                        }
                    } else {
                        other_surfaces.insert(surface, entry.clone());
                    }
                });
                if let Some(err) = conflict {
                    return Err((index, err));
                }
            }
        }
        Ok(other_surfaces)
    }

    // Standalone callers can supply an unvalidated base as well as deltas.
    // Keep the first conflicting chunk even when the surface is filtered out.
    pub(crate) fn validate_deltas(
        &self,
        deltas: &[(usize, Lexicon)],
    ) -> Result<(), (usize, LexiconMergeError)> {
        Self::index_surfaces(std::iter::once((0, self)).chain(deltas.iter().map(|(i, l)| (*i, l))))
            .map(drop)
    }

    /// Transactionally merge multiple incoming lexicons in a single validation pass
    /// over `self` (`R15-G7-P1-3`), skipping `HashSet` allocations for small incoming
    /// categories (`<= 8` items) and using borrowed `Cow<Pattern>` probes on `self`.
    pub fn merge_from_many(&mut self, others: &[&Lexicon]) -> Result<bool, LexiconMergeError> {
        if others.iter().all(|o| o.is_empty()) {
            return Ok(false);
        }
        let other_surfaces =
            Self::index_surfaces(others.iter().map(|l| (0, *l))).map_err(|(_, err)| err)?;
        for entry in self.entries() {
            let mut conflict: Option<LexiconMergeError> = None;
            entry.for_each_surface(|surface| {
                if conflict.is_some() {
                    return;
                }
                if let Some(incoming) = other_surfaces.get(surface.as_ref()) {
                    if &entry != incoming {
                        conflict = Some(LexiconMergeError {
                            surface: surface.into_owned(),
                            existing: entry.describe(),
                            incoming: incoming.describe(),
                        });
                    }
                }
            });
            if let Some(err) = conflict {
                return Err(err);
            }
        }
        drop(other_surfaces);

        let mut changed = false;
        let max_mixfix = others
            .iter()
            .map(|o| o.mixfix_table.len())
            .max()
            .unwrap_or(0);
        if max_mixfix > self.mixfix_table.len() {
            self.mixfix_table.resize_with(max_mixfix, BTreeMap::new);
        }
        for other in others {
            for (lvl, table) in other.mixfix_table.iter().enumerate() {
                for (pat, item) in table {
                    let exists_elsewhere = self
                        .mixfix_table
                        .iter()
                        .enumerate()
                        .any(|(i, t)| i != lvl && t.contains_key(pat));
                    if !exists_elsewhere && !self.mixfix_table[lvl].contains_key(pat) {
                        self.mixfix_table[lvl].insert(pat.clone(), item.clone());
                        changed = true;
                    }
                }
            }
        }
        let max_conn = others
            .iter()
            .map(|o| o.connectives.len())
            .max()
            .unwrap_or(0);
        if max_conn > self.connectives.len() {
            self.connectives.resize_with(max_conn, Vec::new);
        }
        for other in others {
            for (lvl, group) in other.connectives.iter().enumerate() {
                for conn in group {
                    if !self.connectives[lvl].contains(conn) {
                        self.connectives[lvl].push(conn.clone());
                        changed = true;
                    }
                }
            }
        }

        // Borrowed-key helper avoids cloning `Pattern`/`Token` keys on large merges.
        macro_rules! extend_dedup_ref {
            ($field:ident, |$x:ident| $key:expr) => {{
                let incoming_len: usize = others.iter().map(|o| o.$field.len()).sum();
                if incoming_len > 0 {
                    if incoming_len <= 8 || self.$field.len() <= 16 {
                        for item in others.iter().flat_map(|o| o.$field.iter()) {
                            let k = {
                                let $x = item;
                                $key
                            };
                            if !self.$field.iter().any(|existing| {
                                let $x = existing;
                                $key == k
                            }) {
                                self.$field.push(item.clone());
                                changed = true;
                            }
                        }
                    } else {
                        let mut seen: std::collections::HashSet<_> =
                            self.$field.iter().map(|$x| $key).collect();
                        let mut to_push = Vec::new();
                        for item in others.iter().flat_map(|o| o.$field.iter()) {
                            let k = {
                                let $x = item;
                                $key
                            };
                            if seen.insert(k) {
                                to_push.push(item.clone());
                            }
                        }
                        if !to_push.is_empty() {
                            self.$field.extend(to_push);
                            changed = true;
                        }
                    }
                }
            }};
        }
        extend_dedup_ref!(typed_constants, |tc| &tc.0);
        extend_dedup_ref!(bindings, |tc| &tc.0.command);
        extend_dedup_ref!(prefix_predicates, |p| &p.0);
        extend_dedup_ref!(struct_funs, |s| s);
        extend_dedup_ref!(relation_symbols, |r| (&r.token, r.parameter_arity));
        extend_dedup_ref!(verbs, |v| &v.sg);
        extend_dedup_ref!(adj_ls, |a| a);
        extend_dedup_ref!(adj_rs, |a| a);
        extend_dedup_ref!(nouns, |n| &n.pattern.sg);
        extend_dedup_ref!(struct_nouns, |sn| &sn.pattern.sg);
        extend_dedup_ref!(funs, |f| &f.pattern.sg);
        Ok(changed)
    }

    /// Return a strictly sound subset of `self` retaining every lexical entry whose
    /// required literal tokens all appear somewhere in `chunks` (`R15-G7-P1-5`).
    /// Because omitted entries require a token completely absent from `chunks`,
    /// the set of valid parse trees (including any ambiguities) is identical.
    pub fn filter_for_chunks(&self, chunks: &[Vec<crate::location::Located<Token>>]) -> Lexicon {
        use std::collections::HashSet;
        let mut commands: HashSet<&str> = HashSet::new();
        let mut symbols: HashSet<&str> = HashSet::new();
        let mut words: HashSet<&str> = HashSet::new();
        let mut ints: HashSet<u128> = HashSet::new();
        let mut math_var_chars_lower = [false; 26];
        let mut has_math_var_prime = false;

        for chunk in chunks {
            for lt in chunk {
                match &lt.value {
                    Token::Command(c) => {
                        commands.insert(c.as_str());
                    }
                    Token::Symbol(s) => {
                        symbols.insert(s.as_str());
                    }
                    Token::Word(w) => {
                        words.insert(w.as_str());
                    }
                    Token::Integer(n) => {
                        ints.insert(*n);
                    }
                    Token::Variable(v) => {
                        let mut chars = v.chars();
                        if let Some(first) = chars.next() {
                            if first.is_ascii_alphabetic() {
                                let idx = (first.to_ascii_lowercase() as u8 - b'a') as usize;
                                math_var_chars_lower[idx] = true;
                            }
                            if chars.any(|c| c == '\'') {
                                has_math_var_prime = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Parentheses and arrows can consume these declarations implicitly.
        // The filtered grammar must resolve exactly the same identities as the full one.
        commands.extend(["apply", "funs"]);
        let math_tok_present = |tok: &Token| -> bool {
            match tok {
                Token::Command(c) => commands.contains(c.as_str()),
                Token::Symbol(s) => symbols.contains(s.as_str()),
                Token::Integer(n) => ints.contains(n),
                Token::Word(w) => words.contains(w.as_str()),
                // Keep variables/delimiters unconditionally so case-folding and primes stay exact.
                _ => true,
            }
        };
        let prose_word_in_math = |w: &str| -> bool {
            let mut chars = w.chars().peekable();
            while let Some(ch) = chars.next() {
                if ch.is_ascii_alphabetic() {
                    let idx = (ch.to_ascii_lowercase() as u8 - b'a') as usize;
                    if !math_var_chars_lower[idx] {
                        return false;
                    }
                    while let Some(&'\'') = chars.peek() {
                        if !has_math_var_prime {
                            return false;
                        }
                        chars.next();
                    }
                } else if ch.is_ascii_digit() {
                    let mut digits = String::new();
                    digits.push(ch);
                    while let Some(&next) = chars.peek() {
                        if next.is_ascii_digit() {
                            digits.push(next);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    if let Ok(n) = digits.parse::<u128>() {
                        if !ints.contains(&n) {
                            return false;
                        }
                    } else if !symbols.contains(digits.as_str()) {
                        return false;
                    }
                } else {
                    let mut sym_run = String::new();
                    sym_run.push(ch);
                    while let Some(&next) = chars.peek() {
                        if !next.is_ascii_alphanumeric() && next != '\'' {
                            sym_run.push(next);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    if !symbols.contains(sym_run.as_str()) {
                        return false;
                    }
                }
            }
            true
        };
        let pattern_present = |pat: &Pattern, allow_math_prose: bool| -> bool {
            pat.0.iter().flatten().all(|tok| match tok {
                Token::Command(c) => commands.contains(c.as_str()),
                Token::Symbol(s) => symbols.contains(s.as_str()),
                Token::Integer(n) => ints.contains(n),
                Token::Word(w) => {
                    words.contains(w.as_str()) || (allow_math_prose && prose_word_in_math(w))
                }
                _ => true,
            })
        };

        let mut out = Lexicon {
            mixfix_table: self
                .mixfix_table
                .iter()
                .map(|lvl| {
                    lvl.iter()
                        .filter(|(pat, _)| pattern_present(pat, false))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect()
                })
                .collect(),
            bindings: self
                .bindings
                .iter()
                .filter(|(spec, _)| commands.contains(spec.command.as_str()))
                .cloned()
                .collect(),
            typed_constants: self
                .typed_constants
                .iter()
                .filter(|(tok, _, _)| math_tok_present(tok))
                .cloned()
                .collect(),
            prefix_predicates: self
                .prefix_predicates
                .iter()
                .filter(|(pp, _)| commands.contains(pp.command.as_str()))
                .cloned()
                .collect(),
            struct_funs: self
                .struct_funs
                .iter()
                .filter(|sf| commands.contains(sf.0.as_str()))
                .cloned()
                .collect(),
            connectives: self
                .connectives
                .iter()
                .map(|lvl| {
                    lvl.iter()
                        .filter(|c| match c {
                            ConnectiveSyntax::PrefixNegation(tok)
                            | ConnectiveSyntax::InfixConnective { token: tok, .. } => {
                                math_tok_present(tok)
                            }
                        })
                        .cloned()
                        .collect()
                })
                .collect(),
            relation_symbols: self
                .relation_symbols
                .iter()
                .filter(|r| math_tok_present(&r.token))
                .cloned()
                .collect(),
            verbs: self
                .verbs
                .iter()
                .filter(|v| pattern_present(&v.sg, false) || pattern_present(&v.pl, false))
                .cloned()
                .collect(),
            adj_ls: self
                .adj_ls
                .iter()
                .filter(|a| {
                    let pat = match &a.identity {
                        AdjectiveLexicalIdentity::User(p)
                        | AdjectiveLexicalIdentity::Intrinsic { pattern: p, .. } => p,
                    };
                    pattern_present(pat, false)
                })
                .cloned()
                .collect(),
            adj_rs: self
                .adj_rs
                .iter()
                .filter(|a| {
                    let pat = match &a.identity {
                        AdjectiveLexicalIdentity::User(p)
                        | AdjectiveLexicalIdentity::Intrinsic { pattern: p, .. } => p,
                    };
                    pattern_present(pat, false)
                })
                .cloned()
                .collect(),
            nouns: self
                .nouns
                .iter()
                .filter(|n| {
                    pattern_present(&n.pattern.sg, false) || pattern_present(&n.pattern.pl, false)
                })
                .cloned()
                .collect(),
            // `struct_nouns` can also appear inside math-mode reconstruction/reduct expressions
            // split into single-char variables via `push_math_prose_word`.
            struct_nouns: self
                .struct_nouns
                .iter()
                .filter(|sn| {
                    pattern_present(&sn.pattern.sg, true) || pattern_present(&sn.pattern.pl, true)
                })
                .cloned()
                .collect(),
            funs: self
                .funs
                .iter()
                .filter(|f| {
                    pattern_present(&f.pattern.sg, false) || pattern_present(&f.pattern.pl, false)
                })
                .cloned()
                .collect(),
        };
        // Keep `mixfix_table` and `connectives` lengths matching `self` so level indices stay uniform.
        if out.mixfix_table.len() < self.mixfix_table.len() {
            out.mixfix_table
                .resize_with(self.mixfix_table.len(), BTreeMap::new);
        }
        out
    }
}

/// Closed set of 68 English prepositions from `Felix.Syntax.Lexicon.prepositions`.
pub fn is_preposition(word: &str) -> bool {
    matches!(
        word,
        "about"
            | "above"
            | "across"
            | "after"
            | "against"
            | "along"
            | "alongside"
            | "amid"
            | "amidst"
            | "among"
            | "around"
            | "as"
            | "at"
            | "atop"
            | "before"
            | "behind"
            | "below"
            | "beneath"
            | "beside"
            | "besides"
            | "between"
            | "beyond"
            | "but"
            | "by"
            | "except"
            | "for"
            | "from"
            | "in"
            | "inside"
            | "into"
            | "like"
            | "modulo"
            | "mod"
            | "near"
            | "next"
            | "of"
            | "off"
            | "on"
            | "onto"
            | "opposite"
            | "out"
            | "over"
            | "past"
            | "per"
            | "sans"
            | "till"
            | "to"
            | "under"
            | "underneath"
            | "unlike"
            | "unto"
            | "up"
            | "upon"
            | "versus"
            | "via"
            | "with"
            | "within"
            | "without"
    )
}

/// Exact port of `Felix.Syntax.Lexicon.splitOnVariableSlot`.
/// Splits a noun phrase pattern at the earliest preposition or non-hyphenated
/// argument hole (`None`), or at the end if neither exists.
pub fn split_on_variable_slot(pat: &[Option<Token>]) -> (&[Option<Token>], &[Option<Token>]) {
    let mut split_idx: Option<usize> = None;
    for (i, part) in pat.iter().enumerate() {
        let is_prep = matches!(part, Some(Token::Word(w)) if is_preposition(w));
        let is_nonhyphenated_slot = part.is_none()
            && !matches!(
                pat.get(i + 1),
                Some(Some(Token::Word(w))) if w.starts_with('-')
            );
        if is_prep || is_nonhyphenated_slot {
            split_idx = Some(i);
            break;
        }
    }
    match split_idx {
        Some(idx) => pat.split_at(idx),
        None => (pat, &[]),
    }
}

/// Exact port of `Felix.Syntax.Adapt.isAdjR`:
/// Right adjective iff the phrase contains a preposition or a hole (`None`).
pub fn is_adj_r(pat: &[Option<Token>]) -> bool {
    pat.iter().any(|p| match p {
        None => true,
        Some(Token::Word(w)) => is_preposition(w),
        _ => false,
    })
}

/// Exact port of `Felix.Syntax.Adapt.guessNounPlural`:
/// Finds the last `Word` token before the first preposition; `"datum"` -> `"data"`,
/// otherwise appends `'s'`.
pub fn guess_noun_plural(pat: &[Option<Token>]) -> Pattern {
    let mut out = pat.to_vec();
    let prep_pos = pat
        .iter()
        .position(|p| matches!(p, Some(Token::Word(w)) if is_preposition(w)))
        .unwrap_or(pat.len());
    if let Some(last_word_idx) = (0..prep_pos)
        .rev()
        .find(|&i| matches!(pat[i], Some(Token::Word(_))))
    {
        if let Some(Token::Word(w)) = &out[last_word_idx] {
            let plural = if w == "datum" {
                "data".to_string()
            } else {
                format!("{w}s")
            };
            out[last_word_idx] = Some(Token::Word(plural));
        }
    }
    Pattern::from_holey(out)
}

/// Exact port of `Felix.Syntax.VerbSurface.inferBaseWord`.
pub fn infer_verb_base_word(w: &str) -> String {
    if w == "has" {
        return "have".to_string();
    }
    if let Some(stem) = w.strip_suffix("ies") {
        if let Some(last) = stem.chars().last() {
            if "bcdfghjklmnpqrstvwxyz".contains(last) {
                return format!("{stem}y");
            }
        }
    }
    for suffix in ["sses", "shes", "ches", "xes", "zes", "oes"] {
        if w.ends_with(suffix) {
            return w[..w.len() - 2].to_string();
        }
    }
    if let Some(stem) = w.strip_suffix('s') {
        return stem.to_string();
    }
    w.to_string()
}

/// Exact port of `Felix.Syntax.VerbSurface.deriveVerbSurfaces`.
pub fn derive_verb_surfaces(
    explicit_base: Option<&str>,
    singular: &[Option<Token>],
) -> Option<(Pattern, Pattern)> {
    let first_word = match singular.first() {
        Some(Some(Token::Word(w))) if !w.is_empty() => w.as_str(),
        _ => return None,
    };
    let base_word = match explicit_base {
        Some("") => return None,
        Some(b) => b.to_string(),
        None => infer_verb_base_word(first_word),
    };
    if base_word.is_empty() {
        return None;
    }
    let mut base = singular.to_vec();
    base[0] = Some(Token::Word(base_word));
    Some((
        Pattern::from_holey(singular.to_vec()),
        Pattern::from_holey(base),
    ))
}
