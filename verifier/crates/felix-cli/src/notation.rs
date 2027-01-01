//! Shared declaration-head vocabulary. Derive it from syntax, never from a
//! user-supplied selector or from the rendered words in a statement.
mod lint;
pub(crate) use lint::{lint, Annotation};

use felix_syntax::abstract_ast::*;
use felix_syntax::{render_variable_text, Location, Token};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MathHintKind {
    Const,
    Operator,
    StructOp,
    Relation,
    Predicate,
}

impl MathHintKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Const => "const",
            Self::Operator => "operator",
            Self::StructOp => "structop",
            Self::Relation => "relation",
            Self::Predicate => "predicate",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PhraseKind {
    Adj,
    Verb,
    Noun,
}

impl PhraseKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Adj => "adj",
            Self::Verb => "verb",
            Self::Noun => "noun",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HeadKind {
    Math(MathHintKind),
    Prose(PhraseKind),
}

impl HeadKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Math(k) => k.name(),
            Self::Prose(k) => k.name(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Head {
    pub kind: HeadKind,
    pub marker: String,
    /// A null entry is a real slot without a named formal (e.g. a binder).
    pub params: Vec<Option<String>>,
    pub location: Location,
}

fn param(v: &VarSymbol) -> Option<String> {
    Some(render_variable_text(&v.name_key()))
}

fn expr_param(e: &Expr) -> Option<String> {
    match e {
        Expr::Var(v) => param(v),
        _ => None,
    }
}

fn params(vars: &[VarSymbol]) -> Vec<Option<String>> {
    vars.iter().map(param).collect()
}

fn adjective_marker<'a>(adj: &'a Adj<VarSymbol>, marker: &'a Marker) -> &'a Marker {
    match &adj.item.identity {
        AdjectiveLexicalIdentity::Intrinsic { marker, .. } => marker,
        AdjectiveLexicalIdentity::User(_) => marker,
    }
}

/// A bare datatype annotation has always named the carrier. Explicit
/// selectors can address any constructor, including a nullary one.
pub(crate) fn render_targets<'h>(
    block: Option<&Block>,
    heads: &'h [Head],
    tail: &str,
) -> &'h [Head] {
    if matches!(block, Some(Block::Datatype { .. })) && !tail.starts_with('[') {
        &heads[..heads.len().min(1)]
    } else {
        heads
    }
}

pub(crate) fn heads(block: &Block) -> Vec<Head> {
    use HeadKind::{Math, Prose};
    use MathHintKind::*;
    use PhraseKind::*;
    let location = block.location();
    let head = |kind, marker: &str, params, loc: &Location| Head {
        kind,
        marker: marker.to_owned(),
        params,
        location: loc.clone(),
    };
    let op = |p: &SymbolPattern| {
        head(
            Math(Operator),
            &p.symbol.marker.0,
            params(&p.vars),
            location,
        )
    };
    let constant = |token: &Token| head(Math(Const), &format_math_token(token), vec![], location);
    let prose = |kind, marker: &Marker, subject: &VarSymbol, args: &[VarSymbol], loc: &Location| {
        let vars = std::iter::once(subject).chain(args).map(param).collect();
        head(Prose(kind), &marker.0, vars, loc)
    };
    let one = match block {
        Block::Defn { defn, marker, .. } | Block::Abbreviation { defn, marker, .. } => match defn {
            Defn::Predicate { head: h, .. } => match h {
                DefnHead::Adj(v, a) => {
                    prose(Adj, adjective_marker(a, marker), v, &a.args, &a.location)
                }
                DefnHead::Verb(v, a) => prose(Verb, &a.item.marker, v, &a.args, &a.location),
                DefnHead::Noun(v, a) => prose(Noun, &a.item.marker, v, &a.args, &a.location),
                DefnHead::SymbolicPredicate(_, m, vars) => {
                    head(Math(Predicate), &m.0, params(vars), location)
                }
                // Infix operands are rendered independently of the relation.
                DefnHead::Rel(_, r, vars, _) => {
                    head(Math(Relation), &r.marker.0, params(vars), location)
                }
            },
            Defn::Fun { head: h, .. } => head(
                Prose(Noun),
                &h.phrase.marker.0,
                params(&h.args),
                &h.location,
            ),
            Defn::Op { head, .. } => op(head),
            Defn::TypedConstant { token, binding, .. } => match binding {
                Some(b) => head(Math(Operator), &b.marker.0, vec![None; b.arity], location),
                None => constant(token),
            },
        },
        Block::Signature {
            signature, marker, ..
        } => match &signature.head {
            SignatureHead::TypedConstant { token, .. } => constant(token),
            SignatureHead::Adj(v, a) => {
                prose(Adj, adjective_marker(a, marker), v, &a.args, &a.location)
            }
            SignatureHead::Symbolic(p, _) => op(p),
        },
        Block::Struct { struct_decl, .. } => {
            return struct_decl
                .fields
                .iter()
                .map(|field| {
                    head(
                        Math(StructOp),
                        &field.symbol.0,
                        field.owner.iter().map(expr_param).collect(),
                        &field.location,
                    )
                })
                .collect()
        }
        Block::Construction { construction, .. } => op(&construction.head),
        Block::Instance { instance, .. } => constant(&instance.token),
        Block::Inductive { inductive, .. } => op(&inductive.head),
        Block::Datatype { datatype, .. } => {
            return std::iter::once(&datatype.head)
                .chain(datatype.clauses.iter().map(|cl| &cl.element))
                .filter_map(|expr| match expr {
                    Expr::Op(loc, item, args) => Some(head(
                        Math(Operator),
                        &item.marker.0,
                        args.iter().map(expr_param).collect(),
                        loc,
                    )),
                    Expr::TypedConstant(_, token, _) => Some(constant(token)),
                    _ => None,
                })
                .collect()
        }
        Block::RecursiveDefinition { recursive, .. } => match &recursive.head {
            RecursiveHead::Function(p) => op(p),
            RecursiveHead::Predicate(_, m, vars) => {
                head(Math(Predicate), &m.0, params(vars), location)
            }
        },
        Block::Proof { .. } | Block::Claim { .. } | Block::Axiom { .. } => return vec![],
    };
    vec![one]
}

pub(crate) fn format_math_token(tok: &Token) -> String {
    match tok {
        Token::Command(c) => match c.as_str() {
            "in" => "∈".to_string(),
            "notin" => "∉".to_string(),
            "ni" => "∋".to_string(),
            "subseteq" => "⊆".to_string(),
            "subset" => "⊂".to_string(),
            "supseteq" => "⊇".to_string(),
            "supset" => "⊃".to_string(),
            "union" | "cup" => "∪".to_string(),
            "inter" | "cap" => "∩".to_string(),
            "unions" | "bigcup" => "⋃".to_string(),
            "inters" | "bigcap" => "⋂".to_string(),
            "setminus" => "∖".to_string(),
            "times" => "×".to_string(),
            "circ" => "∘".to_string(),
            "mul" | "cdot" => "·".to_string(),
            "emptyset" => "∅".to_string(),
            "pow" => "𝒫".to_string(),
            "leq" | "le" => "≤".to_string(),
            "geq" | "ge" => "≥".to_string(),
            "neq" | "ne" => "≠".to_string(),
            "equiv" => "≡".to_string(),
            "approx" => "≈".to_string(),
            "sim" => "∼".to_string(),
            "to" | "rightarrow" => "→".to_string(),
            "mapsto" => "↦".to_string(),
            "naturals" => "ℕ".to_string(),
            "integers" => "ℤ".to_string(),
            "rationals" => "ℚ".to_string(),
            "reals" => "ℝ".to_string(),
            other => other.to_string(),
        },
        Token::Symbol(s) => s.clone(),
        Token::Word(w) => w.clone(),
        Token::Variable(v) => felix_syntax::render_variable_text(v),
        Token::Integer(n) => n.to_string(),
        other => other.to_display_text(),
    }
}
