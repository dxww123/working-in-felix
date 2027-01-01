use super::*;

pub(super) fn claim_kind_label(kind: ClaimKind) -> &'static str {
    match kind {
        ClaimKind::Proposition => "Proposition",
        ClaimKind::Theorem => "Theorem",
        ClaimKind::Lemma => "Lemma",
        ClaimKind::Corollary => "Corollary",
        ClaimKind::Composition => "Composition",
        ClaimKind::PlainClaim => "Claim",
        ClaimKind::Classification => "Classification",
    }
}

pub(super) fn adj_pattern(item: &AdjectiveLexicalItem) -> &Pattern {
    match &item.identity {
        AdjectiveLexicalIdentity::User(p)
        | AdjectiveLexicalIdentity::Intrinsic { pattern: p, .. } => p,
    }
}

pub(super) fn connective_sym(c: Connective) -> &'static str {
    match c {
        Connective::Conjunction => "∧",
        Connective::Disjunction => "∨",
        Connective::Implication => "⇒",
        Connective::Equivalence => "⇔",
        Connective::ExclusiveOr => "⊕",
        Connective::NegatedDisjunction => "↓",
    }
}

pub(super) fn connective_word(c: Connective) -> &'static str {
    match c {
        Connective::Conjunction => "and",
        Connective::Disjunction => "or",
        Connective::Implication => "implies",
        Connective::Equivalence => "iff",
        Connective::ExclusiveOr => "xor",
        Connective::NegatedDisjunction => "nor",
    }
}

pub(super) fn connective_builtin(c: Connective) -> &'static str {
    match c {
        Connective::Conjunction => "builtin#and",
        Connective::Disjunction => "builtin#or",
        Connective::Implication => "builtin#implies",
        Connective::Equivalence => "builtin#iff",
        Connective::ExclusiveOr => "builtin#xor",
        Connective::NegatedDisjunction => "builtin#nor",
    }
}

pub(super) fn quantifier_sym(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "∀",
        Quantifier::Existentially => "∃",
        Quantifier::Nonexistentially => "∄",
    }
}

pub(super) fn quantifier_word(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "every",
        Quantifier::Existentially => "some",
        Quantifier::Nonexistentially => "no",
    }
}

pub(super) fn quantifier_prefix(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "for every",
        Quantifier::Existentially => "there exists",
        Quantifier::Nonexistentially => "there exists no",
    }
}

pub(super) fn quantifier_builtin(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "builtin#forall",
        Quantifier::Existentially => "builtin#exists",
        Quantifier::Nonexistentially => "builtin#nexists",
    }
}

pub(super) fn quantifier_var_role(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "Bound variable (∀)",
        Quantifier::Existentially => "Bound variable (∃)",
        Quantifier::Nonexistentially => "Bound variable (∄)",
    }
}

pub(super) fn quantifier_sep(q: Quantifier) -> &'static str {
    match q {
        Quantifier::Universally => "we have",
        Quantifier::Existentially | Quantifier::Nonexistentially => "such that",
    }
}

pub(super) fn wrap_if_connected(f: &Formula, inner: Vec<DocNode>) -> Vec<DocNode> {
    if matches!(
        f,
        Formula::Connected(_, _, _, _)
            | Formula::Quantified(_, _, _, _, _)
            | Formula::TypedQuantified(_, _, _, _, _)
    ) {
        vec![DocNode::Fence {
            left: "(".to_string(),
            right: ")".to_string(),
            target: None,
            children: inner,
        }]
    } else {
        inner
    }
}

pub(super) fn format_prose_token(tok: &Token) -> String {
    match tok {
        Token::InvisibleBraceL | Token::InvisibleBraceR => String::new(),
        Token::Command(c) => format_math_token(&Token::Command(c.clone())),
        Token::Word(w) => w.clone(),
        Token::Symbol(s) => s.clone(),
        Token::Variable(v) => felix_syntax::render_variable_text(v),
        Token::Integer(n) => n.to_string(),
        Token::ParenL => "(".to_string(),
        Token::ParenR => ")".to_string(),
        Token::BracketL => "[".to_string(),
        Token::BracketR => "]".to_string(),
        other => other.to_display_text(),
    }
}

pub(super) fn format_pattern_fallback(pat: &Pattern) -> String {
    let mut parts = Vec::new();
    for tok in pat.0.iter().flatten() {
        if matches!(tok, Token::InvisibleBraceL | Token::InvisibleBraceR) {
            continue;
        }
        let s = format_math_token(tok);
        if !s.is_empty() {
            parts.push(s);
        }
    }
    if parts.is_empty() {
        "op".to_string()
    } else {
        parts.join(" ")
    }
}

pub(super) fn starts_with_punct(s: &str) -> bool {
    matches!(
        s.chars().next(),
        Some(',' | '.' | ';' | ':' | ')' | ']' | '-' | '!' | '?')
    )
}

pub(super) fn join_prose_words(words: &[String]) -> String {
    let mut out = String::new();
    for w in words {
        if w.is_empty() {
            continue;
        }
        if !out.is_empty() && !out.ends_with(['(', '[', '-']) && !starts_with_punct(w) {
            out.push(' ');
        }
        out.push_str(w);
    }
    out
}

pub(super) fn first_text_char(nodes: &[DocNode]) -> Option<char> {
    for n in nodes {
        match n {
            DocNode::Txt(s)
            | DocNode::Kw { text: s, .. }
            | DocNode::MathHint { fallback: s, .. } => {
                if let Some(ch) = s.trim_start().chars().next() {
                    return Some(ch);
                }
            }
            DocNode::Phrase { children, .. }
            | DocNode::Ref { children, .. }
            | DocNode::Grp(children)
            | DocNode::Math(children) => {
                if let Some(ch) = first_text_char(children) {
                    return Some(ch);
                }
            }
            DocNode::Var { base, .. } => {
                if let Some(ch) = base.chars().next() {
                    return Some(ch);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn article_for_nodes(nodes: &[DocNode]) -> &'static str {
    match first_text_char(nodes).map(|c| c.to_ascii_lowercase()) {
        Some('a' | 'e' | 'i' | 'o' | 'u') => "an",
        _ => "a",
    }
}
