//! Surface tokens and variable rendering (`Felix.Syntax.Token`).

use std::fmt;

use crate::location::Located;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Token {
    Word(String),
    Variable(String),
    Symbol(String),
    Integer(u128),
    Command(String),
    NamedItem(String),
    CaseHeading(String),
    CommandReference(String, Vec<String>),
    Label(String),
    Ref(Vec<String>),
    BeginEnv(String),
    EndEnv(String),
    ParenL,
    ParenR,
    BracketL,
    BracketR,
    VisibleBraceL,
    VisibleBraceR,
    InvisibleBraceL,
    InvisibleBraceR,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TokStream {
    pub raw_input: String,
    pub chunks: Vec<Vec<Located<Token>>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum VariableSuffix {
    Subscript(String),
    Ticks(usize),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct VariableDisplay {
    pub base_text: String,
    pub suffix: Option<VariableSuffix>,
}

pub const GREEK_VARIABLES: [(&str, &str); 34] = [
    ("alpha", "α"),
    ("beta", "β"),
    ("gamma", "γ"),
    ("delta", "δ"),
    ("epsilon", "ε"),
    ("zeta", "ζ"),
    ("eta", "η"),
    ("theta", "θ"),
    ("iota", "ι"),
    ("kappa", "κ"),
    ("lambda", "λ"),
    ("mu", "μ"),
    ("nu", "ν"),
    ("xi", "ξ"),
    ("pi", "π"),
    ("rho", "ρ"),
    ("sigma", "σ"),
    ("tau", "τ"),
    ("upsilon", "υ"),
    ("phi", "φ"),
    ("chi", "χ"),
    ("psi", "ψ"),
    ("omega", "ω"),
    ("Gamma", "Γ"),
    ("Delta", "Δ"),
    ("Theta", "Θ"),
    ("Lambda", "Λ"),
    ("Xi", "Ξ"),
    ("Pi", "Π"),
    ("Sigma", "Σ"),
    ("Upsilon", "Υ"),
    ("Phi", "Φ"),
    ("Psi", "Ψ"),
    ("Omega", "Ω"),
];

pub fn canonical_variable_control_word(spelling: &str) -> Option<&'static str> {
    GREEK_VARIABLES
        .iter()
        .find(|(prefix, _)| *prefix == spelling)
        .map(|(prefix, _)| *prefix)
}

/// Encode a scanned variable's `(base, optional subscript, trailing primes)`
/// injectively so distinct surface variables (such as `$a_{lpha}$` vs `$\alpha$`,
/// `$b_{bR}$` vs `$\mathbb{R}$`, or `$x_{1'}$` vs `$x_1'$`) never collapse onto
/// the same internal identifier.
pub fn encode_variable_token(base: &str, subscript: Option<&str>, primes: usize) -> String {
    let mut out = String::with_capacity(base.len() + subscript.map_or(0, |s| s.len() + 3) + primes);
    out.push_str(base);
    if let Some(sub) = subscript {
        out.push_str("_{");
        out.push_str(sub);
        out.push('}');
    }
    for _ in 0..primes {
        out.push('\'');
    }
    out
}

fn render_variable_base(base: &str) -> String {
    for (prefix, rendered) in &GREEK_VARIABLES {
        if *prefix == base {
            return (*rendered).to_string();
        }
    }
    base.to_string()
}

/// Split an encoded variable string into `(rendered_base, subscript, trailing_primes)`
/// when it uses the explicit boundary format (`_{...}` and/or trailing `'`).
fn split_structured_variable(raw: &str) -> Option<(String, Option<&str>, usize)> {
    let trimmed = raw.trim_end_matches('\'');
    let primes = raw.len() - trimmed.len();
    if let Some(open) = trimmed.find("_{") {
        if trimmed.ends_with('}') {
            let base = &trimmed[..open];
            let sub = &trimmed[open + 2..trimmed.len() - 1];
            return Some((render_variable_base(base), Some(sub), primes));
        }
    }
    if primes > 0 {
        return Some((render_variable_base(trimmed), None, primes));
    }
    None
}

fn split_variable_base(raw: &str) -> Option<(String, &str)> {
    if let Some(rest) = raw.strip_prefix("bb") {
        let mut chars = rest.chars();
        if let Some(upper) = chars.next() {
            if upper.is_ascii_uppercase() {
                return Some((format!("bb{upper}"), chars.as_str()));
            }
        }
    }
    for (prefix, rendered) in &GREEK_VARIABLES {
        if let Some(rest) = raw.strip_prefix(prefix) {
            return Some(((*rendered).to_string(), rest));
        }
    }
    let mut chars = raw.chars();
    let first = chars.next()?;
    Some((first.to_string(), chars.as_str()))
}

pub fn display_variable(raw: &str) -> VariableDisplay {
    if let Some((base_text, sub, primes)) = split_structured_variable(raw) {
        let suffix = match (sub, primes) {
            (Some(s), 0) => Some(VariableSuffix::Subscript(s.to_string())),
            (Some(s), n) => Some(VariableSuffix::Subscript(format!("{s}{}", "'".repeat(n)))),
            (None, 0) => None,
            (None, n) => Some(VariableSuffix::Ticks(n)),
        };
        return VariableDisplay { base_text, suffix };
    }
    match split_variable_base(raw) {
        None => VariableDisplay {
            base_text: raw.to_string(),
            suffix: None,
        },
        Some((base_text, suffix_text)) => {
            let suffix = if suffix_text.is_empty() {
                None
            } else if suffix_text.chars().all(|c| c == '_') {
                Some(VariableSuffix::Ticks(suffix_text.len()))
            } else {
                Some(VariableSuffix::Subscript(suffix_text.replace('_', "'")))
            };
            VariableDisplay { base_text, suffix }
        }
    }
}

pub fn render_variable_text(raw: &str) -> String {
    if let Some((base_text, sub, primes)) = split_structured_variable(raw) {
        let mut out = base_text;
        if let Some(s) = sub {
            if s.chars().count() == 1 {
                out.push('_');
                out.push_str(s);
            } else {
                out.push_str("_{");
                out.push_str(s);
                out.push('}');
            }
        }
        for _ in 0..primes {
            out.push('\'');
        }
        return out;
    }
    let disp = display_variable(raw);
    match disp.suffix {
        None => disp.base_text,
        Some(VariableSuffix::Ticks(n)) => format!("{}{}", disp.base_text, "'".repeat(n)),
        Some(VariableSuffix::Subscript(sub)) => {
            if sub.chars().count() == 1 {
                format!("{}_{sub}", disp.base_text)
            } else {
                format!("{}_{{{sub}}}", disp.base_text)
            }
        }
    }
}

impl Token {
    pub fn to_display_text(&self) -> String {
        match self {
            Token::Word(w) => w.clone(),
            Token::Variable(v) => render_variable_text(v),
            Token::Symbol(s) => s.clone(),
            Token::Integer(n) => n.to_string(),
            Token::Command(c) => format!("\\{c}"),
            Token::NamedItem(name) => format!("\\item[{name}]"),
            Token::CaseHeading(_) => "\\caseOf".to_string(),
            Token::CommandReference(cmd, markers) => {
                format!("\\{cmd}{{{}}}", markers.join(", "))
            }
            Token::Label(m) => format!("\\label{{{m}}}"),
            Token::Ref(ms) => format!("\\ref{{{}}}", ms.join(", ")),
            Token::BeginEnv(env) if env == "math" => "$".to_string(),
            Token::EndEnv(env) if env == "math" => "$".to_string(),
            Token::BeginEnv(env) => format!("\\begin{{{env}}}"),
            Token::EndEnv(env) => format!("\\end{{{env}}}"),
            Token::ParenL => "(".to_string(),
            Token::ParenR => ")".to_string(),
            Token::BracketL => "[".to_string(),
            Token::BracketR => "]".to_string(),
            Token::VisibleBraceL => "\\{".to_string(),
            Token::VisibleBraceR => "\\}".to_string(),
            Token::InvisibleBraceL => "{".to_string(),
            Token::InvisibleBraceR => "}".to_string(),
        }
    }
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_display_text())
    }
}
