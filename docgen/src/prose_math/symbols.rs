//! Display vocabulary for prose. Commands are complete names without the backslash.

pub(super) fn symbol(name: &str) -> Option<char> {
    Some(match name {
        // Greek letters. Base forms agree with Felix's variable spelling.
        "alpha" => 'α',
        "beta" => 'β',
        "gamma" => 'γ',
        "delta" => 'δ',
        "epsilon" => 'ε',
        "varepsilon" => 'ϵ',
        "zeta" => 'ζ',
        "eta" => 'η',
        "theta" => 'θ',
        "vartheta" => 'ϑ',
        "iota" => 'ι',
        "kappa" => 'κ',
        "varkappa" => 'ϰ',
        "lambda" => 'λ',
        "mu" => 'μ',
        "nu" => 'ν',
        "xi" => 'ξ',
        "omicron" => 'ο',
        "pi" => 'π',
        "varpi" => 'ϖ',
        "rho" => 'ρ',
        "varrho" => 'ϱ',
        "sigma" => 'σ',
        "varsigma" => 'ς',
        "tau" => 'τ',
        "upsilon" => 'υ',
        "phi" => 'φ',
        "varphi" => 'ϕ',
        "chi" => 'χ',
        "psi" => 'ψ',
        "omega" => 'ω',
        "Alpha" => 'Α',
        "Beta" => 'Β',
        "Gamma" => 'Γ',
        "Delta" => 'Δ',
        "Epsilon" => 'Ε',
        "Zeta" => 'Ζ',
        "Eta" => 'Η',
        "Theta" => 'Θ',
        "Iota" => 'Ι',
        "Kappa" => 'Κ',
        "Lambda" => 'Λ',
        "Mu" => 'Μ',
        "Nu" => 'Ν',
        "Xi" => 'Ξ',
        "Omicron" => 'Ο',
        "Pi" => 'Π',
        "Rho" => 'Ρ',
        "Sigma" => 'Σ',
        "Tau" => 'Τ',
        "Upsilon" => 'Υ',
        "Phi" => 'Φ',
        "Chi" => 'Χ',
        "Psi" => 'Ψ',
        "Omega" => 'Ω',

        // Letters and constants.
        "ell" => 'ℓ',
        "hbar" | "hslash" => 'ℏ',
        "imath" => 'ı',
        "jmath" => 'ȷ',
        "wp" => '℘',
        "Re" => 'ℜ',
        "Im" => 'ℑ',
        "aleph" => 'ℵ',
        "beth" => 'ℶ',
        "gimel" => 'ℷ',
        "daleth" => 'ℸ',
        "infty" => '∞',

        // Arithmetic, calculus and large operators.
        "pm" => '±',
        "mp" => '∓',
        "cdot" => '·',
        "times" => '×',
        "div" => '÷',
        "circ" => '∘',
        "bullet" => '∙',
        "ast" => '∗',
        "star" => '⋆',
        "oplus" => '⊕',
        "ominus" => '⊖',
        "otimes" => '⊗',
        "oslash" => '⊘',
        "odot" => '⊙',
        "diamond" => '⋄',
        "amalg" => '⨿',
        "partial" => '∂',
        "flat" => '♭',
        "sharp" => '♯',
        "nabla" => '∇',
        "int" => '∫',
        "iint" => '∬',
        "iiint" => '∭',
        "iiiint" => '⨌',
        "oint" => '∮',
        "oiint" => '∯',
        "oiiint" => '∰',
        "sum" => '∑',
        "prod" => '∏',
        "coprod" => '∐',
        "bigoplus" => '⨁',
        "bigotimes" => '⨂',
        "bigodot" => '⨀',
        "bigwedge" => '⋀',
        "bigvee" => '⋁',

        // Order and other relations.
        "lt" => '<',
        "gt" => '>',
        "le" | "leq" => '≤',
        "ge" | "geq" => '≥',
        "leqslant" => '⩽',
        "geqslant" => '⩾',
        "nless" => '≮',
        "ngtr" => '≯',
        "nleq" => '≰',
        "ngeq" => '≱',
        "ll" => '≪',
        "gg" => '≫',
        "lesssim" => '≲',
        "gtrsim" => '≳',
        "prec" => '≺',
        "succ" => '≻',
        "preceq" => '⪯',
        "succeq" => '⪰',
        "trianglelefteq" | "unlhd" => '⊴',
        "trianglerighteq" | "unrhd" => '⊵',
        "ne" | "neq" => '≠',
        "equiv" => '≡',
        "nequiv" => '≢',
        "approx" => '≈',
        "sim" => '∼',
        "nsim" => '≁',
        "simeq" => '≃',
        "cong" => '≅',
        "asymp" => '≍',
        "propto" => '∝',
        "doteq" => '≐',
        "coloneqq" | "coloneq" => '≔',
        "eqqcolon" => '≕',
        "perp" | "bot" => '⊥',
        "top" => '⊤',
        "parallel" => '∥',
        "nparallel" => '∦',
        "mid" => '∣',
        "nmid" => '∤',
        "angle" => '∠',
        "triangle" => '△',

        // Sets and logic.
        "emptyset" | "varnothing" => '∅',
        "in" => '∈',
        "notin" => '∉',
        "ni" | "owns" => '∋',
        "notni" => '∌',
        "subset" => '⊂',
        "supset" => '⊃',
        "subseteq" => '⊆',
        "supseteq" => '⊇',
        "subsetneq" => '⊊',
        "supsetneq" => '⊋',
        "nsubseteq" => '⊈',
        "nsupseteq" => '⊉',
        "sqsubset" => '⊏',
        "sqsupset" => '⊐',
        "sqsubseteq" => '⊑',
        "sqsupseteq" => '⊒',
        "setminus" | "smallsetminus" => '∖',
        "complement" => '∁',
        "cup" => '∪',
        "cap" => '∩',
        "bigcup" => '⋃',
        "bigcap" => '⋂',
        "uplus" => '⊎',
        "biguplus" => '⨄',
        "sqcup" => '⊔',
        "sqcap" => '⊓',
        "bigsqcup" => '⨆',
        "forall" => '∀',
        "exists" => '∃',
        "nexists" => '∄',
        "neg" | "lnot" => '¬',
        "land" | "wedge" => '∧',
        "lor" | "vee" => '∨',
        "vdash" => '⊢',
        "dashv" => '⊣',
        "models" => '⊨',
        "therefore" => '∴',
        "because" => '∵',

        // Arrows.
        "to" | "rightarrow" => '→',
        "gets" | "leftarrow" => '←',
        "leftrightarrow" => '↔',
        "Rightarrow" | "implies" => '⇒',
        "Leftarrow" | "impliedby" => '⇐',
        "Leftrightarrow" | "iff" => '⇔',
        "longrightarrow" => '⟶',
        "longleftarrow" => '⟵',
        "longleftrightarrow" => '⟷',
        "Longrightarrow" => '⟹',
        "Longleftarrow" => '⟸',
        "Longleftrightarrow" => '⟺',
        "mapsto" => '↦',
        "longmapsto" => '⟼',
        "hookrightarrow" => '↪',
        "hookleftarrow" => '↩',
        "twoheadrightarrow" => '↠',
        "rightharpoonup" => '⇀',
        "rightharpoondown" => '⇁',
        "rightleftharpoons" => '⇌',
        "uparrow" => '↑',
        "downarrow" => '↓',
        "updownarrow" => '↕',
        "Uparrow" => '⇑',
        "Downarrow" => '⇓',
        "Updownarrow" => '⇕',
        "nearrow" => '↗',
        "searrow" => '↘',
        "swarrow" => '↙',
        "nwarrow" => '↖',

        // Delimiters and punctuation.
        "lparen" => '(',
        "rparen" => ')',
        "lbrack" => '[',
        "rbrack" => ']',
        "{" | "lbrace" => '{',
        "}" | "rbrace" => '}',
        "langle" => '⟨',
        "rangle" => '⟩',
        "lfloor" => '⌊',
        "rfloor" => '⌋',
        "lceil" => '⌈',
        "rceil" => '⌉',
        "vert" | "lvert" | "rvert" => '|',
        "|" | "Vert" | "lVert" | "rVert" => '‖',
        "backslash" => '\\',
        "colon" => ':',
        "dots" | "ldots" | "dotsc" => '…',
        "cdots" | "dotsb" | "dotsm" => '⋯',
        "vdots" => '⋮',
        "ddots" => '⋱',
        _ => return None,
    })
}

pub(super) fn is_function(name: &str) -> bool {
    #[rustfmt::skip]
    const NAMES: &[&str] = &[
        "sin", "cos", "tan", "cot", "sec", "csc", "arcsin", "arccos", "arctan", "arccot",
        "sinh", "cosh", "tanh", "coth", "sech", "csch", "arsinh", "arcosh", "artanh",
        "exp", "log", "ln", "lg", "arg", "lim", "limsup", "liminf", "max", "min", "sup", "inf",
        "gcd", "mod", "bmod", "det", "dim", "ker", "deg", "hom",
    ];
    NAMES.contains(&name)
}

/// Decode a Unicode script character. The flag is true for a superscript.
pub(super) fn script(c: char) -> Option<(bool, char)> {
    if c.is_ascii() {
        return None;
    }
    const SCRIPTS: &[(bool, &str, &str)] = &[
        (true, "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾", "0123456789+−=()"),
        (false, "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎", "0123456789+−=()"),
        (
            true,
            "ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻ",
            "abcdefghijklmnopqrstuvwxyz",
        ),
        (true, "ᴬᴮꟲᴰᴱꟳᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾꟴᴿᵀᵁⱽᵂ", "ABCDEFGHIJKLMNOPQRTUVW"),
        (false, "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ", "aehijklmnoprstuvx"),
        (true, "ᵅᵝᵞᵟᵋᶿᶥᵠᵡ", "αβγδεθιφχ"),
        (false, "ᵦᵧᵨᵩᵪ", "βγρφχ"),
    ];
    SCRIPTS.iter().find_map(|&(upper, encoded, plain)| {
        encoded
            .chars()
            .zip(plain.chars())
            .find_map(|(src, dst)| (src == c).then_some((upper, dst)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_match_whole_names() {
        assert_eq!(symbol("flat"), Some('♭'));
        assert_eq!(symbol("sharp"), Some('♯'));
        assert_eq!(symbol("in"), Some('∈'));
        assert_eq!(symbol("int"), Some('∫'));
        assert_eq!(symbol("cap"), Some('∩'));
        assert_eq!(symbol("inter"), None);
        assert_eq!(symbol("infty"), Some('∞'));
        assert_eq!(symbol("integral"), None);
        assert_eq!(symbol("div"), Some('÷'));
        assert!(!is_function("div"));
        assert!(!is_function("divergence"));
    }

    #[test]
    fn unicode_scripts_keep_position_and_case() {
        assert_eq!(script('ᵤ'), Some((false, 'u')));
        assert_eq!(script('ⱼ'), Some((false, 'j')));
        assert_eq!(script('ᵢ'), Some((false, 'i')));
        assert_eq!(script('ᵀ'), Some((true, 'T')));
        assert_eq!(script('⁻'), Some((true, '−')));
        assert_eq!(script('ᵏ'), Some((true, 'k')));
        assert_eq!(script('ᵗ'), Some((true, 't')));
        assert_eq!(script('₄'), Some((false, '4')));
        assert_eq!(script('²'), Some((true, '2')));
        assert_eq!(script('′'), None);
    }
}
