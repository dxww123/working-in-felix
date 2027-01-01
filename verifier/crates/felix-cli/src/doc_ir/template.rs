//! Display-only subset of the library's @render grammar.
//! No general TeX expansion. Names, attributes and elements come from a
//! fixed vocabulary. A malformed template falls back to the ordinary hint.
use std::collections::BTreeSet;

fn element(tag: &str, value: &str) -> String {
    let name = tag.split_once(' ').map_or(tag, |(name, _)| name);
    format!("<{tag}>{value}</{name}>")
}

fn row(atoms: &[String]) -> String {
    if let [single] = atoms {
        single.clone()
    } else {
        element("mrow", &atoms.concat())
    }
}

fn literal(tag: &str, value: &str) -> String {
    let escaped = value
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;");
    element(tag, &escaped)
}

// UTF-8 slices preserve spaces inside text groups, even when the surrounding
// formula is tokenized without spacing.
fn tokens(mut s: &str) -> Vec<&str> {
    let mut result = vec![];
    while !s.is_empty() {
        let c = s.chars().next().unwrap();
        let mut n = c.len_utf8();
        if c == '\\' {
            if let Some(next) = s[n..].chars().next() {
                n += if next.is_ascii_alphabetic() {
                    s.as_bytes()[n..]
                        .iter()
                        .take_while(|b| b.is_ascii_alphabetic())
                        .count()
                } else {
                    next.len_utf8()
                };
            }
        } else if c == '#' || c.is_ascii_digit() {
            n += s.as_bytes()[n..]
                .iter()
                .take_while(|b| b.is_ascii_digit())
                .count();
        }
        if !c.is_whitespace() {
            result.push(&s[..n]);
        }
        s = &s[n..];
    }
    result
}

fn symbol(name: &str) -> Option<(&'static str, &'static str)> {
    Some(match name {
        "sum" => ("mo", "∑"),
        "prod" => ("mo", "∏"),
        "int" => ("mo", "∫"),
        "iint" => ("mo", "∬"),
        "oint" => ("mo", "∮"),
        "bigotimes" => ("mo", "⨂"),
        "otimes" => ("mo", "⊗"),
        "oplus" => ("mo", "⊕"),
        "bigcup" => ("mo", "⋃"),
        "bigcap" => ("mo", "⋂"),
        "cup" => ("mo", "∪"),
        "cap" => ("mo", "∩"),
        "cdot" => ("mo", "·"),
        "times" => ("mo", "×"),
        "circ" => ("mo", "∘"),
        "le" => ("mo", "≤"),
        "ge" => ("mo", "≥"),
        "leq" => ("mo", "≤"),
        "prec" => ("mo", "≺"),
        "preceq" => ("mo", "⪯"),
        "succ" => ("mo", "≻"),
        "succeq" => ("mo", "⪰"),
        "geq" => ("mo", "≥"),
        "neq" => ("mo", "≠"),
        "in" => ("mo", "∈"),
        "notin" => ("mo", "∉"),
        "subseteq" => ("mo", "⊆"),
        "supseteq" => ("mo", "⊇"),
        "subset" => ("mo", "⊂"),
        "supset" => ("mo", "⊃"),
        "to" => ("mo", "→"),
        "mapsto" => ("mo", "↦"),
        "infty" => ("mo", "∞"),
        "forall" => ("mo", "∀"),
        "exists" => ("mo", "∃"),
        "partial" => ("mo", "∂"),
        "nabla" => ("mo", "∇"),
        "pm" => ("mo", "±"),
        "mp" => ("mo", "∓"),
        "equiv" => ("mo", "≡"),
        "sim" => ("mo", "∼"),
        "simeq" => ("mo", "≃"),
        "cong" => ("mo", "≅"),
        "perp" => ("mo", "⊥"),
        "wedge" => ("mo", "∧"),
        "vee" => ("mo", "∨"),
        "neg" => ("mo", "¬"),
        "bot" => ("mo", "⊥"),
        "top" => ("mo", "⊤"),
        "ast" => ("mo", "∗"),
        "star" => ("mo", "⋆"),
        "ldots" => ("mo", "…"),
        "cdots" => ("mo", "⋯"),
        "dots" => ("mo", "…"),
        "mid" => ("mo", "∣"),
        "langle" => ("mo", "⟨"),
        "rangle" => ("mo", "⟩"),
        "vert" => ("mo", "|"),
        "Vert" => ("mo", "‖"),
        "colon" => ("mo", ":"),
        "{" => ("mo", "{"),
        "}" => ("mo", "}"),
        "setminus" => ("mo", "∖"),
        "approx" => ("mo", "≈"),
        "#" => ("mo", "#"),
        "alpha" => ("mi", "α"),
        "beta" => ("mi", "β"),
        "gamma" => ("mi", "γ"),
        "delta" => ("mi", "δ"),
        "epsilon" => ("mi", "ε"),
        "zeta" => ("mi", "ζ"),
        "eta" => ("mi", "η"),
        "theta" => ("mi", "θ"),
        "iota" => ("mi", "ι"),
        "kappa" => ("mi", "κ"),
        "lambda" => ("mi", "λ"),
        "mu" => ("mi", "μ"),
        "nu" => ("mi", "ν"),
        "xi" => ("mi", "ξ"),
        "omicron" => ("mi", "ο"),
        "pi" => ("mi", "π"),
        "rho" => ("mi", "ρ"),
        "sigma" => ("mi", "σ"),
        "tau" => ("mi", "τ"),
        "upsilon" => ("mi", "υ"),
        "phi" => ("mi", "φ"),
        "chi" => ("mi", "χ"),
        "psi" => ("mi", "ψ"),
        "omega" => ("mi", "ω"),
        "Gamma" => ("mi", "Γ"),
        "Delta" => ("mi", "Δ"),
        "Theta" => ("mi", "Θ"),
        "Lambda" => ("mi", "Λ"),
        "Xi" => ("mi", "Ξ"),
        "Pi" => ("mi", "Π"),
        "Sigma" => ("mi", "Σ"),
        "Upsilon" => ("mi", "Υ"),
        "Phi" => ("mi", "Φ"),
        "Psi" => ("mi", "Ψ"),
        "Omega" => ("mi", "Ω"),
        "emptyset" => ("mi", "∅"),
        "varnothing" => ("mi", "∅"),
        "ell" => ("mi", "ℓ"),
        "arg" => ("mi mathvariant=\"normal\"", "arg"),
        "cos" => ("mi mathvariant=\"normal\"", "cos"),
        "deg" => ("mi mathvariant=\"normal\"", "deg"),
        "det" => ("mi mathvariant=\"normal\"", "det"),
        "dim" => ("mi mathvariant=\"normal\"", "dim"),
        "dom" => ("mi mathvariant=\"normal\"", "dom"),
        "exp" => ("mi mathvariant=\"normal\"", "exp"),
        "gcd" => ("mi mathvariant=\"normal\"", "gcd"),
        "hom" => ("mi mathvariant=\"normal\"", "hom"),
        "im" => ("mi mathvariant=\"normal\"", "im"),
        "inf" => ("mi mathvariant=\"normal\"", "inf"),
        "ker" => ("mi mathvariant=\"normal\"", "ker"),
        "lim" => ("mi mathvariant=\"normal\"", "lim"),
        "liminf" => ("mi mathvariant=\"normal\"", "liminf"),
        "limsup" => ("mi mathvariant=\"normal\"", "limsup"),
        "ln" => ("mi mathvariant=\"normal\"", "ln"),
        "log" => ("mi mathvariant=\"normal\"", "log"),
        "max" => ("mi mathvariant=\"normal\"", "max"),
        "min" => ("mi mathvariant=\"normal\"", "min"),
        "ran" => ("mi mathvariant=\"normal\"", "ran"),
        "sin" => ("mi mathvariant=\"normal\"", "sin"),
        "sup" => ("mi mathvariant=\"normal\"", "sup"),
        "supp" => ("mi mathvariant=\"normal\"", "supp"),
        "tan" => ("mi mathvariant=\"normal\"", "tan"),
        _ => return None,
    })
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<&'a str>,
    pos: usize,
    arity: usize,
    content: usize,
    used: BTreeSet<usize>,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &'a str {
        self.tokens.get(self.pos).copied().unwrap_or("")
    }

    fn take(&mut self) -> Option<&'a str> {
        let s = *self.tokens.get(self.pos)?;
        self.pos += 1;
        Some(s)
    }

    fn expect(&mut self, expected: &str) -> Option<()> {
        (self.take()? == expected).then_some(())
    }

    fn braced(&mut self, depth: usize) -> Option<Vec<String>> {
        self.expect("{")?;
        let inner = self.sequence(depth + 1, false)?;
        self.expect("}")?;
        Some(inner)
    }

    fn plain(&mut self) -> Option<&'a str> {
        let open = self.take()?;
        if open != "{" {
            return None;
        }
        while self.peek() != "}" {
            if self.take()?.starts_with(['#', '\\', '{']) {
                return None;
            }
        }
        let end = self.take()?;
        // Both slices belong to source. No re-tokenization of the text.
        let base = self.source.as_ptr() as usize;
        let i = open.as_ptr() as usize - base + open.len();
        let j = end.as_ptr() as usize - base;
        (i < j).then_some(&self.source[i..j])
    }

    fn matrix(&mut self, depth: usize) -> Option<String> {
        self.expect("{")?;
        let mut rows = String::new();
        let mut width = None;
        loop {
            let mut cells = String::new();
            let mut count = 0;
            loop {
                let before = self.content;
                let content = self.sequence(depth + 1, true)?.concat();
                if self.content == before {
                    return None;
                }
                cells.push_str(&element("mtd", &content));
                count += 1;
                if self.peek() != "&" {
                    break;
                }
                self.take()?;
            }
            if width.replace(count).is_some_and(|w| count != w) {
                return None;
            }
            rows.push_str(&element("mtr", &cells));
            match self.take()? {
                "}" => return Some(element("mtable", &rows)),
                "\\\\" => (),
                _ => return None,
            }
        }
    }

    fn text(&mut self, tag: &str, value: &str) -> String {
        if !value.trim().is_empty() {
            self.content += 1;
        }
        literal(tag, value)
    }

    // Only permit fence tokens. The two ends may differ for half-open
    // intervals, and a dot omits one side of a piecewise expression.
    fn fence(&mut self) -> Option<String> {
        let token = self.take()?;
        let glyph = match token {
            "." => return Some(String::new()),
            "(" | ")" | "[" | "]" | "|" | "‖" | "⟨" | "⟩" | "⌊" | "⌋" | "⌈" | "⌉" => {
                token
            }
            r"\{" | r"\}" | r"\vert" | r"\Vert" | r"\langle" | r"\rangle" => {
                symbol(token.strip_prefix('\\')?)?.1
            }
            _ => return None,
        };
        Some(self.text(r#"mo stretchy="true""#, glyph))
    }

    fn bold(&mut self) -> Option<String> {
        let text = self.plain()?;
        let mut result = String::new();
        for c in text.bytes() {
            let (base, start) = match c {
                b'A'..=b'Z' => ('𝐀', b'A'),
                b'a'..=b'z' => ('𝐚', b'a'),
                b'0'..=b'9' => ('𝟎', b'0'),
                _ => return None,
            };
            result.push(char::from_u32(u32::from(base) + u32::from(c - start))?);
        }
        let tag = if text.bytes().all(|c| c.is_ascii_digit()) {
            "mn"
        } else {
            "mi"
        };
        Some(self.text(tag, &result))
    }

    fn command(&mut self, key: &str, depth: usize) -> Option<String> {
        if let Some((tag, value)) = symbol(key) {
            return Some(self.text(tag, value));
        }
        let plain_tag = match key {
            "text" => "mtext",
            "mathit" => "mi",
            "mathrm" => "mi mathvariant=\"normal\"",
            "operatorname" => "mi mathvariant=\"normal\"",
            "mathop" => "mo",
            "fixed" => "mo stretchy=\"false\"",
            "prefix" => "mo lspace=\"0.16em\" rspace=\"0.24em\"",
            "binary" => "mo lspace=\"0.28em\" rspace=\"0.28em\"",
            _ => "",
        };
        if !plain_tag.is_empty() {
            let text = self.plain()?;
            return Some(self.text(plain_tag, text));
        }
        let letters = match key {
            "mathsf" => "𝖠𝖡𝖢𝖣𝖤𝖥𝖦𝖧𝖨𝖩𝖪𝖫𝖬𝖭𝖮𝖯𝖰𝖱𝖲𝖳𝖴𝖵𝖶𝖷𝖸𝖹",
            "mathcal" => "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵",
            "mathbb" => "𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ",
            _ => "",
        };
        if !letters.is_empty() {
            let text = self.plain()?;
            if !text.bytes().all(|c| c.is_ascii_uppercase()) {
                return None;
            }
            let result: String = text
                .bytes()
                .map(|c| letters.chars().nth(usize::from(c - b'A')))
                .collect::<Option<_>>()?;
            return Some(self.text("mi", &result));
        }
        match key {
            "mathbf" => self.bold(),
            "left" => {
                let left = self.fence()?;
                let body = self.sequence(depth + 1, false)?.concat();
                self.expect(r"\right")?;
                let right = self.fence()?;
                Some(element("mrow", &(left + &body + &right)))
            }
            "emptyrow" => Some(element("mrow", "")),
            "matrix" => self.matrix(depth),
            "," | ";" | ":" | "hspace" => {
                let width = match key {
                    "," => "0.1667",
                    ";" => "0.25",
                    ":" => "0.22",
                    _ => {
                        let w = self.plain()?;
                        let w = w.strip_suffix("em").unwrap_or(w);
                        if !matches!(w, "0" | "1" | "2") {
                            let (integer, decimal) = w.split_once('.')?;
                            if !matches!(integer, "0" | "1")
                                || !(1..=4).contains(&decimal.len())
                                || !decimal.bytes().all(|b| b.is_ascii_digit())
                            {
                                return None;
                            }
                        }
                        w
                    }
                };
                Some(format!(r#"<mspace width="{width}em"/>"#))
            }
            "row" | "sqrt" => {
                let tag = if key == "row" { "mrow" } else { "msqrt" };
                Some(element(tag, &self.braced(depth)?.concat()))
            }
            "frac" | "binom" | "overset" | "underset" | "accent" => {
                let a = self.braced(depth)?;
                let b = self.braced(depth)?;
                if key == "binom" {
                    let args = element("mrow", &a.concat()) + &element("mrow", &b.concat());
                    let frac = element("mfrac linethickness=\"0\"", &args);
                    return Some(element("mrow", &format!("<mo>(</mo>{frac}<mo>)</mo>")));
                }
                if key == "frac" {
                    return Some(element("mfrac", &(row(&a) + &row(&b))));
                }
                let tag = match key {
                    "overset" => "mover",
                    "underset" => "munder",
                    _ => "mover accent=\"true\"",
                };
                Some(element(tag, &(row(&b) + &row(&a))))
            }
            _ => None,
        }
    }

    fn atom(&mut self, depth: usize) -> Option<String> {
        if depth > 32 {
            return None;
        }
        if self.peek() == "{" {
            return Some(row(&self.braced(depth)?));
        }
        let token = self.take()?;
        if let Some(n) = token.strip_prefix('#') {
            if n.starts_with('0') {
                return None;
            }
            let n = n.parse::<usize>().ok()?;
            if n > self.arity {
                return None;
            }
            self.used.insert(n);
            self.content += 1;
            return Some(format!("<x{n}/>"));
        }
        if matches!(token, "^" | "_" | "}" | "$" | "%" | "&") {
            return None;
        }
        if let Some(key) = token.strip_prefix('\\') {
            return self.command(key, depth);
        }
        let tag = if token.chars().all(char::is_numeric) {
            "mn"
        } else if token.chars().all(char::is_alphabetic) {
            "mi"
        } else {
            "mo"
        };
        Some(self.text(tag, if token == "-" { "−" } else { token }))
    }

    fn sequence(&mut self, depth: usize, cell: bool) -> Option<Vec<String>> {
        let mut atoms: Vec<String> = Vec::new();
        let mut norm = None;
        loop {
            let t = self.peek();
            if matches!(t, "" | "}" | r"\right") || (cell && matches!(t, "&" | "\\\\")) {
                break;
            }
            let mut a = self.atom(depth)?;
            let (mut sub, mut sup) = (None, None);
            while matches!(self.peek(), "_" | "^") {
                let script = if self.take()? == "_" {
                    &mut sub
                } else {
                    &mut sup
                };
                if script.replace(self.atom(depth + 1)?).is_some() {
                    return None;
                }
            }
            let scripts = sub.is_some() || sup.is_some();
            if a == "<mo>‖</mo>" {
                if let Some(i) = norm.take() {
                    if scripts {
                        a = element("mrow", &(atoms.split_off(i).concat() + &a));
                    }
                } else if !scripts {
                    norm = Some(atoms.len());
                }
            }
            if scripts {
                let tag = match (sub.is_some(), sup.is_some()) {
                    (true, true) => "msubsup",
                    (true, false) => "msub",
                    _ => "msup",
                };
                a = element(
                    tag,
                    &(a + &sub.unwrap_or_default() + &sup.unwrap_or_default()),
                );
            }
            if let [.., left, table] = &mut atoms[..] {
                if table.starts_with("<mtable>")
                    && matches!(
                        (left.as_str(), a.as_str()),
                        ("<mo>(</mo>", "<mo>)</mo>") | ("<mo>[</mo>", "<mo>]</mo>")
                    )
                {
                    *left = left.replacen("<mo>", "<mo stretchy=\"true\">", 1);
                    a = a.replacen("<mo>", "<mo stretchy=\"true\">", 1);
                }
            }
            atoms.push(a);
        }
        (!atoms.is_empty()).then_some(atoms)
    }
}

pub(super) fn compile(source: &str, arity: usize, hidden: &BTreeSet<usize>) -> Option<String> {
    if arity > 1024 || source.chars().count() > 4096 || source.chars().any(|c| c < ' ') {
        return None;
    }
    // The source vocabulary does not include raw markup.
    for (i, _) in source.match_indices('<') {
        let after = source[i + 1..].trim_start();
        let tag = after.strip_prefix('/').unwrap_or(after);
        if tag.starts_with(|c: char| c.is_ascii_alphabetic() || c == '!') && tag.contains('>') {
            return None;
        }
    }
    let mut parser = Parser {
        source,
        tokens: tokens(source),
        pos: 0,
        arity,
        content: 0,
        used: BTreeSet::new(),
    };
    let result = parser.sequence(0, false)?.concat();
    let omitted = (1..=arity)
        .filter(|i| !parser.used.contains(i))
        .collect::<BTreeSet<_>>();
    (parser.peek().is_empty() && result.len() <= 65536 && &omitted == hidden).then_some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(s: &str, arity: usize) -> Option<String> {
        compile(s, arity, &BTreeSet::new())
    }

    #[test]
    fn expressions_use_the_slot_vocabulary() {
        assert_eq!(run("𝟙", 0).as_deref(), Some("<mn>𝟙</mn>"));
        for (s, n, expected) in [
            ("≥", 0, "<mo>≥</mo>"),
            (">", 0, "<mo>&gt;</mo>"),
            (
                r"\mathrm{Fin}(#1)",
                1,
                r#"<mi mathvariant="normal">Fin</mi><mo>(</mo><x1/><mo>)</mo>"#,
            ),
            (
                r"\frac{#1}{\sqrt{#2}}",
                2,
                "<mfrac><x1/><msqrt><x2/></msqrt></mfrac>",
            ),
            (
                r"\text{real part}\,\mathbb{R}^{#1}",
                1,
                r#"<mtext>real part</mtext><mspace width="0.1667em"/><msup><mi>ℝ</mi><x1/></msup>"#,
            ),
            (
                r"‖#1‖_2^2",
                1,
                "<msubsup><mrow><mo>‖</mo><x1/><mo>‖</mo></mrow><mn>2</mn><mn>2</mn></msubsup>",
            ),
            (
                r"[\matrix{#1&0\\0&#1}]",
                1,
                r#"<mo stretchy="true">[</mo><mtable><mtr><mtd><x1/></mtd><mtd><mn>0</mn></mtd></mtr><mtr><mtd><mn>0</mn></mtd><mtd><x1/></mtd></mtr></mtable><mo stretchy="true">]</mo>"#,
            ),
        ] {
            assert_eq!(run(s, n).as_deref(), Some(expected), "{s}");
        }
        assert_eq!(
            compile("#2", 2, &BTreeSet::from([1])).as_deref(),
            Some("<x2/>")
        );
    }

    #[test]
    fn scalable_fences_and_bold_literals_keep_their_scripts() {
        assert_eq!(
            compile(
                r"\operatorname{ext}_{0}\left(\frac{#2}{#3}\right)",
                3,
                &BTreeSet::from([1]),
            )
            .as_deref(),
            Some(concat!(
                r#"<msub><mi mathvariant="normal">ext</mi><mn>0</mn></msub>"#,
                r#"<mrow><mo stretchy="true">(</mo><mfrac><x2/><x3/></mfrac>"#,
                r#"<mo stretchy="true">)</mo></mrow>"#,
            ))
        );
        assert_eq!(
            run(r"\mathbf{No}_{#1}\mathbf{0}", 1).as_deref(),
            Some("<msub><mi>𝐍𝐨</mi><x1/></msub><mn>𝟎</mn>")
        );
        let mixed = run(r"\left\{\left[#1,#2\right)^2\right.", 2).unwrap();
        assert!(mixed.starts_with(r#"<mrow><mo stretchy="true">{</mo><msup><mrow>"#));
        assert!(mixed.ends_with("</mrow><mn>2</mn></msup></mrow>"));
        assert!(run(r"\left\Vert #1 \right\Vert_{#2}", 2).is_some());
        assert!(run(r"\left\langle #1 \right\rangle", 1).is_some());
        assert!(run(r"\matrix{\left(#1\right)&x}", 1).is_some());
    }

    #[test]
    fn reject_malformed_or_ambiguous_templates() {
        for s in [
            r"<script>bad</script>",
            r"\frac{#1}",
            r"\text{#1}",
            "#0",
            "#2",
            "#1_2_3",
            r"\matrix{1&#1\\0}",
            r"\matrix{#1&\emptyrow}",
            r"\unsupported{#1}",
            r"\left(#1",
            r"#1\right)",
            r"\left(#1\right",
            r"\left#1 x\right)",
            r"\left(#1\right\sum",
            r"\left\sum#1\right.",
            r"\left(\right)#1",
            r"\left(\row{#1\right)}",
            r"\matrix{\left(#1&x\right)}",
            r"\mathbf{#1}",
            r"\mathbf{0*}#1",
            r"\mathrm{A}",
            "#1}",
            "{#1",
            r"\hspace{100}#1",
        ] {
            assert!(run(s, 1).is_none(), "{s}");
        }
        assert!(run(&"{".repeat(60), 1).is_none());
        assert!(run(&"1".repeat(4097), 0).is_none());
    }
}
