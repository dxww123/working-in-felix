//! Presentation-only math in Doc IR narrative text. Never interpret TeX as HTML
//! or expand user-defined macros. On unsupported input retain the source verbatim.

mod symbols;

use crate::lexicon::RenderLexicon;
use crate::render::escape_html;

const MAX_CHARS: usize = 8192;
const MAX_DEPTH: usize = 48;
const MAX_OUTPUT: usize = 256 * 1024;

/// Match one TeX delimiter pair, then send its contents to the same parser
/// regardless of spelling. The prose scanner handles escapes before an opener.
pub(super) fn delimited(
    chars: &[char],
    start: usize,
    lexicon: &RenderLexicon,
) -> Option<(String, usize)> {
    let (close, display): (&[char], bool) = match chars[start..] {
        ['$', '$', ..] => (&['$', '$'], true),
        ['$', ..] => (&['$'], false),
        ['\\', '(', ..] => (&['\\', ')'], false),
        ['\\', '[', ..] => (&['\\', ']'], true),
        _ => return None,
    };
    let width = close.len();
    let from = start + width;
    let mut end = from;
    while !chars[end..].starts_with(close) {
        match chars[end..] {
            // Math delimiters cannot nest. A stray opener must not swallow
            // the next formula, even if it uses the same delimiter style.
            [] | ['$', ..] | ['\\', '(' | '[' | ')' | ']', ..] => {
                return Some((chars[start..from].iter().collect(), from));
            }
            ['\\', _, ..] => end += 2,
            _ => end += 1,
        }
    }
    let src = &chars[from..end];
    let (src, tag) = if display {
        equation_tag(src).unwrap_or((src, None))
    } else {
        (src, None)
    };
    let mut parser = Parser {
        src,
        pos: 0,
        lexicon,
        infixes: src.split(|c| *c == '\\').skip(1).any(|tail| {
            let name: String = tail.iter().take_while(|c| c.is_ascii_alphabetic()).collect();
            lexicon.source_infix(&name).is_some()
        }),
    };
    let next = end + width;
    let html = match parser.sequence(None, 0) {
        Some(body) if !body.is_empty() => {
            let mode = if display { "block" } else { "inline" };
            let math = format!("<math class=\"flx-prose-math\" display=\"{mode}\">{body}</math>");
            if let Some(label) = tag {
                let label = escape_html(&label);
                return Some((
                    format!("<span class=\"flx-equation\">{math}<span class=\"flx-eqno\">({label})</span></span>"),
                    next,
                ));
            }
            // Browsers otherwise allow a line break between inline MathML
            // and the punctuation that ends its sentence.
            if !display {
                let mut stop = next;
                while matches!(
                    chars.get(stop),
                    Some('.' | ',' | ';' | ':' | '!' | '?' | ')' | ']')
                ) {
                    stop += 1;
                }
                if stop > next {
                    let punctuation: String = chars[next..stop].iter().collect();
                    return Some((
                        format!("<span class=\"flx-math-tail\">{math}{punctuation}</span>"),
                        stop,
                    ));
                }
            }
            math
        }
        _ => {
            let literal: String = chars[start..end + width].iter().collect();
            format!(
                "<code class=\"flx-tex-fallback\">{}</code>",
                escape_html(&literal)
            )
        }
    };
    Some((html, next))
}

/// Manuscript equation numbers are literal labels at the end of a display.
/// Never interpret the label as math, markup or a command.
fn equation_tag(src: &[char]) -> Option<(&[char], Option<String>)> {
    let end = src.iter().rposition(|c| !c.is_whitespace())?;
    if src[end] != '}' {
        return None;
    }
    let i = src[..end].iter().rposition(|c| *c == '\\')?;
    if !src[i..].starts_with(&['\\', 't', 'a', 'g', '{']) || i + 5 >= end {
        return None;
    }
    let label = &src[i + 5..end];
    if label.len() > 24 || !label.iter().all(|c| c.is_ascii_alphanumeric() || ".-".contains(*c)) {
        return None;
    }
    Some((&src[..i], Some(label.iter().collect())))
}

struct Parser<'a> {
    src: &'a [char],
    pos: usize,
    lexicon: &'a RenderLexicon,
    infixes: bool,
}

impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.src.get(self.pos).copied()
    }

    fn take(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += 1;
        Some(c)
    }

    fn skip_spaces(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.pos += 1;
        }
    }

    fn consume(&mut self, c: char) -> bool {
        if self.peek() != Some(c) {
            return false;
        }
        self.pos += 1;
        true
    }

    fn word(&mut self) -> String {
        let start = self.pos;
        while self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
            self.pos += 1;
        }
        self.src[start..self.pos].iter().collect()
    }

    /// Return a single MathML child for groups used as a base or argument.
    fn sequence(&mut self, stop: Option<char>, depth: usize) -> Option<String> {
        self.group(stop, depth, false)
    }

    fn group(&mut self, stop: Option<char>, depth: usize, single: bool) -> Option<String> {
        if depth > MAX_DEPTH || self.src.len() > MAX_CHARS {
            return None;
        }
        let mut out = String::new();
        let mut count = 0;
        let mut nested = Vec::new();
        let mut norm_start = None;
        loop {
            self.skip_spaces();
            // A literal TeX set closes with two characters, \}.
            if stop == Some('{') && self.src[self.pos..].starts_with(&['\\', '}']) {
                self.pos += 2;
                break;
            }
            if stop != Some('{') && nested.is_empty() && self.peek() == stop {
                if single && count == 0 {
                    return None;
                }
                if stop.is_some() {
                    self.pos += 1;
                }
                break;
            }
            if single && nested.is_empty() && matches!(self.peek(), Some(',' | ')' | ']')) {
                return None;
            }
            // In Felix's f[M](g(x,y),z), only the second comma separates
            // arguments of f. Braced TeX groups are already consumed as atoms.
            if matches!(stop, Some(',' | ')' | ']')) {
                match self.peek()? {
                    '(' if self.infixes => {} // consumed by operand
                    '(' => nested.push(')'),
                    '[' => nested.push(']'),
                    c @ (')' | ']') if single && nested.last() != Some(&c) => return None,
                    ')' | ']' => { nested.pop(); }
                    _ => {}
                }
            }
            let mut base = self.operand(depth, single)?;
            // A subscript on just the closing bar moves that fence off the
            // common baseline. Attach scripts to both fences and their body.
            // Each braced group and each Felix argument has its own sequence.
            if base == "<mo>‖</mo>" {
                if let Some((start, before)) = norm_start.take() {
                    base = format!("<mrow>{}{base}</mrow>", out.split_off(start));
                    count = before;
                } else {
                    norm_start = Some((out.len(), count));
                }
            }
            let mut expr = self.scripts(base, depth)?;
            if self.infixes {
                expr = self.applications(expr, depth)?;
                if let Some(name) = self.take_infix() {
                    let rhs = self.operand(depth, false)?;
                    let rhs = self.scripts(rhs, depth)?;
                    let rhs = self.applications(rhs, depth)?;
                    // Text has no checked parse tree or precedence. Require
                    // explicit grouping for a chain of binary operations.
                    if self.take_infix().is_some() {
                        return None;
                    }
                    let rule = self.lexicon.source_infix(&name)?;
                    expr = format!("<mrow>{}</mrow>", rule.render(&[expr, rhs])?);
                }
            }
            if out.len() + expr.len() > MAX_OUTPUT {
                return None;
            }
            out.push_str(&expr);
            count += 1;
        }
        if count > 1 && stop.is_some() {
            Some(format!("<mrow>{out}</mrow>"))
        } else if count == 0 && stop.is_some() {
            Some("<mrow></mrow>".into())
        } else {
            Some(out)
        }
    }

    fn take_infix(&mut self) -> Option<String> {
        let start = self.pos;
        if !self.consume('\\') {
            return None;
        }
        let name = self.word();
        self.skip_spaces();
        // A scripted TeX sign is not the declared two-hole infix.
        if !matches!(self.peek(), Some('_' | '^')) && self.lexicon.source_infix(&name).is_some() {
            Some(name)
        } else {
            self.pos = start;
            None
        }
    }

    // A displayed set or a parenthesized term is a single operand. Keep
    // its fences inside the template slot, including any nested terms.
    fn operand(&mut self, depth: usize, single: bool) -> Option<String> {
        self.skip_spaces();
        if self.infixes && self.consume('(') {
            let body = self.sequence(Some(')'), depth + 1)?;
            return Some(format!("<mrow>{}{body}{}</mrow>", literal('('), literal(')')));
        }
        if (single || self.infixes) && self.src[self.pos..].starts_with(&['\\', '{']) {
            self.pos += 2;
            let body = self.sequence(Some('{'), depth + 1)?;
            return Some(format!("<mrow><mo>{{</mo>{body}<mo>}}</mo></mrow>"));
        }
        self.atom(depth, true)
    }

    fn applications(&mut self, mut base: String, depth: usize) -> Option<String> {
        while self.peek() == Some('(') {
            let args = self.operand(depth, false)?;
            base = self.scripts(format!("<mrow>{base}{args}</mrow>"), depth)?;
            if base.len() > MAX_OUTPUT {
                return None;
            }
        }
        Some(base)
    }

    fn scripts(&mut self, base: String, depth: usize) -> Option<String> {
        let mut sub = None;
        let mut sup = None;
        loop {
            self.skip_spaces();
            let Some(c) = self.peek() else { break };
            let (upper, content) = match c {
                '^' | '_' => {
                    self.pos += 1;
                    (c == '^', self.atom(depth + 1, false)?)
                }
                '\'' | '′' | '″' | '‴' => {
                    let mut primes = String::new();
                    while let Some(c @ ('\'' | '′' | '″' | '‴')) = self.peek() {
                        self.pos += 1;
                        primes.push(if c == '\'' { '′' } else { c });
                    }
                    (true, format!("<mo>{primes}</mo>"))
                }
                _ => {
                    let Some((upper, _)) = symbols::script(c) else {
                        break;
                    };
                    let mut text = String::new();
                    while let Some((kind, ch)) = self.peek().and_then(symbols::script) {
                        if kind != upper {
                            break;
                        }
                        self.pos += 1;
                        text.push_str(&literal(ch));
                    }
                    (upper, format!("<mrow>{text}</mrow>"))
                }
            };
            let slot = if upper { &mut sup } else { &mut sub };
            if slot.replace(content).is_some() {
                return None;
            }
        }
        Some(match (sub, sup) {
            (Some(a), Some(b)) => format!("<msubsup>{base}{a}{b}</msubsup>"),
            (Some(a), None) => format!("<msub>{base}{a}</msub>"),
            (None, Some(b)) => format!("<msup>{base}{b}</msup>"),
            (None, None) => base,
        })
    }

    /// An unbraced TeX argument is a single token, even in \frac12 or x^23.
    fn atom(&mut self, depth: usize, runs: bool) -> Option<String> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.skip_spaces();
        let c = self.take()?;
        match c {
            '{' => self.sequence(Some('}'), depth + 1),
            '}' | '^' | '_' | '$' => None,
            '\\' => self.command(depth + 1),
            '√' => Some(format!("<msqrt>{}</msqrt>", self.atom(depth + 1, false)?)),
            '0'..='9' if runs => {
                let start = self.pos - 1;
                while self.peek().is_some_and(|x| x.is_ascii_digit()) {
                    self.pos += 1;
                }
                if self.peek() == Some('.')
                    && self.src.get(self.pos + 1).is_some_and(char::is_ascii_digit)
                {
                    self.pos += 1;
                    while self.peek().is_some_and(|x| x.is_ascii_digit()) {
                        self.pos += 1;
                    }
                }
                let number: String = self.src[start..self.pos].iter().collect();
                Some(format!("<mn>{number}</mn>"))
            }
            'a'..='z'
                if runs && (self.pos == 1 || !self.src[self.pos - 2].is_ascii_alphabetic()) =>
            {
                let after = self.pos;
                self.pos -= 1;
                let name = self.word();
                if symbols::is_function(&name) {
                    Some(upright(&name))
                } else {
                    self.pos = after;
                    Some(literal(c))
                }
            }
            _ if symbols::script(c).is_some() => None,
            _ => Some(literal(c)),
        }
    }

    fn command(&mut self, depth: usize) -> Option<String> {
        if depth > MAX_DEPTH {
            return None;
        }
        let name = if self.peek()?.is_ascii_alphabetic() {
            self.word()
        } else {
            self.take()?.to_string()
        };
        let cmd = name.as_str();
        // A field needs an owner in brackets. Without it a TeX symbol
        // of the same spelling must not absorb the following operand.
        self.skip_spaces();
        let bracketed = self.peek() == Some('[');
        if bracketed {
            if let Some(rule) = self.lexicon.source_indexed(cmd) {
                return self.indexed_command(rule, depth);
            }
        }
        if let Some(arity) = self.lexicon.source_arity(cmd, bracketed) {
            return self.source_command(cmd, arity, false, depth);
        }
        if cmd == "not" {
            self.skip_spaces();
            if !self.consume('\\') {
                return None;
            }
            let name = self.word();
            return self.source_command(&name, self.lexicon.source_arity(&name, false)?, true, depth);
        }
        // Match complete control words. In particular, \in is not a prefix
        // replacement for \int or \infty.
        if let Some(c) = symbols::symbol(cmd) {
            return Some(literal(c));
        }
        if symbols::is_function(cmd) {
            return Some(upright(cmd));
        }
        match cmd {
            "xrightarrow" | "xleftarrow" => {
                let arrow = if cmd == "xrightarrow" { '→' } else { '←' };
                Some(format!(
                    "<mover><mo>{arrow}</mo>{}</mover>",
                    self.atom(depth, false)?
                ))
            }
            "pmod" => Some(format!(
                "<mrow><mo>(</mo>{}{}<mo>)</mo></mrow>",
                upright("mod"),
                self.atom(depth, false)?
            )),
            "mathrel" | "mathord" | "mathop" => self.atom(depth, false),
            "frac" | "dfrac" | "tfrac" | "binom" => {
                let a = self.atom(depth, false)?;
                let b = self.atom(depth, false)?;
                Some(if cmd == "binom" {
                    format!("<mrow><mo>(</mo><mfrac linethickness=\"0\">{a}{b}</mfrac><mo>)</mo></mrow>")
                } else {
                    format!("<mfrac>{a}{b}</mfrac>")
                })
            }
            "sqrt" => {
                self.skip_spaces();
                if self.consume('[') {
                    let index = self.sequence(Some(']'), depth)?;
                    let radicand = self.atom(depth, false)?;
                    Some(format!("<mroot>{radicand}{index}</mroot>"))
                } else {
                    Some(format!("<msqrt>{}</msqrt>", self.atom(depth, false)?))
                }
            }
            "left" | "right" | "big" | "Big" | "bigl" | "bigr" | "Bigl" | "Bigr" => {
                self.skip_spaces();
                if self.consume('.') {
                    Some("<mrow></mrow>".into())
                } else {
                    let delimiter = self.atom(depth, false)?;
                    Some(delimiter.replacen(r#" stretchy="false""#, "", 1))
                }
            }
            "operatorname" if self.src[self.pos..].starts_with(&['{', '\\']) => {
                self.atom(depth, false)
            }
            "text" | "textsf" | "operatorname" | "mathrm" | "mathsf" | "mathit" | "mathbf"
            | "mathbb" | "mathcal" | "mathfrak" => self.styled(cmd),
            "bar" | "overline" | "hat" | "widehat" | "vec" | "dot" | "ddot" | "tilde"
            | "widetilde" | "underline" => {
                let mark = match cmd {
                    "hat" | "widehat" => "^",
                    "vec" => "→",
                    "dot" => "˙",
                    "ddot" => "¨",
                    "tilde" | "widetilde" => "~",
                    "underline" => "_",
                    _ => "¯",
                };
                let tag = if cmd == "underline" {
                    "munder"
                } else {
                    "mover"
                };
                Some(format!(
                    "<{tag}>{}<mo>{mark}</mo></{tag}>",
                    self.atom(depth, false)?
                ))
            }
            "," | ":" | ";" | "!" | " " | "quad" | "qquad" | "thinspace" => {
                let width = match cmd {
                    ":" => "0.2222",
                    ";" => "0.2778",
                    "!" => "-0.1667",
                    "quad" => "1",
                    "qquad" => "2",
                    " " => "0.3333",
                    _ => "0.1667",
                };
                Some(format!("<mspace width=\"{width}em\"/>"))
            }
            "{" | "}" | "$" | "%" | "&" | "#" | "_" => Some(literal(cmd.chars().next()?)),
            _ => self.felix(cmd, depth),
        }
    }

    /// Text and alphabet commands consume literal text, never HTML. Unknown
    /// nested formatting is kept as source rather than silently discarded.
    fn styled(&mut self, cmd: &str) -> Option<String> {
        self.skip_spaces();
        let mut text = String::new();
        if self.consume('{') {
            loop {
                match self.take()? {
                    '}' => break,
                    '{' => return None,
                    '\\' => {
                        let c = if self.peek()?.is_ascii_alphabetic() {
                            symbols::symbol(&self.word())?
                        } else {
                            self.take()?
                        };
                        text.push(c);
                    }
                    c => text.push(c),
                }
            }
        } else if self.peek()?.is_alphanumeric() {
            text.push(self.take()?);
        } else {
            return None;
        }
        let escaped = escape_html(&text);
        Some(match cmd {
            "text" => format!("<mtext>{escaped}</mtext>"),
            "operatorname" | "mathrm" => upright(&text),
            "mathbf" => format!("<mi mathvariant=\"bold\">{escaped}</mi>"),
            "textsf" | "mathsf" => format!("<mi mathvariant=\"sans-serif\">{escaped}</mi>"),
            "mathit" => format!("<mi>{escaped}</mi>"),
            _ => {
                // Modern MathML uses Unicode mathematical alphabets, including
                // the legacy letterlike symbols (e.g. ℝ) outside the main block.
                let letters = match cmd {
                    "mathbb" => "𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ",
                    "mathcal" => "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵",
                    "mathfrak" => "𝔄𝔅ℭ𝔇𝔈𝔉𝔊ℌℑ𝔍𝔎𝔏𝔐𝔑𝔒𝔓𝔔ℜ𝔖𝔗𝔘𝔙𝔚𝔛𝔜ℨ",
                    _ => return None,
                };
                let mut styled = String::new();
                for c in text.chars() {
                    if !c.is_ascii_uppercase() {
                        return None;
                    }
                    styled.push(letters.chars().nth((c as u8 - b'A') as usize)?);
                }
                format!("<mi>{styled}</mi>")
            }
        })
    }

    fn indexed_command(
        &mut self,
        rule: &crate::lexicon::LexiconTemplate,
        depth: usize,
    ) -> Option<String> {
        self.pos += 1; // [
        let mut args = vec![self.group(Some(']'), depth, true)?];
        if rule.arity() > 1 {
            self.skip_spaces();
            if !self.consume('(') {
                return None;
            }
            if rule.arity() == 3 {
                args.push(self.group(Some(','), depth, true)?);
            }
            args.push(self.group(Some(')'), depth, true)?);
        }
        Some(format!("<mrow>{}</mrow>", rule.render(&args)?))
    }

    fn source_command(&mut self, name: &str, max: usize, neg: bool, depth: usize) -> Option<String> {
        let mut args = Vec::new();
        self.skip_spaces();
        while args.len() < max.min(32) {
            let close = match self.peek() {
                Some('{') => '}',
                // A structure projection can declare both the bare field
                // and the projection at an explicit owner.
                Some('[') if args.is_empty() && (max == 1
                    || self.lexicon.source_command(name, 0, false).is_none()) => ']',
                // As in TeX, a unary prefix command can consume one
                // unbraced atom when it has no zero-argument form.
                Some(c) if max == 1 && args.is_empty() && (c.is_alphanumeric() || c == '\\')
                    && self.lexicon.source_command(name, 0, false).is_none() => {
                    args.push(self.atom(depth, false)?);
                    break;
                }
                _ => break,
            };
            self.pos += 1;
            self.skip_spaces();
            if self.peek() == Some(close) {
                return None;
            }
            args.push(self.sequence(Some(close), depth)?);
            self.skip_spaces();
        }
        let (template, prefix_negation) = self.lexicon.source_command(name, args.len(), neg)?;
        let prefix = if prefix_negation { "<mo>¬</mo>" } else { "" };
        Some(format!("<mrow>{prefix}{}</mrow>", template.render(&args)?))
    }

    /// Felix operators in prose use the site's validated presentation templates.
    /// This is display only: prose has no declaration IDs or verified references.
    fn felix(&mut self, name: &str, depth: usize) -> Option<String> {
        self.skip_spaces();
        // A following interval belongs to the sentence, not to a constant.
        if let Some(tpl) = self.lexicon.prose_template(name, 0) {
            return Some(format!("<mrow>{}</mrow>", tpl.render(&[])?));
        }
        let mut args = Vec::new();
        if self.peek() == Some('[') {
            self.pos += 1;
            args.push(self.sequence(Some(']'), depth)?);
            // Felix mixfix heads retain the punctuation in their IR spelling.
            for (suffix, arity) in [(" [ ]", 1), (" [ ] ( )", 2), (" [ ] ( , )", 3)] {
                if let Some(tpl) = self
                    .lexicon
                    .prose_template(&format!("{name}{suffix}"), arity)
                {
                    if arity > 1 {
                        self.skip_spaces();
                        if !self.consume('(') {
                            return None;
                        }
                        if arity == 3 {
                            args.push(self.sequence(Some(','), depth)?);
                        }
                        args.push(self.sequence(Some(')'), depth)?);
                    }
                    return Some(format!("<mrow>{}</mrow>", tpl.render(&args)?));
                }
            }
        }
        loop {
            let n = args.len();
            if let Some(tpl) = self.lexicon.prose_template(name, n) {
                return Some(format!("<mrow>{}</mrow>", tpl.render(&args)?));
            }
            if n >= 16 || !self.consume('{') {
                return None;
            }
            args.push(self.sequence(Some('}'), depth)?);
            self.skip_spaces();
        }
    }
}

fn upright(name: &str) -> String {
    format!("<mi mathvariant=\"normal\">{}</mi>", escape_html(name))
}

fn literal(c: char) -> String {
    // TeX sizes plain delimiters independently of tall adjacent operators.
    // Explicit sizing commands above restore the MathML stretching behavior.
    if matches!(c, '(' | ')' | '[' | ']' | '⟨' | '⟩') {
        return format!(r#"<mo stretchy="false">{c}</mo>"#);
    }
    let c = if c == '-' { '−' } else { c };
    let tag = if c.is_ascii_digit() {
        "mn"
    } else if c.is_alphabetic() || matches!(c, '∞' | '∅' | 'ℓ') {
        "mi"
    } else {
        "mo"
    };
    format!("<{tag}>{}</{tag}>", escape_html(&c.to_string()))
}

#[cfg(test)]
mod tests {
    use crate::{lexicon::RenderLexicon, render::render_narrative_text};

    fn prose(s: &str) -> String {
        render_narrative_text(s, &RenderLexicon::default())
    }

    #[test]
    fn plain_parentheses_ignore_an_adjacent_sum() {
        let h = prose(r"$A(u)+\sum_i B_i(u)+\left(\frac ab\right)$");
        assert_eq!(h.matches(r#"stretchy="false""#).count(), 4, "{h}");
        assert!(h.contains("<mo>(</mo><mfrac>"), "{h}");
        assert!(prose(r"$\langle x\rangle^2$").contains(r#"stretchy="false">⟨"#));
    }

    #[test]
    fn equation_tags_label_only_display_math() {
        let html = prose(r"\[ E(t)=E(0). \tag{17a} \]");
        assert!(html.contains("class=\"flx-eqno\">(17a)</span>"));
        assert!(html.contains("display=\"block\""));
        assert!(prose(r"$E\tag{17}$").contains("fallback"));
        let bad = prose(r"$$E\tag{<script>}$$");
        assert!(bad.contains("fallback") && !bad.contains("<script>"));
    }

    #[test]
    fn scripts_belong_to_the_entire_norm() {
        let s = prose(r"$\|u\|_{H^s}^2+\lVert v\rVert_X$");
        assert!(s.contains("<msubsup><mrow><mo>‖</mo><mi>u</mi><mo>‖</mo></mrow>"));
        assert!(s.contains("<msub><mrow><mo>‖</mo><mi>v</mi><mo>‖</mo></mrow>"));
        assert_eq!(prose(r"$‖x‖_2$"), prose(r"$\lVert x\rVert_2$"));
        assert!(!prose(r"$a\Vert b$").contains("fallback"));
    }

    #[test]
    fn tex_and_dollars_share_inline_and_display_mathml() {
        let tex = prose(r"\emph{If \(x_i^2\),} then \[ \int_0^R r\sinh(kr)\,dr \] holds.");
        let dollars = prose(r"\emph{If $x_i^2$,} then $$ \int_0^R r\sinh(kr)\,dr $$ holds.");
        assert_eq!(tex, dollars);
        assert_eq!(tex.matches("display=\"inline\"").count(), 1);
        assert_eq!(tex.matches("display=\"block\"").count(), 1);
        assert!(tex.contains("</math>,</span></em> then <math "));
        assert!(tex.contains("</math> holds."));
    }

    #[test]
    fn mixed_multiline_and_adjacent_formulas() {
        let html =
            prose("Start $a+\nb$ and \\(c+\r\nd\\).\n$$\n\\frac{e}\n{f}\n$$\n\\[\ng=h\n\\] End.");
        assert_eq!(
            html,
            prose("Start $a+b$ and $c+d$.\n$$\\frac{e}{f}$$\n$$g=h$$ End.")
        );
        assert_eq!(html.matches("display=\"inline\"").count(), 2);
        assert_eq!(html.matches("display=\"block\"").count(), 2);
        assert!(html.contains("<mfrac><mi>e</mi><mi>f</mi></mfrac>"));
        assert_eq!(
            prose(r"$a$$b$$$c$$$d$\[e\]\(f\)"),
            ["$a$", "$b$", "$$c$$", "$d$", "$$e$$", "$f$"]
                .map(prose)
                .join("")
        );
    }

    #[test]
    fn literal_delimiters_and_code_stay_out_of_math() {
        let html = prose(
            r"Cost \$5. \\(x\\) \\[y\\] \texttt{m\_1 $x$ \[x\] <tag>} \verb|$$y$$ \(z\)| \\$t$.",
        );
        assert_eq!(html.matches("<math ").count(), 1);
        assert!(html.contains(r"Cost $5. \\(x\\) \\[y\\]"));
        assert!(html.contains(r"<code>m_1 $x$ \[x\] &lt;tag&gt;</code>"));
        assert!(html.contains(r"<code>$$y$$ \(z\)</code>"));
        assert!(html.contains("<mi>t</mi>"));
        assert_eq!(prose(r"\(\text{price \$5}\)"), prose(r"$\text{price \$5}$"));
    }

    #[test]
    fn unmatched_and_unsupported_delimiters_do_not_hide_other_math() {
        assert_eq!(prose(r"missing \(x < y\"), r"missing \(x &lt; y\");
        assert_eq!(prose(r"\[x\) and \(y\]"), r"\[x\) and \(y\]");
        let html = prose(r"\(bad \(x\) \[bad $y$ $$bad \[z\] \[\unknown{<script>}\]");
        assert_eq!(html.matches("<math ").count(), 3);
        assert_eq!(html.matches("flx-tex-fallback").count(), 1);
        assert!(html.contains(r"\[\unknown{&lt;script&gt;}\]"));
        assert!(!html.contains("<script>"));
    }

    #[test]
    fn grouped_scripts_in_the_stvk_paper() {
        let html = prose(r"The weight $e^{zt}$ gives $k w_i^2$ and $h_{k,\nu}$.");
        assert_eq!(html.matches("<math ").count(), 3);
        assert!(html.contains("<msup><mi>e</mi><mrow><mi>z</mi><mi>t</mi></mrow></msup>"));
        assert!(html.contains("<msubsup><mi>w</mi><mi>i</mi><mn>2</mn></msubsup>"));
        assert!(html.contains("<msub><mi>h</mi><mrow><mi>k</mi><mo>,</mo><mi>ν</mi>"));
        assert_eq!(prose("$w^2_i$"), prose("$w_i^2$"));
        assert!(prose("$x^23$").contains("<msup><mi>x</mi><mn>2</mn></msup><mn>3</mn>"));
    }

    #[test]
    fn mathematical_commands_come_from_declarations() {
        let mut lex = RenderLexicon::parse("operator\tnorm\t1\t<mi>old</mi><x1/>\n");
        let src = r"$\norm{x}$, $\inter$, $\dom{X}$, $\abs{y}$, $\ON$";
        lex.index_templates("M", &[]);
        let text = render_narrative_text(src, &lex);
        assert_eq!(text.matches("flx-tex-fallback").count(), 5, "{text}");
        let entries = crate::json::parse_json(r#"[{"module":"M","cat":"operator","m":"size",
            "arity":1,"command":"norm","template":"<mi>N</mi><x1/>"}]"#).unwrap();
        lex.index_templates("M", entries.as_array().unwrap());
        let html = render_narrative_text(r"$\norm{x}$, $\norm y$", &lex);
        assert_eq!(html.matches("<mi>N</mi>").count(), 2, "{html}");
        assert!(!html.contains("old") && !html.contains('‖'));
    }

    #[test]
    fn projections_do_not_swallow_tex_operands_and_scripts_stay_on_the_sign() {
        let mut lex = RenderLexicon::default();
        let rules = crate::json::parse_json(r#"[
            {"module":"A","cat":"structop","m":"ord","arity":1,"command":"leq","template":"<msub><mo>≼</mo><x1/></msub>"},
            {"module":"A","cat":"operator","m":"product","arity":2,"infix":"times","template":"<x2/><mo>⊙</mo><x1/>"}
        ]"#).unwrap();
        lex.index_templates("A", rules.as_array().unwrap());
        let s = render_narrative_text(r"$a\leq b$, $a\leq(c+d)$, $x\leq[P]y$, $X\times_S Y$, $X\times Y$", &lex);
        assert_eq!(s.matches("<mo>≤</mo>").count(), 2, "{s}");
        assert!(s.contains("<msub><mo>≼</mo><mi>P</mi>"), "{s}");
        assert!(s.contains("<msub><mo>×</mo><mi>S</mi>"), "{s}");
        assert!(s.contains("<mi>Y</mi><mo>⊙</mo><mi>X</mi>"), "{s}");
        assert!(!s.contains("flx-tex-fallback"));
    }

    #[test]
    fn indexed_operators_use_their_declared_owner_and_argument_slots() {
        let mut lex = RenderLexicon::default();
        let rules = crate::json::parse_json(r#"[
            {"module":"A","cat":"operator","m":"zero","arity":1,"indexed":"unitDemo","template":"<msub><mn>0</mn><x1/></msub>"},
            {"module":"A","cat":"operator","m":"act","arity":2,"indexed":"actDemo","template":"<x2/><mo>∈</mo><x1/>"},
            {"module":"A","cat":"operator","m":"pair","arity":3,"indexed":"pairDemo","template":"<x3/><msub><mo>⊗</mo><x1/></msub><x2/>"}
        ]"#).unwrap();
        lex.index_templates("A", rules.as_array().unwrap());
        let s = render_narrative_text(r"$\pairDemo[M](f(x,y),\actDemo[N](\unitDemo[P]))$", &lex);
        assert!(s.contains("<msub><mn>0</mn><mi>P</mi>") && s.contains("<mo>∈</mo><mi>N</mi>"), "{s}");
        assert!(s.contains("<msub><mo>⊗</mo><mi>M</mi>") && s.contains("<mi>f</mi>"), "{s}");
        assert!(s.find('∈') < s.find('⊗') && s.find('⊗') < s.find("<mi>f</mi>"));
        let set = render_narrative_text(r"$\pairDemo[M](\{x,y\},z)$", &lex);
        assert!(set.contains("<mo>⊗</mo>") && !set.contains("flx-tex-fallback"), "{set}");
        for src in [r"$\pairDemo[M](x)$", r"$\actDemo[R](x,y)$", r"$\pairDemo[M](x,)$",
            r"$\unitDemo[]$", r"$\pairDemo{M}{x}{y}$", r"$\pairDemo[M](f(x,y],z)$"] {
            assert!(render_narrative_text(src, &lex).contains("flx-tex-fallback"), "{src}");
        }
        lex.select_prose_scope("B", &Default::default());
        assert!(render_narrative_text(r"$\unitDemo[M]$", &lex).contains("flx-tex-fallback"));
    }

    #[test]
    fn typed_syntax_uses_only_the_exported_language_templates() {
        let mut lex = RenderLexicon::default();
        lex.index_templates("builtin", &[]);
        for src in [r"$\Apply{F}{x}$", r"$\fun{x}{x}$", r"$\Set$", r"$\Prop$"] {
            let html = render_narrative_text(src, &lex);
            assert!(html.contains("flx-tex-fallback") && html.contains(src), "{html}");
        }
        let rules = crate::json::parse_json(r#"[
            {"module":"builtin","cat":"operator","m":"Apply","arity":2,"command":"Apply","template":"<x2/><mo>⊳</mo><x1/>"},
            {"module":"builtin","cat":"operator","m":"fun","arity":2,"command":"fun","template":"<x1/><mo>↦</mo><x2/>"},
            {"module":"builtin","cat":"const","m":"Set","arity":0,"command":"Set","template":"<mi>S</mi>"},
            {"module":"builtin","cat":"const","m":"Prop","arity":0,"command":"Prop","template":"<mi>P</mi>"}
        ]"#).unwrap();
        lex.index_templates("builtin", rules.as_array().unwrap());
        let html = render_narrative_text(r"$\fun{x:\Set}{\Apply{F}{x}}:\Prop$", &lex);
        assert!(!html.contains("flx-tex-fallback"), "{html}");
        assert!(html.contains("<mi>S</mi>") && html.contains("<mi>P</mi>"));
        assert!(html.contains("<mo>↦</mo>") && html.contains("<mi>x</mi><mo>⊳</mo><mi>F</mi>"));
    }

    #[test]
    fn explicit_owner_selects_the_unary_projection_in_prose() {
        let mut lex = RenderLexicon::default();
        let entries = crate::json::parse_json(r#"[
            {"module":"builtin","cat":"structop","m":"field","arity":0,"command":"field","template":"<mi>k</mi>"},
            {"module":"builtin","cat":"structop","m":"field","arity":1,"command":"field","template":"<msub><mi>F</mi><x1/></msub>"}
        ]"#).unwrap();
        lex.index_templates("builtin", entries.as_array().unwrap());
        let text = render_narrative_text(r"$\field$ and $\field[X]$", &lex);
        assert_eq!(text.matches("<mi>k</mi>").count(), 1);
        assert!(text.contains("<msub><mi>F</mi>") && text.contains("<mi>X</mi>"), "{text}");
        assert!(!text.contains("<mo>[") && !text.contains("flx-tex-fallback"));
    }

    #[test]
    fn infix_uses_the_declared_slots_and_respects_grouping_and_visibility() {
        let mut lex = RenderLexicon::default();
        for owner in ["A", "B"] {
            let entries = crate::json::parse_json(&r#"[
                {"module":"OWNER","cat":"operator","m":"ordered","arity":2,"infix":"swap","template":"<x2/><mo>≺</mo><x1/>"}
            ]"#.replace("OWNER", owner)).unwrap();
            lex.index_templates(owner, entries.as_array().unwrap());
        }
        assert!(render_narrative_text(r"$X\swap Y$", &lex).contains("flx-tex-fallback"));
        lex.select_prose_scope("A", &Default::default());
        let html = render_narrative_text(r"$z=X^2\swap\{y\}$ and $f(x)\swap (a\swap b)$", &lex);
        assert_eq!(html.matches("<mo>≺</mo>").count(), 3, "{html}");
        assert!(html.contains("<mo>}</mo></mrow><mo>≺</mo><msup>"), "{html}");
        assert!(html.contains("<mi>b</mi><mo>≺</mo><mi>a</mi>"), "{html}");
        assert!(!html.contains("flx-tex-fallback"));
        for src in [r"$\swap{x}{y}$", r"$a\swap b\swap c$", r"$x\swap$"] {
            assert!(render_narrative_text(src, &lex).contains("flx-tex-fallback"));
        }
    }

    #[test]
    fn integral_and_infinity_are_not_membership() {
        let html = prose(r"$x\in A\cap B$, $f\in C^\infty(U)$, $\int_0^R r\sinh(kr)\,dr$.");
        assert_eq!(html.matches("<mo>∈</mo>").count(), 2);
        assert!(html.contains("<mo>∩</mo>"));
        assert!(html.contains("<msup><mi>C</mi><mi>∞</mi>"));
        assert!(html.contains("<msubsup><mo>∫</mo><mn>0</mn><mi>R</mi>"));
        assert!(html.contains("<mi mathvariant=\"normal\">sinh</mi>"));
        assert!(html.contains("<mspace "));
        assert!(!html.contains('\\'));
    }

    #[test]
    fn nested_fraction_root_and_sum() {
        let html = prose(r"$$\sum_{j=0}^k \frac{\sqrt[3]{1+x^2}}{j!}+\frac12$$");
        assert_eq!(html.matches("<math ").count(), 1);
        assert!(html.contains("display=\"block\""));
        assert!(html.contains("<msubsup><mo>∑</mo><mrow>"));
        assert!(html.contains("<mfrac><mroot><mrow>"));
        assert!(html.contains("</mrow><mn>3</mn></mroot>"));
        assert!(html.contains("<mfrac><mn>1</mn><mn>2</mn></mfrac>"));
    }

    #[test]
    fn unicode_and_tex_in_one_paragraph() {
        let html = prose(r"$H = FᵀF − I$, $∂ⱼg$, $wᵢ²$, $e⁻ᵏᵗ$, $P′$, $\mathbb{R}^3$.");
        assert!(html.contains("<msup><mi>F</mi>"));
        assert!(html.contains("<msub><mo>∂</mo>"));
        assert!(html.contains("<msubsup><mi>w</mi>"));
        assert!(html.contains("<msup><mi>e</mi><mrow><mo>−</mo><mi>k</mi><mi>t</mi>"));
        assert!(html.contains("<msup><mi>P</mi><mo>′</mo>"));
        assert!(html.contains("<msup><mi>ℝ</mi><mn>3</mn>"));
    }

    #[test]
    fn felix_macros_use_the_active_lexicon() {
        let mut lex = RenderLexicon::parse(concat!(
            "operator\treal_vectors\t1\t<msup><mi>ℝ</mi><x1/></msup>\n",
            "structop\tcarrier\t1\t<mi>car</mi><mo>(</mo><x1/><mo>)</mo>\n",
            "const\tRealField\t0\t<mi>ℝ</mi>\n",
            "relation\treal_le_infix\t0\t<mo>≤</mo>\n",
        ));
        let nodes = crate::json::parse_json(r#"[{"t":"math","c":[
            {"t":"hint","head":true,"cat":"operator","fallback":"realVectors","m":"real_vectors","a":[[]]},
            {"t":"hint","head":true,"cat":"relation","fallback":"realLe","m":"real_le_infix","a":[]}
        ]}]"#).unwrap();
        lex.index_prose_names(nodes.as_array().unwrap());
        let html = render_narrative_text(
            r"$v\in\realVectors{3}$, $x\realLe y$, $\carrier[\RealField]$.",
            &lex,
        );
        assert!(html.contains("<msup><mi>ℝ</mi><mn>3</mn></msup>"));
        assert!(html.contains("<mo>≤</mo>"));
        assert!(html.contains("<mi>car</mi><mo>(</mo><mrow><mi>ℝ</mi>"));
        assert!(!html.contains("data-ref"));
    }

    #[test]
    fn indexed_operator_distinguishes_nested_commas() {
        let mut lex = RenderLexicon::parse(
            "operator\tvector_addition\t3\t<x2/><msub><mo>+</mo><x1/></msub><x3/>\n",
        );
        let nodes = crate::json::parse_json(
            r#"[{"t":"hint","head":true,"cat":"operator",
            "fallback":"vectorAdd [ ] ( , )","m":"vector_addition","a":[[],[],[]]}]"#,
        )
        .unwrap();
        lex.index_prose_names(nodes.as_array().unwrap());
        let html = render_narrative_text(r"$\vectorAdd[N](B(x,y),z)$", &lex);
        assert!(html.contains(
            r#"<mo>,</mo><mi>y</mi><mo stretchy="false">)</mo></mrow><msub><mo>+</mo><mi>N</mi></msub><mi>z</mi>"#
        ));
    }

    #[test]
    fn intervals_and_sentence_punctuation_survive_inline_math() {
        let lex = RenderLexicon::parse("const\tRealField\t0\t<mi>ℝ</mi>\n");
        let html = render_narrative_text(r"On $\RealField[0,1]$, take ($x$). Then $$y$$.", &lex);
        assert!(html.contains(r#"<mi>ℝ</mi></mrow><mo stretchy="false">[</mo>"#));
        assert!(html.contains("</math>,</span>"));
        assert!(html.contains("</math>).</span> Then "));
        assert!(html.ends_with("</math>."));
    }

    #[test]
    fn respects_prose_escapes_and_formatting() {
        let html = prose(r"Cost \$5. \emph{For $x<2$} write $\text{price \$5 \& tax}$. \ref{abc}.");
        assert_eq!(html.matches("<math ").count(), 2);
        assert!(html.contains("Cost $5. <em>For <math "));
        assert!(html.contains("<mo>&lt;</mo><mn>2</mn></math></em>"));
        assert!(html.contains("<mtext>price $5 &amp; tax</mtext>"));
        assert!(html.contains("<code>abc</code>"));
        assert_eq!(prose("unclosed $x < y"), "unclosed $x &lt; y");
        assert_eq!(prose("unclosed $$x"), "unclosed $$x");
    }

    #[test]
    fn malformed_math_is_local_and_escaped() {
        let html = prose(r"$\unknown{<script>}$, $\frac{1}$, $x__2$, then $z^3$.");
        assert_eq!(html.matches("flx-tex-fallback").count(), 3);
        assert!(html.contains(r"$\unknown{&lt;script&gt;}$"));
        assert!(!html.contains("<script>"));
        assert!(html.contains("<msup><mi>z</mi><mn>3</mn>"));
        let html = prose(r"$\text{<img src=x onerror=x>}$ and $<x&y>$");
        assert!(!html.contains("<img"));
        assert!(html.contains("&lt;img"));
        assert!(html.contains("&amp;"));
        let deep = format!("{}{}x$", "$", r"\sqrt".repeat(100));
        assert!(prose(&deep).contains("flx-tex-fallback"));
    }
}
