//! Structural LaTeX source scanner mirroring `Felix.Source.Scan`.
//!
//! Scans UTF-8 Felix `.tex` sources, extracts the contiguous top-level
//! `\import{...}` block, skips prose and comments outside formal environments
//! (while observing physical-line `%!` syntax pragmas), and tokenizes each
//! top-level formal environment into a chunk of `Located<Token>`.

use crate::abstract_ast::Associativity;
use crate::adapt::SourceFixity;
use crate::location::{Located, Location, SourceDescriptor};
use crate::token::{canonical_variable_control_word, encode_variable_token, Token};

pub const TOP_LEVEL_ENVIRONMENTS: [&str; 18] = [
    "definition",
    "theorem",
    "lemma",
    "axiom",
    "proof",
    "corollary",
    "proposition",
    "classification",
    "claim",
    "abbreviation",
    "datatype",
    "recursive-definition",
    "inductive",
    "signature",
    "struct",
    "instance",
    "construction",
    "composition",
];

pub const SUB_ENVIRONMENTS: [&str; 4] = ["enumerate", "itemize", "subproof", "byCase"];

const FORMAL_SYMBOLS: &str = ".,:;!?@=≠+-/|^_><≤≥*&≈⊂⊃⊆⊇∈“”‘’";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScanError {
    pub location: Location,
    pub message: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerificationScan {
    pub imports: Vec<Located<String>>,
    pub chunks: Vec<Vec<Located<Token>>>,
    pub chunk_fixities: Vec<Option<SourceFixity>>,
}

/// Half-open UTF-8 byte range in the original input (including any BOM).
/// Token starts are absolute byte offsets, with the closing tag last. The
/// exclusive end position uses the scanner's one-based Unicode coordinates.
#[derive(Debug)]
pub struct ChunkSpan {
    pub range: std::ops::Range<usize>,
    pub token_starts: Vec<usize>,
    pub end_line: usize,
    pub end_column: usize,
}

impl VerificationScan {
    /// Reattach source ranges with one forward cursor. Only presentation
    /// consumers need token byte offsets, so do not retain them in the scan.
    pub fn chunk_spans<'a>(
        &'a self,
        input: &'a str,
    ) -> impl Iterator<Item = Result<ChunkSpan, String>> + 'a {
        let mut scanner = Scanner::new(SourceDescriptor::anonymous(), input);
        self.chunks.iter().map(move |chunk| {
            let [first, .., last] = chunk.as_slice() else {
                return Err("incomplete verification chunk".into());
            };
            if !matches!((&first.value, &last.value), (Token::BeginEnv(a), Token::EndEnv(b)) if a == b) {
                return Err(format!("mismatched environment at {}", last.location));
            }
            scanner.advance_to(&first.location)?;
            let start = input.len() - scanner.rest().len();
            let opening = scanner.consume_boundary(first)?;
            let mut token_starts = Vec::with_capacity(chunk.len());
            token_starts.push(start);
            for token in &chunk[1..] {
                scanner.advance_to(&token.location)?;
                token_starts.push(input.len() - scanner.rest().len());
            }
            if scanner.consume_boundary(last)? != opening {
                return Err(format!("mismatched environment at {}", last.location));
            }
            Ok(ChunkSpan {
                range: start..input.len() - scanner.rest().len(),
                token_starts,
                end_line: scanner.line,
                end_column: scanner.column,
            })
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Frame {
    TopText,
    SubEnv {
        env: String,
        opened: Location,
    },
    Math {
        env: String,
        closer: &'static str,
        opened: Location,
    },
    EmbeddedText {
        brace_depth: usize,
        opened: Location,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TopLevelBoundary<'a> {
    Begin(&'a str),
    End(&'a str),
}

// A starred theorem is still a claim. Keep the actual spelling for matching
// the closing tag, and normalize only the token passed to the grammar.
fn formal_name(env: &str) -> &str {
    env.strip_suffix('*').unwrap_or(env)
}

#[derive(Clone)]
struct Scanner<'a> {
    source: SourceDescriptor,
    input: &'a str,
    bytes: &'a [u8],
    offset: usize,
    line: usize,
    column: usize,
}

impl<'a> Scanner<'a> {
    fn new(source: SourceDescriptor, input: &'a str) -> Self {
        let input = input.strip_prefix('\u{FEFF}').unwrap_or(input);
        Self {
            source,
            input,
            bytes: input.as_bytes(),
            offset: 0,
            line: 1,
            column: 1,
        }
    }

    #[inline]
    fn loc(&self) -> Location {
        Location::new(self.source.clone(), self.line, self.column)
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.offset >= self.bytes.len()
    }

    #[inline]
    fn rest(&self) -> &'a str {
        &self.input[self.offset..]
    }

    #[inline]
    fn peek_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump_char(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.offset += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        Some(ch)
    }

    fn starts_with(&self, s: &str) -> bool {
        self.rest().starts_with(s)
    }

    fn advance_to(&mut self, loc: &Location) -> Result<(), String> {
        let target = (loc.line, loc.column);
        while (self.line, self.column) < target && self.bump_char().is_some() {}
        if (self.line, self.column) != target {
            return Err(format!("unreachable source position at {loc}"));
        }
        Ok(())
    }

    fn consume_boundary(&mut self, token: &Located<Token>) -> Result<&'a str, String> {
        if let Some((boundary, span)) =
            self.match_top_level_boundary().map_err(|err| err.message)?
        {
            match (boundary, &token.value) {
                (TopLevelBoundary::Begin(actual), Token::BeginEnv(expected))
                | (TopLevelBoundary::End(actual), Token::EndEnv(expected))
                    if formal_name(actual) == expected && self.consume_literal(span) =>
                {
                    return Ok(actual);
                }
                _ => {}
            }
        }
        Err(format!("source differs from scan at {}", token.location))
    }

    fn consume_literal(&mut self, s: &str) -> bool {
        if self.starts_with(s) {
            for ch in s.chars() {
                self.offset += ch.len_utf8();
                if ch == '\n' {
                    self.line += 1;
                    self.column = 1;
                } else {
                    self.column += 1;
                }
            }
            true
        } else {
            false
        }
    }

    fn reject_nul_bytes(source: &SourceDescriptor, input: &str) -> Result<(), ScanError> {
        if let Some(pos) = input.as_bytes().iter().position(|&b| b == 0) {
            let mut line = 1usize;
            let mut col = 1usize;
            for ch in input[..pos].chars() {
                if ch == '\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
            }
            return Err(ScanError {
                location: Location::new(source.clone(), line, col),
                message: "ASCII NUL (0x00) is disallowed in Felix source".to_string(),
            });
        }
        Ok(())
    }

    fn inline_comment_error(&self) -> ScanError {
        ScanError {
            location: self.loc(),
            message: r"% must be the first non-whitespace character on a physical line. Move the comment to its own line or use \% for a literal percent sign.".into(),
        }
    }

    /// All comment consumers, including boundary lookahead, use this rule.
    /// A backslash escape is consumed as a pair by the enclosing lexer.
    /// Leave the newline to that lexer, just like Felix.Source.Scan.skipComment.
    fn scan_comment(&mut self) -> Result<Option<(Location, SourceFixity)>, ScanError> {
        debug_assert_eq!(self.peek_char(), Some('%'));
        let before = &self.input[..self.offset];
        let indent = before.rsplit_once('\n').map_or(before, |(_, line)| line);
        if !indent.trim().is_empty() {
            return Err(self.inline_comment_error());
        }
        let start = self.offset;
        let location = self.loc();
        while self.peek_char().is_some_and(|ch| ch != '\n') {
            self.bump_char();
        }
        let mut line = &self.input[start..self.offset];
        if !self.is_eof() {
            line = line.strip_suffix('\r').unwrap_or(line);
        }
        if line.starts_with("%!") {
            let fixity = Self::parse_syntax_pragma_strict(line, location.clone())?;
            return Ok(Some((location, fixity)));
        }
        if line.contains('\r') {
            return Err(ScanError {
                location,
                message: "lone carriage return inside comment".into(),
            });
        }
        Ok(None)
    }

    fn parse_syntax_pragma_strict(
        line: &str,
        location: Location,
    ) -> Result<SourceFixity, ScanError> {
        if line.contains('\r') {
            return Err(ScanError {
                location,
                message: "lone carriage return inside syntax pragma".to_string(),
            });
        }
        let rest = line.strip_prefix("%!").ok_or_else(|| ScanError {
            location: location.clone(),
            message: "expected syntax pragma prefix %!".to_string(),
        })?;
        let mut chars = rest.chars();
        match chars.next() {
            None => {
                return Err(ScanError {
                    location,
                    message: "missing syntax pragma keyword".to_string(),
                });
            }
            Some(c) if c != ' ' && c != '\t' => {
                return Err(ScanError {
                    location,
                    message: "expected horizontal space after %!".to_string(),
                });
            }
            Some(_) => {}
        }
        let after_prefix = rest.trim_start_matches([' ', '\t']);
        if after_prefix.is_empty() {
            return Err(ScanError {
                location,
                message: "missing syntax pragma keyword".to_string(),
            });
        }
        let kw_end = after_prefix.find([' ', '\t']).unwrap_or(after_prefix.len());
        let keyword = &after_prefix[..kw_end];
        let assoc = match keyword {
            "infixl" => Associativity::LeftAssoc,
            "infixr" => Associativity::RightAssoc,
            "infix" => Associativity::NonAssoc,
            other => {
                return Err(ScanError {
                    location,
                    message: format!("unknown syntax pragma keyword {other:?}"),
                });
            }
        };
        let after_kw = after_prefix[kw_end..].trim_start_matches([' ', '\t']);
        if after_kw.is_empty() {
            return Err(ScanError {
                location,
                message: "missing syntax pragma level".to_string(),
            });
        }
        let lvl_end = after_kw.find([' ', '\t']).unwrap_or(after_kw.len());
        let lvl_str = &after_kw[..lvl_end];
        if !lvl_str.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ScanError {
                location,
                message: "syntax pragma level must use ASCII decimal digits".to_string(),
            });
        }
        let trailing = after_kw[lvl_end..].trim_start_matches([' ', '\t']);
        if !trailing.is_empty() {
            return Err(ScanError {
                location,
                message: "unexpected trailing syntax pragma content".to_string(),
            });
        }
        let level: usize = lvl_str.parse().map_err(|_| ScanError {
            location: location.clone(),
            message: "syntax pragma level must be between 0 and 7".to_string(),
        })?;
        if level <= 7 {
            Ok(SourceFixity { assoc, level })
        } else {
            Err(ScanError {
                location,
                message: "syntax pragma level must be between 0 and 7".to_string(),
            })
        }
    }

    fn scan_comment_rejecting_pragma(&mut self) -> Result<(), ScanError> {
        if let Some((loc, _)) = self.scan_comment()? {
            return Err(ScanError {
                location: loc,
                message: "syntax pragma is not allowed here".to_string(),
            });
        }
        Ok(())
    }

    fn skip_formal_whitespace(
        &mut self,
        chunk_fixity: &mut Option<(Location, SourceFixity)>,
    ) -> Result<(), ScanError> {
        loop {
            if self.is_eof() {
                break;
            }
            if self.peek_char() == Some('%') {
                if let Some((loc, fixity)) = self.scan_comment()? {
                    if let Some((first_loc, _)) = chunk_fixity.as_ref() {
                        return Err(ScanError {
                            location: loc,
                            message: format!(
                                "duplicate syntax pragma (first pragma at {}:{})",
                                first_loc.line, first_loc.column
                            ),
                        });
                    }
                    *chunk_fixity = Some((loc, fixity));
                }
                continue;
            }
            if self.starts_with("\\ ")
                || self.starts_with("\\,")
                || self.starts_with("\\;")
                || self.starts_with("\\:")
                || self.starts_with("\\!")
                || self.starts_with("\\\\")
            {
                self.bump_char();
                self.bump_char();
                continue;
            }
            if let Some(ch) = self.peek_char() {
                // Tabs and other indentation may precede a comment even
                // where they are not legal separators in a formula.
                if ch.is_whitespace() && !matches!(ch, ' ' | '\n' | '\r') {
                    let indent = self
                        .rest()
                        .trim_start_matches(|c: char| c.is_whitespace() && c != '\n');
                    if indent.starts_with('%') {
                        self.consume_literal(&self.rest()[..self.rest().len() - indent.len()]);
                        continue;
                    }
                }
                // Match Haskell `Scan.hs:1564`: only `' '`, `'\n'`, `'\r'` are formal whitespace.
                if matches!(ch, ' ' | '\n' | '\r') {
                    self.bump_char();
                    continue;
                }
            }
            break;
        }
        Ok(())
    }

    fn scan_braced_plain_text(&mut self, what: &str) -> Result<String, ScanError> {
        let open_loc = self.loc();
        if !self.consume_literal("{") {
            return Err(ScanError {
                location: open_loc,
                message: format!("expected '{{' in {what}"),
            });
        }
        let start = self.offset;
        while let Some(ch) = self.peek_char() {
            match ch {
                '}' => {
                    let value = &self.input[start..self.offset];
                    self.bump_char();
                    return Ok(value.to_string());
                }
                '{' | '%' | '\n' | '\r' | '\0' => {
                    return Err(ScanError {
                        location: self.loc(),
                        message: format!("unexpected character {ch:?} inside {what}"),
                    });
                }
                _ => {
                    self.bump_char();
                }
            }
        }
        Err(ScanError {
            location: open_loc,
            message: format!("unclosed '{{' in {what}"),
        })
    }

    fn scan_braced_marker_list(&mut self, what: &str) -> Result<String, ScanError> {
        let open_loc = self.loc();
        if !self.consume_literal("{") {
            return Err(ScanError {
                location: open_loc,
                message: format!("expected '{{' in {what}"),
            });
        }
        let mut out = String::new();
        while let Some(ch) = self.peek_char() {
            if self.match_top_level_boundary()?.is_some() {
                return Err(ScanError {
                    location: self.loc(),
                    message: format!("unexpected top-level environment boundary inside {what}"),
                });
            }
            match ch {
                '}' => {
                    self.bump_char();
                    return Ok(out);
                }
                '%' => {
                    self.scan_comment_rejecting_pragma()?;
                    out.push(' ');
                }
                c if c.is_ascii_alphanumeric() || c == '_' || c == ',' || c.is_whitespace() => {
                    self.bump_char();
                    out.push(c);
                }
                _ => {
                    return Err(ScanError {
                        location: self.loc(),
                        message: format!("unexpected character {ch:?} inside {what}"),
                    });
                }
            }
        }
        Err(ScanError {
            location: open_loc,
            message: format!("unclosed '{{' in {what}"),
        })
    }

    fn scan_bracket_marker_list(&mut self, what: &str) -> Result<String, ScanError> {
        let open_loc = self.loc();
        if !self.consume_literal("[") {
            return Err(ScanError {
                location: open_loc,
                message: format!("expected '[' in {what}"),
            });
        }
        let mut out = String::new();
        while let Some(ch) = self.peek_char() {
            if self.match_top_level_boundary()?.is_some() {
                return Err(ScanError {
                    location: self.loc(),
                    message: format!("unexpected top-level environment boundary inside {what}"),
                });
            }
            match ch {
                ']' => {
                    self.bump_char();
                    return Ok(out);
                }
                '%' => {
                    self.scan_comment_rejecting_pragma()?;
                    out.push(' ');
                }
                c if c.is_ascii_alphanumeric() || c == '_' || c == ',' || c.is_whitespace() => {
                    self.bump_char();
                    out.push(c);
                }
                _ => {
                    return Err(ScanError {
                        location: self.loc(),
                        message: format!("unexpected character {ch:?} inside {what}"),
                    });
                }
            }
        }
        Err(ScanError {
            location: open_loc,
            message: format!("unclosed '[' in {what}"),
        })
    }

    fn scan_hyperref_display_text(&mut self) -> Result<(), ScanError> {
        let open_loc = self.loc();
        if !self.consume_literal("{") {
            return Err(ScanError {
                location: open_loc,
                message: "expected '{' after \\hyperref[...]".to_string(),
            });
        }
        let mut brace_depth = 1usize;
        let mut saw_content = false;
        while let Some(ch) = self.peek_char() {
            if self.match_top_level_boundary()?.is_some() {
                return Err(ScanError {
                    location: self.loc(),
                    message: "unexpected top-level environment boundary inside \\hyperref{...}"
                        .to_string(),
                });
            }
            match ch {
                '\\' => {
                    self.bump_char();
                    if self.peek_char().is_some() {
                        self.bump_char();
                    }
                    saw_content = true;
                }
                '%' => {
                    self.scan_comment_rejecting_pragma()?;
                }
                '\0' => {
                    return Err(ScanError {
                        location: self.loc(),
                        message: "unexpected NUL character inside \\hyperref{...}".to_string(),
                    });
                }
                '{' => {
                    self.bump_char();
                    brace_depth += 1;
                    saw_content = true;
                }
                '}' => {
                    self.bump_char();
                    brace_depth -= 1;
                    if brace_depth == 0 {
                        if !saw_content {
                            return Err(ScanError {
                                location: open_loc,
                                message: "empty display text in \\hyperref[...]{}".to_string(),
                            });
                        }
                        return Ok(());
                    }
                    saw_content = true;
                }
                _ => {
                    self.bump_char();
                    saw_content = true;
                }
            }
        }
        Err(ScanError {
            location: open_loc,
            message: "unclosed '{' in \\hyperref[...]{...}".to_string(),
        })
    }

    fn scan_symbol_run(&mut self) -> String {
        let mut sym = String::new();
        while let Some(ch) = self.peek_char() {
            if FORMAL_SYMBOLS.contains(ch) {
                sym.push(ch);
                self.bump_char();
            } else {
                break;
            }
        }
        sym
    }

    fn scan_bracket_text(&mut self) -> Result<String, ScanError> {
        let open_loc = self.loc();
        if !self.consume_literal("[") {
            return Err(ScanError {
                location: open_loc,
                message: "expected '['".to_string(),
            });
        }
        let mut out = String::new();
        let mut brace_depth = 0usize;
        while let Some(ch) = self.peek_char() {
            if self.match_top_level_boundary()?.is_some() {
                return Err(ScanError {
                    location: self.loc(),
                    message: "unexpected top-level environment boundary inside [...]".to_string(),
                });
            }
            match ch {
                '\\' => {
                    self.bump_char();
                    out.push('\\');
                    if let Some(next) = self.bump_char() {
                        out.push(next);
                    }
                }
                '%' => return Err(self.inline_comment_error()),
                '\n' | '\r' | '\0' => {
                    return Err(ScanError {
                        location: self.loc(),
                        message: format!("unexpected character {ch:?} inside [...]"),
                    });
                }
                '{' => {
                    self.bump_char();
                    brace_depth += 1;
                    out.push('{');
                }
                '}' => {
                    if brace_depth == 0 {
                        return Err(ScanError {
                            location: self.loc(),
                            message: "unmatched '}' inside [...]".to_string(),
                        });
                    }
                    self.bump_char();
                    brace_depth -= 1;
                    out.push('}');
                }
                ']' if brace_depth == 0 => {
                    self.bump_char();
                    return Ok(out);
                }
                _ => {
                    self.bump_char();
                    out.push(ch);
                }
            }
        }
        Err(ScanError {
            location: open_loc,
            message: "unclosed '['".to_string(),
        })
    }

    fn scan_control_word(&mut self) -> String {
        let mut name = String::new();
        while let Some(ch) = self.peek_char() {
            if ch.is_ascii_alphabetic() {
                name.push(ch);
                self.bump_char();
            } else {
                break;
            }
        }
        name
    }

    fn is_valid_portable_marker(s: &str) -> bool {
        let mut chars = s.chars();
        chars.next().is_some_and(|c| c.is_ascii_alphabetic())
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    }

    fn parse_marker_list(raw: &str, loc: Location) -> Result<Vec<String>, ScanError> {
        let mut markers = Vec::new();
        for part in raw.split(',') {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                return Err(ScanError {
                    location: loc,
                    message: "empty marker in reference list".to_string(),
                });
            }
            if !Self::is_valid_portable_marker(trimmed) {
                return Err(ScanError {
                    location: loc,
                    message: format!(
                        "invalid reference marker {trimmed:?}: markers must match [A-Za-z][A-Za-z0-9_]*"
                    ),
                });
            }
            markers.push(trimmed.to_string());
        }
        if markers.is_empty() {
            return Err(ScanError {
                location: loc,
                message: "empty reference marker list".to_string(),
            });
        }
        Ok(markers)
    }

    fn scan_variable_suffix(&mut self) -> Result<(Option<String>, usize), ScanError> {
        // A subscript is one alphanumeric scalar, or a nonempty braced
        // alphanumeric/prime sequence (optionally introduced by `\text`).
        if self.peek_char() == Some('_') {
            let suffix_loc = self.loc();
            self.bump_char();
            let text_suffix = self.consume_literal("\\text");
            let mut sub = String::new();
            if text_suffix || self.peek_char() == Some('{') {
                if !self.consume_literal("{") {
                    return Err(ScanError {
                        location: suffix_loc,
                        message: "expected '{' after variable subscript \\text".to_string(),
                    });
                }
                loop {
                    match self.peek_char() {
                        Some('}') if !sub.is_empty() => {
                            self.bump_char();
                            break;
                        }
                        Some(ch) if ch.is_alphanumeric() || ch == '\'' => {
                            self.bump_char();
                            sub.push(ch);
                        }
                        _ => {
                            return Err(ScanError {
                                location: self.loc(),
                                message: "variable subscript must be a nonempty sequence of letters, digits or primes".to_string(),
                            });
                        }
                    }
                }
            } else if let Some(ch) = self.peek_char().filter(|ch| ch.is_alphanumeric()) {
                self.bump_char();
                sub.push(ch);
            } else {
                return Err(ScanError {
                    location: suffix_loc,
                    message: "expected a variable subscript after '_'".to_string(),
                });
            }
            Ok((Some(sub), 0))
        } else {
            // Mutually exclusive subscript vs trailing ticks (`Scan.hs:2060-2072`).
            let mut primes = 0usize;
            while self.peek_char() == Some('\'') {
                self.bump_char();
                primes += 1;
            }
            Ok((None, primes))
        }
    }

    /// Only whitespace and whole comment lines may separate the control
    /// word from its argument. Once the brace opens, an invalid name must
    /// never fall back to prose. Use the same cursor for spans and scanning.
    fn match_top_level_boundary(
        &self,
    ) -> Result<Option<(TopLevelBoundary<'a>, &'a str)>, ScanError> {
        let rest = self.rest();
        let cmd = if rest.starts_with("\\begin") {
            "\\begin"
        } else if rest.starts_with("\\end") {
            "\\end"
        } else {
            return Ok(None);
        };
        let mut cursor = self.clone();
        cursor.consume_literal(cmd);
        if cursor
            .peek_char()
            .is_some_and(|ch| ch.is_ascii_alphabetic())
        {
            return Ok(None); // A longer control word such as \endinput.
        }
        loop {
            match cursor.peek_char() {
                Some('%') => cursor.scan_comment_rejecting_pragma()?,
                Some(ch) if ch.is_whitespace() => {
                    cursor.bump_char();
                }
                _ => break,
            }
        }
        if !cursor.consume_literal("{") {
            return Err(ScanError {
                location: cursor.loc(),
                message: format!("expected a braced environment name after {cmd}"),
            });
        }
        let start = cursor.offset;
        loop {
            match cursor.peek_char() {
                Some('}') if cursor.offset > start => break,
                Some('%') => return Err(ScanError {
                    location: cursor.loc(),
                    message: format!("unexpected '%' inside the environment name in {cmd}{{...}}. Write the entire name together and put comments on separate lines."),
                }),
                Some(ch) if !ch.is_whitespace() && !matches!(ch, '{' | '}' | '\\') => {
                    cursor.bump_char();
                }
                _ => return Err(ScanError {
                    location: cursor.loc(),
                    message: format!("expected a complete, nonempty environment name without whitespace or comments in {cmd}{{...}}"),
                }),
            }
        }
        let env = &self.input[start..cursor.offset];
        if !TOP_LEVEL_ENVIRONMENTS.contains(&formal_name(env)) {
            return Ok(None);
        }
        let boundary = if cmd == "\\begin" {
            TopLevelBoundary::Begin(env)
        } else {
            TopLevelBoundary::End(env)
        };
        Ok(Some((boundary, &self.input[self.offset..=cursor.offset])))
    }

    /// Consume a `\section{...}` / `\subsection{...}` / `\subsubsection{...}`
    /// heading with balanced `{...}` (mirroring `Felix.Source.Scan.scanHeading`),
    /// rolling back to prose if the heading braces are unclosed at EOF.
    fn try_consume_document_heading(&mut self) -> Result<bool, ScanError> {
        let rest = self.rest();
        let prefix = if rest.starts_with("\\subsubsection{") {
            "\\subsubsection{"
        } else if rest.starts_with("\\subsection{") {
            "\\subsection{"
        } else if rest.starts_with("\\section{") {
            "\\section{"
        } else {
            return Ok(false);
        };
        let saved_offset = self.offset;
        let saved_line = self.line;
        let saved_column = self.column;
        self.consume_literal(prefix);
        let mut depth = 1usize;
        while let Some(ch) = self.peek_char() {
            match ch {
                '\\' => {
                    // Headings can quote environments. Check their spelling
                    // without adding those examples to the formal chunks.
                    if let Some((_, span)) = self.match_top_level_boundary()? {
                        self.consume_literal(span);
                        continue;
                    }
                    self.bump_char();
                    if self.peek_char().is_some() {
                        self.bump_char();
                    }
                }
                '%' => {
                    self.scan_comment_rejecting_pragma()?;
                }
                '{' => {
                    self.bump_char();
                    depth += 1;
                }
                '}' => {
                    self.bump_char();
                    depth -= 1;
                    if depth == 0 {
                        return Ok(true);
                    }
                }
                _ => {
                    self.bump_char();
                }
            }
        }
        // Mirror `Scan.hs:2557-2560`: unclosed heading falls back to ordinary prose.
        self.offset = saved_offset;
        self.line = saved_line;
        self.column = saved_column;
        Ok(false)
    }

    fn describe_unclosed_frame(frame: &Frame, boundary: &str) -> String {
        match frame {
            Frame::TopText => format!("unexpected {boundary}"),
            Frame::SubEnv { env, opened } => format!(
                "sub-environment \\begin{{{env}}} opened at {}:{} is not closed before {boundary}; expected \\end{{{env}}}",
                opened.line, opened.column
            ),
            Frame::Math {
                env,
                closer,
                opened,
            } => {
                let kind = if env == "math" {
                    if matches!(*closer, "\\]" | "$$") {
                        "displayed math"
                    } else {
                        "inline math"
                    }
                } else {
                    env.as_str()
                };
                format!(
                    "{kind} opened at {}:{} is not closed before {boundary}; expected '{closer}'",
                    opened.line, opened.column
                )
            }
            Frame::EmbeddedText { opened, .. } => format!(
                "embedded text opened at {}:{} is not closed before {boundary}; expected '}}'",
                opened.line, opened.column
            ),
        }
    }

    fn scan_formal_environment(
        &mut self,
        env: &str,
        opener: &str,
    ) -> Result<(Vec<Located<Token>>, Option<SourceFixity>), ScanError> {
        let open_loc = self.loc();
        assert!(self.consume_literal(opener));
        let name = formal_name(env);

        let mut tokens = vec![Located::new(
            open_loc.clone(),
            Token::BeginEnv(name.to_string()),
        )];
        let mut frames = vec![Frame::TopText];
        let mut chunk_fixity: Option<(Location, SourceFixity)> = None;

        loop {
            self.skip_formal_whitespace(&mut chunk_fixity)?;
            if self.is_eof() {
                if frames.len() > 1 {
                    let inner =
                        Self::describe_unclosed_frame(frames.last().unwrap(), "end of input");
                    return Err(ScanError {
                        location: self.loc(),
                        message: format!(
                            "{inner}; outer \\begin{{{env}}} opened at {}:{} is also not closed; expected \\end{{{env}}}",
                            open_loc.line, open_loc.column
                        ),
                    });
                }
                return Err(ScanError {
                    location: open_loc,
                    message: format!("unclosed environment \\begin{{{env}}}"),
                });
            }

            let cur_loc = self.loc();
            let at_root = frames.len() == 1 && matches!(frames[0], Frame::TopText);

            // Mirror Haskell `Scan.hs:740-809`: no known top-level formal
            // environment boundary (`\begin{...}` or `\end{...}`) may be
            // swallowed inside any inner lexical frame (sub-environment, math,
            // or embedded text), and only the matching `\end{env}` at root
            // frame can close the chunk.
            if let Some((boundary, span)) = self.match_top_level_boundary()? {
                match boundary {
                    TopLevelBoundary::Begin(encountered) => {
                        if at_root {
                            return Err(ScanError {
                                location: cur_loc,
                                message: format!(
                                    "cannot begin top-level \\begin{{{encountered}}} inside \\begin{{{env}}}; expected \\end{{{env}}} first"
                                ),
                            });
                        }
                        let inner = Self::describe_unclosed_frame(
                            frames.last().unwrap(),
                            &format!("\\begin{{{encountered}}}"),
                        );
                        return Err(ScanError {
                            location: cur_loc,
                            message: format!(
                                "{inner}; outer \\begin{{{env}}} is still open; expected \\end{{{env}}}"
                            ),
                        });
                    }
                    TopLevelBoundary::End(encountered) => {
                        if encountered == env && at_root {
                            assert!(self.consume_literal(span));
                            tokens.push(Located::new(cur_loc, Token::EndEnv(name.to_string())));
                            let fixity = match chunk_fixity {
                                None => None,
                                Some((pragma_loc, fix)) => {
                                    let allows_pragma = matches!(
                                        name,
                                        "definition"
                                            | "abbreviation"
                                            | "signature"
                                            | "datatype"
                                            | "inductive"
                                            | "construction"
                                            | "recursive-definition"
                                    );
                                    if !allows_pragma {
                                        return Err(ScanError {
                                            location: pragma_loc,
                                            message: format!(
                                                "syntax pragma does not apply to \\begin{{{env}}}"
                                            ),
                                        });
                                    }
                                    Some(fix)
                                }
                            };
                            return Ok((tokens, fixity));
                        }
                        if encountered == env {
                            let inner = Self::describe_unclosed_frame(
                                frames.last().unwrap(),
                                &format!("\\end{{{encountered}}}"),
                            );
                            return Err(ScanError {
                                location: cur_loc,
                                message: inner,
                            });
                        }
                        if at_root {
                            return Err(ScanError {
                                location: cur_loc,
                                message: format!(
                                    "unexpected \\end{{{encountered}}} while scanning \\begin{{{env}}}; expected \\end{{{env}}}"
                                ),
                            });
                        }
                        let inner = Self::describe_unclosed_frame(
                            frames.last().unwrap(),
                            &format!("\\end{{{encountered}}}"),
                        );
                        return Err(ScanError {
                            location: cur_loc,
                            message: format!(
                                "{inner}; outer \\begin{{{env}}} is still open; expected \\end{{{env}}}"
                            ),
                        });
                    }
                }
            }

            if self.consume_literal("\\%") {
                tokens.push(Located::with_raw_width(
                    cur_loc,
                    Token::Symbol("%".into()),
                    2,
                ));
                continue;
            }

            let top_frame = frames.last().cloned().unwrap_or(Frame::TopText);

            match top_frame {
                Frame::TopText | Frame::SubEnv { .. } | Frame::EmbeddedText { .. } => {
                    // Check closing of embedded `\text{...}`
                    if let Frame::EmbeddedText { brace_depth, .. } = top_frame {
                        if self.peek_char() == Some('}') {
                            self.bump_char();
                            if brace_depth == 1 {
                                frames.pop();
                                tokens
                                    .push(Located::new(cur_loc, Token::EndEnv("text".to_string())));
                            } else {
                                if let Some(Frame::EmbeddedText { brace_depth: d, .. }) =
                                    frames.last_mut()
                                {
                                    *d -= 1;
                                }
                                tokens.push(Located::new(cur_loc, Token::InvisibleBraceR));
                            }
                            continue;
                        }
                        if self.peek_char() == Some('{') {
                            self.bump_char();
                            if let Some(Frame::EmbeddedText { brace_depth: d, .. }) =
                                frames.last_mut()
                            {
                                *d += 1;
                            }
                            tokens.push(Located::new(cur_loc, Token::InvisibleBraceL));
                            continue;
                        }
                    }

                    let in_embedded_text = matches!(top_frame, Frame::EmbeddedText { .. });
                    // Sub-environments (disallowed inside embedded `\text{...}`, matching `Scan.hs:1780-1848`)
                    let mut matched_sub = false;
                    if !in_embedded_text
                        && (self.starts_with("\\begin{") || self.starts_with("\\end{"))
                    {
                        for sub in SUB_ENVIRONMENTS {
                            let b = format!("\\begin{{{sub}}}");
                            let e = format!("\\end{{{sub}}}");
                            if self.consume_literal(&b) {
                                frames.push(Frame::SubEnv {
                                    env: sub.to_string(),
                                    opened: cur_loc.clone(),
                                });
                                tokens.push(Located::new(
                                    cur_loc.clone(),
                                    Token::BeginEnv(sub.to_string()),
                                ));
                                matched_sub = true;
                                break;
                            }
                            if self.consume_literal(&e) {
                                match frames.last() {
                                    Some(Frame::SubEnv { env: open, .. }) if open == sub => {
                                        frames.pop();
                                    }
                                    _ => {
                                        return Err(ScanError {
                                            location: cur_loc,
                                            message: format!("unexpected \\end{{{sub}}}"),
                                        });
                                    }
                                }
                                tokens.push(Located::new(
                                    cur_loc.clone(),
                                    Token::EndEnv(sub.to_string()),
                                ));
                                matched_sub = true;
                                break;
                            }
                        }
                    }
                    if matched_sub {
                        continue;
                    }

                    // Prefer the longer opener only in text. Inside math the active
                    // closer wins, so $x$$y$ still contains two inline formulas.
                    let math_closer = if self.consume_literal("$$") {
                        Some("$$")
                    } else if self.consume_literal("$") {
                        Some("$")
                    } else if self.consume_literal("\\(") {
                        Some("\\)")
                    } else if self.consume_literal("\\[") {
                        Some("\\]")
                    } else {
                        None
                    };
                    if let Some(closer) = math_closer {
                        frames.push(Frame::Math {
                            env: "math".to_string(),
                            closer,
                            opened: cur_loc.clone(),
                        });
                        tokens.push(Located::new(cur_loc, Token::BeginEnv("math".to_string())));
                        continue;
                    }
                    if self.consume_literal("\\begin{align*}") {
                        frames.push(Frame::Math {
                            env: "align*".to_string(),
                            closer: "\\end{align*}",
                            opened: cur_loc.clone(),
                        });
                        tokens.push(Located::new(cur_loc, Token::BeginEnv("align*".to_string())));
                        continue;
                    }

                    self.scan_text_token(
                        &mut tokens,
                        cur_loc,
                        &mut chunk_fixity,
                        in_embedded_text,
                    )?;
                }
                Frame::Math {
                    env: ref math_env,
                    closer,
                    ..
                } => {
                    if self.consume_literal(closer) {
                        let closed_env = math_env.clone();
                        frames.pop();
                        tokens.push(Located::new(cur_loc, Token::EndEnv(closed_env)));
                        continue;
                    }
                    if closer == "$$" && self.peek_char() == Some('$') {
                        return Err(ScanError {
                            location: cur_loc,
                            message: Self::describe_unclosed_frame(&top_frame, "a single '$'"),
                        });
                    }
                    if self.consume_literal("\\begin{cases}") {
                        frames.push(Frame::Math {
                            env: "cases".to_string(),
                            closer: "\\end{cases}",
                            opened: cur_loc.clone(),
                        });
                        tokens.push(Located::new(cur_loc, Token::BeginEnv("cases".to_string())));
                        continue;
                    }
                    if self.consume_literal("\\text{")
                        || self.consume_literal("\\textbox{")
                        || self.consume_literal("\\explanation{")
                    {
                        frames.push(Frame::EmbeddedText {
                            brace_depth: 1,
                            opened: cur_loc.clone(),
                        });
                        tokens.push(Located::new(cur_loc, Token::BeginEnv("text".to_string())));
                        continue;
                    }
                    self.scan_math_token(&mut tokens, cur_loc)?;
                }
            }
        }
    }

    fn is_followed_by_left_right_delimiter(rest: &str) -> bool {
        let trimmed = rest.trim_start_matches([' ', '\n', '\r']);
        trimmed.starts_with('(')
            || trimmed.starts_with(')')
            || trimmed.starts_with('[')
            || trimmed.starts_with(']')
            || trimmed.starts_with("\\{")
            || trimmed.starts_with("\\}")
    }

    fn scan_text_token(
        &mut self,
        tokens: &mut Vec<Located<Token>>,
        cur_loc: Location,
        chunk_fixity: &mut Option<(Location, SourceFixity)>,
        in_embedded_text: bool,
    ) -> Result<(), ScanError> {
        let ch = self.peek_char().unwrap();
        match ch {
            '(' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::ParenL));
            }
            ')' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::ParenR));
            }
            '[' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::BracketL));
            }
            ']' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::BracketR));
            }
            '{' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::InvisibleBraceL));
            }
            '}' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::InvisibleBraceR));
            }
            '\\' => {
                self.bump_char();
                if self.consume_literal("{") {
                    tokens.push(Located::new(cur_loc, Token::VisibleBraceL));
                    return Ok(());
                }
                if self.consume_literal("}") {
                    tokens.push(Located::new(cur_loc, Token::VisibleBraceR));
                    return Ok(());
                }
                let cmd = self.scan_control_word();
                if cmd.is_empty() {
                    let Some(sym) = self.bump_char() else {
                        return Err(ScanError {
                            location: cur_loc,
                            message: "unexpected trailing '\\' at end of input".to_string(),
                        });
                    };
                    return Err(ScanError {
                        location: cur_loc,
                        message: format!(
                            "unexpected non-letter TeX escape \\{sym} in formal environment"
                        ),
                    });
                }
                if matches!(cmd.as_str(), "begin" | "end" | "import") {
                    return Err(ScanError {
                        location: cur_loc,
                        message: format!(
                            "unexpected structural LaTeX command \\{cmd} inside formal environment"
                        ),
                    });
                }
                if matches!(cmd.as_str(), "left" | "right")
                    && Self::is_followed_by_left_right_delimiter(self.rest())
                {
                    return Ok(());
                }
                match cmd.as_str() {
                    "label" => {
                        if in_embedded_text {
                            return Err(ScanError {
                                location: cur_loc,
                                message: "\\label is not allowed inside embedded \\text{...}"
                                    .to_string(),
                            });
                        }
                        self.skip_formal_whitespace(chunk_fixity)?;
                        let label = self.scan_braced_plain_text("\\label{...}")?;
                        let trimmed = label.trim();
                        if trimmed.is_empty() {
                            return Err(ScanError {
                                location: cur_loc,
                                message: "empty \\label{} is not allowed".to_string(),
                            });
                        }
                        if !Self::is_valid_portable_marker(trimmed) {
                            return Err(ScanError {
                                location: cur_loc,
                                message: format!(
                                    "invalid \\label{{{trimmed}}}: markers must match [A-Za-z][A-Za-z0-9_]*"
                                ),
                            });
                        }
                        tokens.push(Located::new(cur_loc, Token::Label(trimmed.to_string())));
                    }
                    "ref" | "cref" => {
                        self.skip_formal_whitespace(chunk_fixity)?;
                        let raw = self.scan_braced_marker_list(&format!("\\{cmd}{{...}}"))?;
                        let markers = Self::parse_marker_list(&raw, cur_loc.clone())?;
                        tokens.push(Located::new(cur_loc, Token::Ref(markers)));
                    }
                    "hyperref" => {
                        let raw = self.scan_bracket_marker_list("\\hyperref[...]{...}")?;
                        let markers = Self::parse_marker_list(&raw, cur_loc.clone())?;
                        self.scan_hyperref_display_text()?;
                        tokens.push(Located::new(cur_loc, Token::Ref(markers)));
                    }
                    "auto" | "obv" => {
                        if self.peek_char() == Some('{') {
                            let raw = self.scan_braced_marker_list(&format!("\\{cmd}{{...}}"))?;
                            let markers = Self::parse_marker_list(&raw, cur_loc.clone())?;
                            tokens
                                .push(Located::new(cur_loc, Token::CommandReference(cmd, markers)));
                        } else {
                            tokens.push(Located::new(cur_loc, Token::Command(cmd)));
                        }
                    }
                    "item" => {
                        self.skip_formal_whitespace(chunk_fixity)?;
                        if self.peek_char() == Some('[') {
                            let name = self.scan_bracket_text()?;
                            tokens.push(Located::new(cur_loc, Token::NamedItem(name)));
                        } else {
                            tokens.push(Located::new(cur_loc, Token::Command(cmd)));
                        }
                    }
                    "caseOf" => {
                        self.skip_formal_whitespace(chunk_fixity)?;
                        let rest = self.rest();
                        let heading = rest.strip_prefix('{').and_then(|after_brace| {
                            let bytes = after_brace.as_bytes();
                            let mut i = 0usize;
                            while i < bytes.len() {
                                let b = bytes[i];
                                let allowed = b.is_ascii_alphanumeric()
                                    || b == b'_'
                                    || matches!(b, b' ' | b'\t' | b'\n' | b'\r');
                                if allowed {
                                    i += 1;
                                } else {
                                    break;
                                }
                            }
                            if i == 0 {
                                return None;
                            }
                            let name = after_brace[..i].trim();
                            if name.is_empty() {
                                return None;
                            }
                            let after_dot = after_brace[i..].strip_prefix('.')?;
                            let after_ws = after_dot.trim_start_matches(|c: char| {
                                matches!(c, ' ' | '\t' | '\n' | '\r')
                            });
                            if after_ws.starts_with('}') {
                                Some(name.to_string())
                            } else {
                                None
                            }
                        });
                        match heading {
                            Some(name) => {
                                tokens.push(Located::new(cur_loc, Token::CaseHeading(name)));
                            }
                            None => {
                                tokens.push(Located::new(cur_loc, Token::Command(cmd)));
                            }
                        }
                    }
                    _ => {
                        tokens.push(Located::new(cur_loc, Token::Command(cmd)));
                    }
                }
            }
            c if c.is_ascii_digit() => {
                let mut digits = String::new();
                while let Some(d) = self.peek_char() {
                    if d.is_ascii_digit() {
                        digits.push(d);
                        self.bump_char();
                    } else {
                        break;
                    }
                }
                let val = digits.parse::<u128>().map_err(|_| ScanError {
                    location: cur_loc.clone(),
                    message: format!("integer literal out of range: {digits}"),
                })?;
                tokens.push(Located::with_raw_width(
                    cur_loc,
                    Token::Integer(val),
                    digits.len(),
                ));
            }
            '-' if self.rest()[1..].starts_with(|c: char| c.is_alphabetic()) => {
                let mut word = String::new();
                word.push('-');
                self.bump_char();
                while let Some(w) = self.peek_char() {
                    if w.is_alphanumeric() || w == '-' || w == '\'' {
                        word.push(w);
                        self.bump_char();
                    } else {
                        break;
                    }
                }
                tokens.push(Located::new(cur_loc, Token::Word(word.to_lowercase())));
            }
            c if c.is_alphabetic() => {
                let mut word = String::new();
                while let Some(w) = self.peek_char() {
                    if w.is_alphanumeric() || w == '-' || w == '\'' {
                        word.push(w);
                        self.bump_char();
                    } else {
                        break;
                    }
                }
                tokens.push(Located::new(cur_loc, Token::Word(word.to_lowercase())));
            }
            c if FORMAL_SYMBOLS.contains(c) => {
                let sym = self.scan_symbol_run();
                tokens.push(Located::new(cur_loc, Token::Symbol(sym)));
            }
            other => {
                return Err(ScanError {
                    location: cur_loc,
                    message: format!("unexpected character in formal text: {other:?}"),
                });
            }
        }
        Ok(())
    }

    fn scan_math_token(
        &mut self,
        tokens: &mut Vec<Located<Token>>,
        cur_loc: Location,
    ) -> Result<(), ScanError> {
        let ch = self.peek_char().unwrap();
        match ch {
            '(' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::ParenL));
            }
            ')' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::ParenR));
            }
            '[' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::BracketL));
            }
            ']' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::BracketR));
            }
            '{' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::InvisibleBraceL));
            }
            '}' => {
                self.bump_char();
                tokens.push(Located::new(cur_loc, Token::InvisibleBraceR));
            }
            '\\' => {
                if self.consume_literal("\\{") {
                    tokens.push(Located::new(cur_loc, Token::VisibleBraceL));
                    return Ok(());
                }
                if self.consume_literal("\\}") {
                    tokens.push(Located::new(cur_loc, Token::VisibleBraceR));
                    return Ok(());
                }
                if self.consume_literal("\\mathbb{") {
                    let letter = self.scan_blackboard_base()?;
                    let base = format!("bb{letter}");
                    let (sub, primes) = self.scan_variable_suffix()?;
                    let name = encode_variable_token(&base, sub.as_deref(), primes);
                    tokens.push(Located::new(cur_loc, Token::Variable(name)));
                    return Ok(());
                }
                self.bump_char(); // consume '\'
                let cmd = self.scan_control_word();
                if cmd.is_empty() {
                    let Some(sym) = self.bump_char() else {
                        return Err(ScanError {
                            location: cur_loc,
                            message: "unexpected trailing '\\' at end of input".to_string(),
                        });
                    };
                    return Err(ScanError {
                        location: cur_loc,
                        message: format!("unexpected non-letter TeX escape \\{sym} in math mode"),
                    });
                }
                if matches!(cmd.as_str(), "begin" | "end" | "import") {
                    return Err(ScanError {
                        location: cur_loc,
                        message: format!(
                            "unexpected structural LaTeX command \\{cmd} inside math mode"
                        ),
                    });
                }
                if matches!(cmd.as_str(), "left" | "right")
                    && Self::is_followed_by_left_right_delimiter(self.rest())
                {
                    return Ok(());
                }
                if let Some(greek) = canonical_variable_control_word(&cmd) {
                    let (sub, primes) = self.scan_variable_suffix()?;
                    let name = encode_variable_token(greek, sub.as_deref(), primes);
                    tokens.push(Located::new(cur_loc, Token::Variable(name)));
                } else {
                    tokens.push(Located::new(cur_loc, Token::Command(cmd)));
                }
            }
            c if c.is_ascii_digit() => {
                let mut digits = String::new();
                while let Some(d) = self.peek_char() {
                    if d.is_ascii_digit() {
                        digits.push(d);
                        self.bump_char();
                    } else {
                        break;
                    }
                }
                let val = digits.parse::<u128>().map_err(|_| ScanError {
                    location: cur_loc.clone(),
                    message: format!("integer literal out of range: {digits}"),
                })?;
                tokens.push(Located::with_raw_width(
                    cur_loc,
                    Token::Integer(val),
                    digits.len(),
                ));
            }
            c if c.is_ascii_alphabetic() => {
                self.bump_char();
                let base = c.to_string();
                let (sub, primes) = self.scan_variable_suffix()?;
                let name = encode_variable_token(&base, sub.as_deref(), primes);
                tokens.push(Located::new(cur_loc, Token::Variable(name)));
            }
            c if FORMAL_SYMBOLS.contains(c) => {
                let sym = self.scan_symbol_run();
                tokens.push(Located::new(cur_loc, Token::Symbol(sym)));
            }
            other => {
                return Err(ScanError {
                    location: cur_loc,
                    message: format!("unexpected character in math mode: {other:?}"),
                });
            }
        }
        Ok(())
    }

    /// Scan a single uppercase ASCII letter followed immediately by `'}'` after
    /// `\mathbb{`, matching Haskell `Felix.Source.Scan.scanBlackboardBaseAfterOpening`.
    fn scan_blackboard_base(&mut self) -> Result<char, ScanError> {
        let start = self.loc();
        let Some(ch) = self.bump_char() else {
            return Err(ScanError {
                location: start,
                message: "unclosed '\\mathbb{'".to_string(),
            });
        };
        if !ch.is_ascii_uppercase() {
            return Err(ScanError {
                location: start,
                message: format!(
                    "'\\mathbb{{...}}' expects a single uppercase ASCII letter, found {ch:?}"
                ),
            });
        }
        match self.bump_char() {
            Some('}') => Ok(ch),
            Some(other) => Err(ScanError {
                location: start,
                message: format!("expected '}}' after '\\mathbb{{{ch}}}', found {other:?}"),
            }),
            None => Err(ScanError {
                location: start,
                message: "unclosed '\\mathbb{'".to_string(),
            }),
        }
    }
}

/// Scan a complete Felix LaTeX document into its `\import` list and formal
/// environment token chunks, mirroring `Felix.Source.Scan.scanCompleteVerificationText`.
pub fn scan_complete_verification_text(
    source: SourceDescriptor,
    input: &str,
) -> Result<VerificationScan, ScanError> {
    let stripped = input.strip_prefix('\u{FEFF}').unwrap_or(input);
    Scanner::reject_nul_bytes(&source, stripped)?;
    let mut s = Scanner::new(source, input);
    let mut imports = Vec::new();
    let mut chunks = Vec::new();
    let mut chunk_fixities = Vec::new();
    let mut seen_non_import = false;

    while !s.is_eof() {
        let cur_loc = s.loc();
        if s.peek_char() == Some('%') {
            if let Some((loc, _)) = s.scan_comment()? {
                return Err(ScanError {
                    location: loc,
                    message: "syntax pragma is outside a syntax-producing declaration".to_string(),
                });
            }
            continue;
        }
        if s.starts_with("\\import{") {
            if seen_non_import {
                return Err(ScanError {
                    location: cur_loc,
                    message: "imports must form one contiguous top-level block".to_string(),
                });
            }
            s.consume_literal("\\import");
            let path = s.scan_braced_plain_text("\\import{...}")?;
            imports.push(Located::new(cur_loc, path));
            continue;
        }
        if let Some((boundary, opener)) = s.match_top_level_boundary()? {
            let env = match boundary {
                TopLevelBoundary::Begin(env) => env,
                TopLevelBoundary::End(env) => {
                    return Err(ScanError {
                        location: cur_loc,
                        message: format!(
                            "unexpected \\end{{{env}}} without matching \\begin{{{env}}}"
                        ),
                    })
                }
            };
            seen_non_import = true;
            let (chunk, fixity) = s.scan_formal_environment(env, opener)?;
            chunks.push(chunk);
            chunk_fixities.push(fixity);
            continue;
        }
        if s.try_consume_document_heading()? {
            if !imports.is_empty() {
                seen_non_import = true;
            }
            continue;
        }
        if s.consume_literal("\\%") || s.consume_literal("\\\\") {
            if !imports.is_empty() {
                seen_non_import = true;
            }
            continue;
        }
        // Outside formal environments: prose/sections/headers are ignored for verification.
        if let Some(ch) = s.bump_char() {
            if !ch.is_whitespace() && !imports.is_empty() {
                seen_non_import = true;
            }
        }
    }

    Ok(VerificationScan {
        imports,
        chunks,
        chunk_fixities,
    })
}

#[cfg(test)]
mod span_tests {
    use super::*;

    fn scan(text: &str) -> Result<VerificationScan, ScanError> {
        scan_complete_verification_text(SourceDescriptor::anonymous(), text)
    }

    #[test]
    fn comment_ends_before_lf_and_never_joins_tokens() {
        let mut cursor = Scanner::new(SourceDescriptor::anonymous(), "% first % second\r\nnext");
        assert!(cursor.scan_comment().unwrap().is_none());
        assert_eq!(cursor.rest(), "\nnext");
        cursor.bump_char();
        assert_eq!(cursor.loc(), Location::anonymous(2, 1));
        let src = concat!(
            "\u{feff}\t% \\begin{axiom} ignored %!\r\n",
            "\\import{one}\n  % ordinary\n\\import{two}\n",
            "\\begin{lemma}\n\t% \\end{proof}\n$x\n",
            " % @doc documentation\n =x$. \\end{lemma}\n% EOF"
        );
        let result = scan(src).unwrap();
        assert_eq!(result.imports.len(), 2);
        assert_eq!(result.chunks.len(), 1);
        let equals = result.chunks[0]
            .iter()
            .find(|t| t.value == Token::Symbol("=".into()))
            .unwrap();
        assert_eq!(equals.location, Location::anonymous(9, 2));
        assert!(scan("% comment\r\\begin{theorem}").is_err());
    }

    #[test]
    fn inline_comments_do_not_hide_tokens_in_any_lexical_context() {
        for src in [
            "中文 % prose",
            r"\section{Title % heading}",
            r"\import{a}% \import{b}",
            r"\begin% comment",
            r"\begin{proof} \item[title % comment",
            r"\begin{lemma} $x=x% math",
            r"\begin{proof} Follows. % proof",
            r"\begin{proof} Follows by \auto{a,% list",
            r"\begin{proof} Follows by \hyperref[a]{x% text",
            r"\begin{definition} %! infixl 4",
            r"\begin{definition} % @render #1",
            "π\\% % trailing",
        ] {
            let error = scan(src).unwrap_err();
            let column = src[..src.rfind('%').unwrap()].chars().count() + 1;
            assert_eq!(error.location, Location::anonymous(1, column), "{src}");
            assert!(
                error.message.contains("first non-whitespace"),
                "{src}: {error:?}"
            );
        }
        for src in [r"\import{a% note", r"\begin{lemma}\label{a% note"] {
            let error = scan(src).unwrap_err();
            assert_eq!(
                error.location,
                Location::anonymous(1, src.find('%').unwrap() + 1)
            );
            assert!(error.message.contains("unexpected character '%'"));
        }
    }

    #[test]
    fn percent_escape_is_one_literal_with_its_source_width() {
        let result = scan(r"\\\% \begin{lemma}[50\%] $x\%=x$. \end{lemma}").unwrap();
        let percents = result.chunks[0]
            .iter()
            .filter(|t| t.value == Token::Symbol("%".into()))
            .collect::<Vec<_>>();
        assert_eq!(percents.len(), 2);
        assert!(percents.iter().all(|t| t.raw_width == 2));
        assert!(scan(r"\\%").is_err());
    }

    #[test]
    fn only_complete_contiguous_environment_names_can_reach_the_parser() {
        for tag in ["begin", "end"] {
            for name in [
                "",
                " theorem",
                "theorem ",
                "the orem",
                "%\ntheorem",
                "theorem%\n",
                "proof\n",
                "\n% note\nproof",
                "sub\tproof",
                "theorem *",
                "theorem{",
                "theorem\\",
            ] {
                let source = format!("\\{tag}{{{name}}}");
                let error = scan(&source).unwrap_err();
                assert!(
                    error.message.contains("environment name"),
                    "{source}: {error:?}"
                );
                assert!(scan(&format!(r"\section{{Example {source}}}")).is_err());
            }
            for incomplete in ["", " theorem", "{theorem"] {
                assert!(scan(&format!("\\{tag}{incomplete}")).is_err());
            }
        }
        assert!(
            scan(r"\beginning \endinput \begin{figure} text \end{figure}")
                .unwrap()
                .chunks
                .is_empty()
        );
    }

    #[test]
    fn formal_boundary_comments_preserve_spans_and_starred_pairing() {
        let theorem = "\\begin\r\n  % another line\r\n{theorem*} $x=x$. \\end\n{theorem*}";
        let proof = "\\begin\n{proof} Follows. \\end\n % trailing\n {proof}";
        let source = format!("% \\begin{{lemma}} ignored\n{theorem}\n{proof}");
        let scan = scan_complete_verification_text(SourceDescriptor::anonymous(), &source).unwrap();
        let spans = scan
            .chunk_spans(&source)
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(spans.len(), 2);
        assert_eq!(&source[spans[0].range.clone()], theorem);
        assert_eq!(&source[spans[1].range.clone()], proof);
        assert_eq!(scan.chunks[0][0].value, Token::BeginEnv("theorem".into()));
        assert_eq!(scan.chunks[1][0].location.line, 6);
        for src in [
            r"\begin{lemma*} $x=x$. \end{lemma}",
            r"\begin{lemma} $x=x$. \end{lemma*}",
            r"\end{proof}",
            "\\begin\n%! infixl 1\n{theorem} $x=x$. \\end{theorem}",
            "\\begin{theorem} $x=x$. \\begin%\n{proof} Follows. \\end{proof}\\end{theorem}",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::anonymous(), src).is_err(),
                "{src}"
            );
        }
    }

    #[test]
    fn comments_at_every_split_in_formal_names_reject_the_boundary() {
        for name in TOP_LEVEL_ENVIRONMENTS {
            for suffix in ["", "*"] {
                let env = format!("{name}{suffix}");
                for at in 0..=env.len() {
                    let (a, b) = env.split_at(at);
                    let open = format!("\\begin{{{a}% comment with }} π\r\n  % next\n\t{b}}}");
                    let close = format!("\\end{{{a}%\n{b}}}");
                    for source in [open, format!("\\begin{{{env}}} $x=x$. {close}")] {
                        let err = scan(&source).unwrap_err();
                        let column = source.find('%').unwrap() + 1;
                        assert_eq!(err.location, Location::anonymous(1, column), "{source}");
                        assert!(err.message.contains("environment name"), "{source}");
                    }
                }
            }
        }
    }

    #[test]
    fn comments_inside_names_keep_boundary_and_directive_checks() {
        for source in [
            "\\begin{the%\norem*} $x=x$. \\end{theorem}",
            "\\begin{lemma} $x=x$. \\end{lem%\nma*}",
            "\\end{pro%\nof}",
            "\\begin{proof} \\begin{the%\norem} $x=x$. \\end{theorem}\\end{proof}",
            "\\begin{the%\n  %! infixl 2\norem} $x=x$. \\end{the%\norem}",
            "\\begin{the%\norems} custom \\end{theorems}",
            "\\begin{the orem} prose",
        ] {
            assert!(scan(source).is_err(), "{source}");
        }
    }

    #[test]
    fn exact_utf8_offsets_respect_bom_crlf_and_adjacent_tags() {
        let first = "\\begin\u{a0}{lemma} $a=a$. \\end \r\n{lemma}";
        let next = r"\begin{proof} Follows. \end {proof}";
        let text = format!("\u{feff}π{first}{next}");
        let scan = scan_complete_verification_text(SourceDescriptor::anonymous(), &text).unwrap();
        let spans = scan
            .chunk_spans(&text)
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(&text[spans[0].range.clone()], first);
        assert_eq!(spans[0].range.start, "\u{feff}π".len());
        assert_eq!((spans[0].end_line, spans[0].end_column), (2, 8));
        assert_eq!(spans[0].range.end, spans[1].range.start);
        assert_eq!(&text[spans[1].range.clone()], next);
        let close = *spans[1].token_starts.last().unwrap();
        assert_eq!(&text[close..], r"\end {proof}");
    }

    #[test]
    fn mismatched_tags_and_out_of_order_locations_cannot_be_sliced() {
        let src = r"\begin{lemma} $x=x$. \end{lemma}";
        let mut scan = scan_complete_verification_text(SourceDescriptor::anonymous(), src).unwrap();
        for bad in [
            src.replacen("lemma", "axiom", 1),
            src.replace("end{lemma}", "end{axiom}"),
            src[..10].into(),
        ] {
            assert!(scan.chunk_spans(&bad).next().unwrap().is_err());
        }
        scan.chunks[0].last_mut().unwrap().location.column = 1;
        assert!(scan.chunk_spans(src).next().unwrap().is_err());
    }
}
