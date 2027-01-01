//! Offsets refer to the captured UTF-8 input, even when a concurrent edit
//! changes the file. Locations count scalars after a leading BOM.
use super::*;
use felix_syntax::{Located, Token};
use std::ops::Range;

#[derive(Clone, Debug)]
pub(crate) struct Span {
    pub range: Range<usize>,
    pub line: usize,
    pub column: usize,
    end_line: usize,
    end_column: usize,
    precision: &'static str,
}

pub struct Source {
    pub path: PathBuf,
    pub bytes: Vec<u8>,
}

impl Source {
    /// Taken from the same validated UTF-8 snapshot that produced the tokens.
    pub fn text(&self) -> &str {
        std::str::from_utf8(&self.bytes).expect("scanned UTF-8 source")
    }
}

pub fn offset(text: &str, loc: &Location) -> Option<usize> {
    let body = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut start = text.len() - body.len();
    for _ in 1..loc.line {
        start += text[start..].find('\n')? + 1;
    }
    let line = text[start..].split('\n').next()?;
    let column = loc.column.checked_sub(1)?;
    let relative = line
        .char_indices()
        .map(|(i, _)| i)
        .chain([line.len()])
        .nth(column)?;
    Some(start + relative)
}

fn coords(text: &str, byte: usize) -> (usize, usize) {
    let prefix = text[..byte]
        .strip_prefix('\u{feff}')
        .unwrap_or(&text[..byte]);
    let line = prefix.bytes().filter(|b| *b == b'\n').count() + 1;
    (
        line,
        prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1,
    )
}

fn token_end(text: &str, start: usize) -> usize {
    let suffix = &text[start..];
    let mut chars = suffix.chars();
    let Some(first) = chars.next() else {
        return start;
    };
    let mut end = start + first.len_utf8();
    if first.is_alphanumeric() || first == '\\' {
        for ch in chars.take_while(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '-' | '\'')) {
            end += ch.len_utf8();
        }
    }
    end
}

fn is_stop(t: &Token) -> bool {
    matches!(t,Token::Symbol(s) if s == ".")
        || matches!(t,Token::BeginEnv(s)|Token::EndEnv(s) if matches!(s.as_str(),"proof"|"subproof"|"byCase"))
}

pub(crate) fn markers(token: &Token) -> Option<&[String]> {
    match token {
        Token::Ref(ids) | Token::CommandReference(_, ids) => Some(ids),
        _ => None,
    }
}

// Match only the argument of a real reference token. Ignore comments,
// display text, repeated spellings in neighboring commands and prose.
pub(crate) fn reference_ranges(text: &str, token: &Located<Token>) -> Option<Vec<Range<usize>>> {
    let names = markers(&token.value)?;
    let start = offset(text, &token.location)?;
    let tail = &text[start..];
    let (open, close) = if tail.starts_with("\\hyperref") {
        ('[', ']')
    } else {
        ('{', '}')
    };
    let i = tail.find(open)?;
    if tail[..i].contains('%') {
        return None;
    }
    let list_start = start + i + 1;
    let list = text[list_start..].split_once(close)?.0;
    let mut ranges = vec![];
    let mut pos = list_start;
    for field in list.split(',') {
        let name = field.trim();
        if names.get(ranges.len())? != name {
            return None;
        }
        let a = pos + field.len() - field.trim_start().len();
        ranges.push(a..a + name.len());
        pos += field.len() + 1;
    }
    (ranges.len() == names.len()).then_some(ranges)
}

impl Span {
    pub fn new(text: &str, range: Range<usize>, precision: &'static str) -> Self {
        let (line, column) = coords(text, range.start);
        let (end_line, end_column) = coords(text, range.end);
        Self {
            range,
            line,
            column,
            end_line,
            end_column,
            precision,
        }
    }
    pub fn json(&self, path: &str, hash: &str) -> String {
        object(&[
            ("path", q(path)),
            ("source_hash", q(hash)),
            ("precision", q(self.precision)),
            ("start_byte", self.range.start.to_string()),
            ("end_byte", self.range.end.to_string()),
            ("line", self.line.to_string()),
            ("column", self.column.to_string()),
            ("end_line", self.end_line.to_string()),
            ("end_column", self.end_column.to_string()),
        ])
    }

    pub fn human(&self, text: &str, path: &str) {
        eprintln!(
            "  --> {}:{}:{} [{}]",
            terminal::Text(path),
            self.line,
            self.column,
            self.precision
        );
        let start = self.range.start;
        let line_start = text[..start].rfind('\n').map_or(0, |i| i + 1);
        let line_end = text[start..].find('\n').map_or(text.len(), |n| start + n);
        let prefix = text[line_start..start].trim_start_matches('\u{feff}');
        let left: String = prefix
            .chars()
            .rev()
            .take(100)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();
        let mut displayed = if left.len() < prefix.len() {
            "...".to_owned()
        } else {
            String::new()
        };
        fn push(out: &mut String, s: &str) {
            for c in s.chars() {
                if c == '\t' {
                    out.extend(std::iter::repeat_n(' ', 4 - width(out) % 4));
                } else {
                    out.push_str(&terminal::Text(c).to_string());
                }
            }
        }
        push(&mut displayed, &left);
        let indent = width(&displayed);
        let rest: String = text[start..line_end]
            .trim_end_matches('\r')
            .chars()
            .take(150)
            .collect();
        let first_line = text[start..self.range.end.min(line_end)]
            .trim_end_matches('\r')
            .chars()
            .take(150)
            .collect::<String>();
        push(&mut displayed, &first_line);
        let count = width(&displayed).saturating_sub(indent).max(1);
        push(&mut displayed, rest.get(first_line.len()..).unwrap_or(""));
        eprintln!("{:>5} | {displayed}", self.line);
        eprintln!(
            "      | {}{}{}",
            " ".repeat(indent),
            "^".repeat(count),
            if self.end_line != self.line {
                " …"
            } else {
                ""
            }
        );
    }
}

// Columns in JSON are scalar-based. Approximate terminal cells independently.
fn width(s: &str) -> usize {
    s.chars()
        .map(|c| match c as u32 {
            0x300..=0x36f | 0x200b..=0x200d | 0xfe00..=0xfe0f => 0,
            0x1100..=0x115f
            | 0x2e80..=0xa4cf
            | 0xac00..=0xd7a3
            | 0xf900..=0xfaff
            | 0xff01..=0xff60
            | 0x1f300..=0x1faff
            | 0x20000..=0x3fffd => 2,
            _ => 1,
        })
        .sum()
}

pub fn locate_point(text: &str, loc: &Location, precision: &'static str) -> Option<Span> {
    let start = offset(text, loc)?;
    Some(Span::new(text, start..token_end(text, start), precision))
}

pub fn locate(text: &str, record: &Record) -> Vec<Span> {
    if let Some(annotation) = &record.annotation {
        let mut spans = vec![Span::new(text, annotation.directive.clone(), "directive")];
        if let Some(start) = annotation.head.as_ref().and_then(|loc| offset(text, loc)) {
            spans.push(Span::new(
                text,
                start..token_end(text, start),
                "declaration_head",
            ));
        }
        spans.extend(
            annotation
                .attached
                .iter()
                .map(|r| Span::new(text, r.clone(), "attached_hide")),
        );
        return spans;
    }
    let Some(loc) = record.proof.location.as_ref() else {
        return vec![];
    };
    let Some(start) = offset(text, loc) else {
        return vec![];
    };
    let point = Span::new(text, start..token_end(text, start), "token");
    if record.phase == "scan" {
        let mut spans = vec![point];
        if let Some(pos) = record
            .message
            .split_once("opened at ")
            .and_then(|(_, rest)| rest.split_whitespace().next())
        {
            if let Some((line, column)) = pos
                .split_once(':')
                .and_then(|(l, c)| Some((l.parse().ok()?, c.parse().ok()?)))
            {
                if let Some(a) = offset(text, &Location::anonymous(line, column)) {
                    spans.push(Span::new(text, a..token_end(text, a), "opening"));
                }
            }
        }
        return spans;
    }
    if record.phase == "lexicon" {
        return vec![point];
    }
    if record.code == "DUPLICATE_BINDER" {
        let mut spans = vec![Span::new(text, start..token_end(text, start), "binder")];
        if let Some(prior_loc) = record.proof.prior_binder_location.as_ref() {
            if let Some(prior_start) = offset(text, prior_loc) {
                if prior_start != start {
                    spans.push(Span::new(
                        text,
                        prior_start..token_end(text, prior_start),
                        "binder",
                    ));
                }
            }
        }
        return spans;
    }
    if record.phase == "parse" {
        if let Some(end) = record
            .ambiguous_end
            .as_ref()
            .and_then(|l| offset(text, l))
            .filter(|e| *e >= start)
        {
            return vec![Span::new(
                text,
                start..token_end(text, end),
                "ambiguous_subparse",
            )];
        }
        return vec![point];
    }
    let Ok(scan) = felix_syntax::scan_complete_verification_text(loc.source.clone(), text) else {
        return vec![point];
    };
    for chunk in scan.chunks {
        let Some(idx) = chunk.iter().position(|t| t.location == *loc) else {
            continue;
        };
        let lo = chunk[..idx]
            .iter()
            .rposition(|t| is_stop(&t.value))
            .map_or(0, |i| i + 1);
        let hi = chunk[idx..]
            .iter()
            .position(|t| is_stop(&t.value))
            .map_or(idx, |i| idx + i);
        if let Some(missing) = &record.unknown {
            let find = |slice: &[Located<Token>]| {
                slice
                    .iter()
                    .filter_map(|t| reference_ranges(text, t))
                    .flatten()
                    .filter(|range| &text[range.clone()] == missing)
                    .take(2)
                    .collect::<Vec<_>>()
            };
            let mut refs = find(&chunk[lo..=hi]);
            if refs.is_empty() {
                refs = find(&chunk);
            }
            if refs.len() == 1 {
                return vec![Span::new(text, refs[0].clone(), "reference")];
            }
        }
        if record
            .proof
            .step_path
            .last()
            .is_some_and(|s| s.starts_with("Calc["))
        {
            return vec![point];
        }
        if matches!(&chunk[idx].value,Token::BeginEnv(s) if !matches!(s.as_str(),"math"|"align*"|"cases"|"text"))
        {
            return vec![Span::new(text, point.range, "block")];
        }
        if record.proof.step_path.is_empty() {
            return vec![point];
        }
        let Some(a) = offset(text, &chunk[lo].location) else {
            break;
        };
        let Some(z) = offset(text, &chunk[hi].location) else {
            break;
        };
        if a <= start && start <= z && matches!(&chunk[hi].value,Token::Symbol(s) if s==".") {
            return vec![Span::new(text, a..token_end(text, z), "statement")];
        }
        break;
    }
    vec![point]
}
