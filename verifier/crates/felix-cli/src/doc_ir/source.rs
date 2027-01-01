//! Attach exact source ranges to the syntax scanner's existing chunk boundaries.
//! The prose scanner only sees gaps outside those ranges.
use super::ModuleItemIr;
use felix_syntax::{Block, Located, Token, VerificationScan};
use std::collections::HashMap;
use std::ops::Range;

pub(super) struct SourceBlock {
    pub(super) block: Block,
    pub(super) span: Range<usize>,
    pub(super) end_line: usize,
    pub(super) title: Option<String>,
    pub(super) lists: Vec<super::lists::List>,
    pub(super) spellings: HashMap<String, String>,
}

pub(super) fn content_start(source: &str) -> usize {
    if source.starts_with('\u{FEFF}') {
        '\u{FEFF}'.len_utf8()
    } else {
        0
    }
}

// Word tokens are case-folded for parsing. Keep display spellings local to
// this statement or proof. The scanner has already skipped comments. Never
// guess a capitalization for two conflicting occurrences of the same word.
fn phrase_spellings(
    source: &str,
    tokens: &[Located<Token>],
    starts: &[usize],
    first: usize,
) -> HashMap<String, String> {
    let mut seen = HashMap::new();
    for (token, &start) in tokens.iter().zip(starts).skip(first) {
        let Token::Word(word) = &token.value else {
            continue;
        };
        let Some(tail) = source.get(start..) else {
            continue;
        };
        let end = tail
            .find(|c: char| !c.is_alphanumeric() && c != '-' && c != '\'')
            .unwrap_or(tail.len());
        let raw = &tail[..end];
        seen.entry(word.as_str())
            .and_modify(|old| {
                if *old != Some(raw) {
                    *old = None;
                }
            })
            .or_insert(Some(raw));
    }
    seen.into_iter()
        .filter_map(|(word, raw)| {
            let raw = raw?;
            (raw != word && raw.to_lowercase() == word).then(|| (word.to_owned(), raw.to_owned()))
        })
        .collect()
}

pub(super) fn locate_blocks(
    source: &str,
    scan: &VerificationScan,
    blocks: Vec<Block>,
) -> Result<Vec<SourceBlock>, String> {
    if blocks.len() != scan.chunks.len() {
        return Err("doc-ir block count differs from verification scan".into());
    }
    scan.chunk_spans(source)
        .zip(blocks)
        .zip(&scan.chunks)
        .map(|((span, block), tokens)| {
            let span = span?;
            Ok(SourceBlock {
                title: super::declarations::source_title(&block, source, &span.token_starts),
                spellings: phrase_spellings(
                    source,
                    tokens,
                    &span.token_starts,
                    super::declarations::body_start(&block),
                ),
                block,
                span: span.range,
                end_line: span.end_line,
                lists: super::lists::scan(tokens),
            })
        })
        .collect()
}

pub(super) fn strip_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        if bytes[i] == b'%' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

fn extract_braced_arg(s: &str, after_cmd: usize) -> Option<(String, usize)> {
    let bytes = s.as_bytes();
    let mut i = after_cmd;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if bytes.get(i) == Some(&b'*') {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
    }
    if bytes.get(i) == Some(&b'[') {
        let mut depth = 1usize;
        i += 1;
        while i < bytes.len() && depth > 0 {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'[' {
                depth += 1;
            } else if bytes[i] == b']' {
                depth -= 1;
            }
            i += 1;
        }
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
    }
    if bytes.get(i) != Some(&b'{') {
        return None;
    }
    i += 1;
    let start = i;
    let mut depth = 1usize;
    while i < bytes.len() && depth > 0 {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        if bytes[i] == b'{' {
            depth += 1;
        } else if bytes[i] == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some((s[start..i].trim().to_string(), i + 1));
            }
        }
        i += 1;
    }
    None
}

fn slugify(text: &str, fallback_idx: usize) -> String {
    let mut out = String::new();
    let mut last_dash = false;
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_dash = false;
        } else if !last_dash && !out.is_empty() {
            out.push('-');
            last_dash = true;
        }
    }
    let trimmed = out.trim_end_matches('-');
    if trimmed.is_empty() {
        format!("section-{fallback_idx}")
    } else {
        trimmed.to_string()
    }
}

/// Reserve all explicit targets before assigning slugs. An automatically
/// suffixed slug is itself an occupied ID, even for a different base title.
pub(super) fn assign_heading_ids(items: &mut [ModuleItemIr]) -> Result<(), String> {
    let mut used = HashMap::new();
    for item in items.iter() {
        if let ModuleItemIr::Heading { id, line, .. } = item {
            if !id.is_empty() {
                if let Some(first) = used.insert(id.clone(), *line) {
                    return Err(format!(
                        "duplicate heading label {id:?} at lines {first} and {line}"
                    ));
                }
            }
        }
    }
    let mut count = 0;
    let mut suffixes = HashMap::new();
    for item in items {
        let ModuleItemIr::Heading { id, line, text, .. } = item else {
            continue;
        };
        count += 1;
        if !id.is_empty() {
            continue;
        }
        let base = slugify(text, count);
        let suffix = suffixes.entry(base.clone()).or_insert(1usize);
        loop {
            let candidate = if *suffix == 1 {
                base.clone()
            } else {
                format!("{base}-{suffix}")
            };
            *suffix += 1;
            if let std::collections::hash_map::Entry::Vacant(slot) = used.entry(candidate) {
                *id = slot.key().clone();
                slot.insert(*line);
                break;
            }
        }
    }
    Ok(())
}

/// Consume one gap. A formal environment ends the surrounding paragraph
/// even when the next paragraph starts on the same physical line.
pub(super) fn append_prose(gap: &str, first_line: usize, prose: &mut Vec<ModuleItemIr>) {
    let before = prose.len();
    let mut para_buf: Vec<String> = Vec::new();
    let mut para_start_line: usize = 0;
    let flush_para =
        |buf: &mut Vec<String>, start_line: &mut usize, out: &mut Vec<ModuleItemIr>| {
            if buf.is_empty() {
                return;
            }
            let joined = buf.join(" ");
            let collapsed: String = joined.split_whitespace().collect::<Vec<_>>().join(" ");
            buf.clear();
            if !collapsed.is_empty() {
                out.push(ModuleItemIr::Narrative {
                    text: collapsed,
                    line: *start_line,
                });
            }
            *start_line = 0;
        };

    for (idx, raw_line) in gap.lines().enumerate() {
        let line_no = first_line + idx;
        let trimmed = strip_line_comment(raw_line).trim();
        if trimmed.is_empty() || trimmed.starts_with("\\begin{document}") {
            flush_para(&mut para_buf, &mut para_start_line, prose);
            continue;
        }
        if trimmed.starts_with("\\import{")
            || trimmed.starts_with("\\documentclass")
            || trimmed.starts_with("\\usepackage")
            || trimmed.starts_with("\\end{document}")
            || trimmed.starts_with("\\maketitle")
            || trimmed.starts_with("\\tableofcontents")
        {
            flush_para(&mut para_buf, &mut para_start_line, prose);
            continue;
        }

        let heading_cmd: Option<(&str, u8)> = [
            ("\\chapter", 1),
            ("\\section", 1),
            ("\\subsection", 2),
            ("\\subsubsection", 3),
            ("\\paragraph", 4),
            ("\\title", 1),
        ]
        .into_iter()
        .find(|(cmd, _)| {
            trimmed.strip_prefix(cmd).is_some_and(|rest| {
                rest.is_empty()
                    || rest.starts_with('{')
                    || rest.starts_with('*')
                    || rest.starts_with('[')
                    || rest.starts_with(' ')
            })
        });

        if let Some((cmd, level)) = heading_cmd {
            if let Some((title_text, after)) = extract_braced_arg(trimmed, cmd.len()) {
                flush_para(&mut para_buf, &mut para_start_line, prose);
                let explicit_label = trimmed[after..]
                    .find("\\label")
                    .and_then(|lp| extract_braced_arg(&trimmed[after..], lp + "\\label".len()))
                    .map(|(l, _)| l);
                prose.push(ModuleItemIr::Heading {
                    level,
                    id: explicit_label.unwrap_or_default(),
                    text: title_text,
                    line: line_no,
                });
                continue;
            }
        }

        if prose.len() > before && trimmed.starts_with("\\label{") {
            if let Some(ModuleItemIr::Heading { id, line, .. }) = prose.last_mut() {
                if id.is_empty() && *line + 1 == line_no {
                    if let Some((lbl, _)) = extract_braced_arg(trimmed, "\\label".len()) {
                        *id = lbl;
                        continue;
                    }
                }
            }
        }

        if para_buf.is_empty() {
            para_start_line = line_no;
        }
        para_buf.push(trimmed.to_string());
    }
    flush_para(&mut para_buf, &mut para_start_line, prose);
}
