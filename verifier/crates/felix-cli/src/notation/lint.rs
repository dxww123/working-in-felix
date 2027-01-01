//! Notation is a source check, not a proof rule. Use the captured bytes and
//! the scanner's original block order. No patterns are inferred from TeX.
use super::{heads, Head, HeadKind, MathHintKind, PhraseKind};
use crate::diagnostics::Record;
use felix_syntax::{Block, Location, Token, VerificationScan};
use std::ops::Range;

pub(crate) struct Annotation {
    pub directive: Range<usize>,
    pub head: Option<Location>,
    pub attached: Vec<Range<usize>>,
    pub suppressed: usize,
}

#[derive(Default)]
struct Selector<'a> {
    category: Option<&'a str>,
    arity: Option<usize>,
    marker: Option<&'a str>,
}

impl<'a> Selector<'a> {
    /// Only an adjacent '[' opens a selector. In '@render [x]' the bracket
    /// belongs to the template, just as in build_notation.py.
    fn parse(tail: &'a str) -> Option<Self> {
        let Some(s) = tail.strip_prefix('[') else {
            return (tail.starts_with(char::is_whitespace) && !tail.trim().is_empty())
                .then(Self::default);
        };
        let (key, template) = s.split_once(']')?;
        if !template.starts_with(char::is_whitespace) || template.trim().is_empty() {
            return None;
        }
        let (kind, marker) = match key.split_once(':') {
            Some((kind, m))
                if !m.is_empty() && m.chars().all(|c| c == '_' || c.is_alphanumeric()) =>
            {
                (kind, Some(m))
            }
            Some(_) => return None,
            None => (key, None),
        };
        let (cat, arity) = match kind.split_once('/') {
            Some((c, n)) if n.bytes().all(|b| b.is_ascii_digit()) => (c, Some(n.parse().ok()?)),
            Some(_) => return None,
            None => (kind, None),
        };
        Some(Self {
            category: Some(cat),
            arity,
            marker,
        })
    }

    fn matches(&self, head: &Head) -> bool {
        let HeadKind::Math(kind) = head.kind else {
            return false;
        };
        self.category.is_none_or(|cat| {
            cat == kind.name()
                || matches!(
                    (kind, cat),
                    (MathHintKind::Relation, "relation_neg")
                        | (MathHintKind::Predicate, "predicate_neg")
                )
        }) && self.arity.is_none_or(|n| n == head.params.len())
            && self.marker.is_none_or(|m| m == head.marker)
    }
}

fn render_error(heads: &[Head], tail: &str) -> Option<Record> {
    // Even a forged [operator/2] cannot give an English declaration a symbol.
    if let [Head {
        kind: HeadKind::Prose(kind),
        ..
    }] = heads
    {
        let phrase = match kind {
            PhraseKind::Adj => "an English adjective phrase",
            PhraseKind::Verb => "an English verb phrase",
            PhraseKind::Noun => "an English noun phrase",
        };
        return Some(Record {
            code: "NOTATION_RENDER_ON_PROSE",
            message: format!("@render cannot replace {phrase}."),
            found: Some(kind.name().into()),
            help: vec![
                "Remove this @render and its attached @hide directives.".into(),
                "Keep the English wording, @doc and formal statement unchanged.".into(),
            ],
            ..Record::default()
        });
    }
    if heads.is_empty() {
        return Some(Record {
            code: "NOTATION_ORPHAN_DIRECTIVE",
            message: "@render has no declaration head here.".into(),
            help: vec!["Place @render inside the declaration of a mathematical symbol.".into()],
            ..Record::default()
        });
    }
    if let Some(selector) = Selector::parse(tail) {
        let mut matching = heads.iter().filter(|h| selector.matches(h));
        if matching.next().is_some() && matching.next().is_none() {
            return None;
        }
    }
    let expected: Vec<_> = heads
        .iter()
        .take(12)
        .map(|h| format!("@render[{}/{}:{}]", h.kind.name(), h.params.len(), h.marker))
        .collect();
    Some(Record {
        code: "NOTATION_BAD_SELECTOR",
        message: "Expected a nonempty template for exactly one mathematical declaration head."
            .into(),
        found: Some(
            tail.split_whitespace()
                .next()
                .unwrap_or("")
                .chars()
                .take(96)
                .collect(),
        ),
        help: vec![format!(
            "Select one of {} followed by a space and the template.",
            expected.join(", ")
        )],
        expected,
        ..Record::default()
    })
}

#[derive(Clone, Copy)]
enum Attachment {
    None,
    Allowed,
    Rejected,
}

/// A directive occupies its own physical comment line. Such a line cannot
/// contain either boundary token, so line comparison suffices even for
/// multiple formal blocks sharing a line.
pub(crate) fn lint(text: &str, scan: &VerificationScan, blocks: &[Block]) -> Vec<Record> {
    debug_assert_eq!(scan.chunks.len(), blocks.len());
    let mut errors: Vec<Record> = Vec::new();
    if !text.contains("@render") && !text.contains("@hide") {
        return errors;
    }
    let mut index = 0;
    let mut current = None;
    let mut targets = Vec::new();
    let mut declaration = "";
    let mut attachment = Attachment::None;
    let body = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut end = text.len() - body.len();
    for (row, raw) in body.split_inclusive('\n').enumerate() {
        end += raw.len();
        let Some(comment) = raw.trim_start_matches([' ', '\t']).strip_prefix('%') else {
            continue;
        };
        let directive = comment.trim_start_matches([' ', '\t']);
        let Some((name, tail)) = ["@render", "@hide"].into_iter().find_map(|name| {
            directive
                .strip_prefix(name)
                .filter(|t| !t.starts_with(|c: char| c == '_' || c.is_alphanumeric()))
                .map(|t| (name, t))
        }) else {
            continue;
        };
        let line = row + 1;
        while index < blocks.len() && scan.chunks[index].last().unwrap().location.line <= line {
            index += 1;
        }
        let owner =
            (index < blocks.len() && scan.chunks[index][0].location.line < line).then_some(index);
        if current != owner {
            current = owner;
            targets = owner.map_or_else(Vec::new, |i| heads(&blocks[i]));
            declaration = owner
                .and_then(|i| {
                    scan.chunks[i].iter().find_map(|t| match &t.value {
                        Token::Label(s) => Some(s.as_str()),
                        _ => None,
                    })
                })
                .unwrap_or("");
            attachment = Attachment::None;
        }
        let range = end - directive.len()..end - raw.len() + raw.trim_end().len();
        let mut record = if name == "@render" {
            let candidates = super::render_targets(owner.map(|i| &blocks[i]), &targets, tail);
            match render_error(candidates, tail) {
                None => {
                    attachment = Attachment::Allowed;
                    continue;
                }
                Some(error) => {
                    attachment = Attachment::Rejected;
                    error
                }
            }
        } else {
            match attachment {
                Attachment::Allowed if tail.starts_with(char::is_whitespace) && !tail.trim().is_empty() => continue,
                Attachment::Rejected => {
                    if let Some(last) = errors.last_mut() {
                        let info = last.annotation.as_mut().unwrap();
                        if info.suppressed == 0 && info.attached.len() < 8 {
                            info.attached.push(range);
                        } else {
                            last.proof.truncated = true;
                        }
                    }
                    continue;
                }
                _ => Record {
                    code: "NOTATION_ORPHAN_HIDE",
                    message: "@hide requires an argument and a preceding @render in the same declaration.".into(),
                    help: vec!["Remove the orphan @hide or attach it to a valid mathematical template.".into()],
                    ..Record::default()
                }
            }
        };
        // Keep one record beyond the normal transport budget to report
        // truncation without retaining a large Record per invalid comment.
        if errors.len() > crate::diagnostics::MAX_DIAGNOSTICS
            && !crate::env_flag_enabled("FELIX_VERIFICATION_LEDGER")
        {
            errors
                .last_mut()
                .unwrap()
                .annotation
                .as_mut()
                .unwrap()
                .suppressed += 1;
            continue;
        }
        record.phase = "notation";
        record.proof.declaration = declaration.to_owned();
        record.proof.location = Some(Location::anonymous(line, raw.len() - directive.len() + 1));
        record.annotation = Some(Box::new(Annotation {
            directive: range,
            head: match targets.as_slice() {
                [head] => Some(head.location.clone()),
                _ => owner.map(|i| blocks[i].location().clone()),
            },
            attached: vec![],
            suppressed: 0,
        }));
        errors.push(record);
    }
    errors
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    fn check(src: &str) -> Vec<Record> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("test.tex"), src).unwrap();
        let mut lexicon = Lexicon::builtins();
        let blocks: Vec<_> = scan
            .chunks
            .iter()
            .enumerate()
            .map(|(i, c)| {
                felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    &mut lexicon,
                    c,
                    scan.chunk_fixities[i],
                )
                .unwrap();
                FelixParser::from_lexicon(&lexicon).parse_block(c).unwrap()
            })
            .collect();
        lint(src, &scan, &blocks)
    }

    #[test]
    fn cannot_reclassify_prose_and_ranges_are_physical_utf8() {
        let src = "\u{feff}先看看 @render\n".to_owned()
            + r"\begin{definition}\label{nice}
    % @doc This is an ordinary @render example.
    % @render[operator/2] #1∈C(#2)
    %@hide #2
    $x$ is nice with $y$ iff $x=y$.
\end{definition}
\begin{abbreviation}\label{another}
    %@render #1
    $x$ is a friend of $y$ iff $x=y$.
\end{abbreviation}";
        let src = src.replace('\n', "\r\n");
        let errors = check(&src);
        assert_eq!(errors.len(), 2);
        assert!(errors.iter().all(|e| e.code == "NOTATION_RENDER_ON_PROSE"));
        assert_eq!(errors[0].proof.declaration, "nice");
        assert_eq!(errors[0].found.as_deref(), Some("adj"));
        assert_eq!(errors[1].found.as_deref(), Some("noun"));
        let spans = crate::diagnostics::source::locate(&src, &errors[0]);
        assert_eq!(
            (&src[spans[0].range.clone()], spans[0].line, spans[0].column),
            ("@render[operator/2] #1∈C(#2)", 4, 7)
        );
        assert_eq!(&src[spans[2].range.clone()], "@hide #2");
    }

    #[test]
    fn only_independent_comment_lines_are_directives() {
        let src = r"Text: \% @render, not a directive.
% ordinary @render
% @rendering
% @render this is an orphan
\begin{definition}\label{same}
% @render[relation_neg/0:same] ≠
% @render[relation/2] =
% @render [x]
$x\sameAs y$ iff $x=y$.
% example @render[adj/1] ignored
\end{definition}
\begin{lemma}\label{reflexive}
% @hide #1
$x=x$.
\end{lemma}";
        let errors = check(src);
        assert_eq!(
            errors.iter().map(|e| e.code).collect::<Vec<_>>(),
            [
                "NOTATION_ORPHAN_DIRECTIVE",
                "NOTATION_BAD_SELECTOR",
                "NOTATION_ORPHAN_HIDE"
            ]
        );
        assert_eq!(errors[1].expected, ["@render[relation/0:same]"]);
        assert_eq!(errors[2].proof.declaration, "reflexive");
    }

    #[test]
    fn selectors_must_identify_exactly_one_field() {
        let field = |name: &str| Head {
            kind: HeadKind::Math(MathHintKind::StructOp),
            marker: name.to_owned(),
            params: vec![None],
            location: Location::anonymous(1, 1),
        };
        let fields = [field("first"), field("second")];
        assert!(render_error(&fields[..1], " [#1]").is_none());
        assert!(render_error(&fields[..1], "#1").is_some());
        assert!(render_error(&fields, "[structop/1:second] #1").is_none());
        for tail in [
            " #1",
            "[structop] #1",
            "[structop/1] #1",
            "[structop/1:bogus] #1",
            "[structop/1:first]",
            "[structop/1:first]#1",
            "[structop_neg/1:first] #1",
            "[structop/1:second #1",
        ] {
            assert_eq!(
                render_error(&fields, tail).unwrap().code,
                "NOTATION_BAD_SELECTOR",
                "{tail}"
            );
        }
    }
}
