//! A trial is an in-memory, fresh verification. The only edit supported is
//! replacing one marker in one reference token in an explicit proof.
use super::*;
use diagnostics::source::{markers, reference_ranges, Span};
use felix_syntax::{SourceDescriptor, Token, VerificationScan};
use std::path::Path;

#[derive(Clone)]
pub(crate) struct Candidate {
    pub id: String,
    pub snapshot: String,
    path: PathBuf,
    range: std::ops::Range<usize>,
    pub original: String,
    pub replacement: String,
    pub basis: String,
}

impl Candidate {
    pub fn new(
        path: &Path,
        text: &str,
        span: &Span,
        snapshot: &str,
        replacement: String,
        basis: String,
    ) -> Option<Self> {
        let range = span.range.clone();
        let original = text.get(range.clone())?.to_owned();
        let key = format!(
            "felix-trial-v1/{snapshot}/{}/{}/{}/{original}/{replacement}",
            ContentHash::sha256(path.as_os_str().as_encoded_bytes()).to_hex(),
            range.start,
            range.end
        );
        let id = ContentHash::sha256(key.as_bytes()).to_hex();
        let edit = Self {
            id,
            snapshot: snapshot.into(),
            path: path.into(),
            range,
            original,
            replacement,
            basis,
        };
        let scan =
            felix_syntax::scan_complete_verification_text(SourceDescriptor::anonymous(), text)
                .ok()?;
        edit.validate(text, &scan)?;
        Some(edit)
    }
    pub fn json(&self) -> String {
        use crate::diagnostics::q;
        diagnostics::object(&[
            ("candidate_id", q(&self.id)),
            ("basis", q(&self.basis)),
            ("verification_status", q("unverified")),
            (
                "edit_range",
                diagnostics::object(&[
                    ("path", q(&clean_path_string(&self.path))),
                    ("start_byte", self.range.start.to_string()),
                    ("end_byte", self.range.end.to_string()),
                ]),
            ),
            ("original", q(&self.original)),
            ("replacement", q(&self.replacement)),
            ("snapshot_id", q(&self.snapshot)),
        ])
    }

    fn validate(&self, text: &str, scan: &VerificationScan) -> Option<(String, VerificationScan)> {
        if self.original == self.replacement
            || !self
                .replacement
                .starts_with(|c: char| c.is_ascii_alphabetic())
            || !self
                .replacement
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || self.replacement.len() > 192
            || text.get(self.range.clone())? != self.original
        {
            return None;
        }
        let mut patched = text.to_owned();
        patched.replace_range(self.range.clone(), &self.replacement);
        if patched.len() > felix_syntax::SourceGraphLimits::default().module_bytes {
            return None;
        }
        let desc = scan.chunks.first()?.first()?.location.source.clone();
        let after = felix_syntax::scan_complete_verification_text(desc, &patched).ok()?;
        if scan.imports != after.imports
            || scan.chunk_fixities != after.chunk_fixities
            || scan.chunks.len() != after.chunks.len()
        {
            return None;
        }
        let mut changed = false;
        for (i, (before, next)) in scan.chunks.iter().zip(&after.chunks).enumerate() {
            if before.len() != next.len() {
                return None;
            }
            for (t, u) in before.iter().zip(next) {
                if t.value == u.value {
                    continue;
                }
                if changed
                    || i == 0
                    || !matches!(&before.first()?.value,Token::BeginEnv(s) if s=="proof")
                    || !matches!(&before.last()?.value,Token::EndEnv(s) if s=="proof")
                    || !scan.chunks[i - 1]
                        .iter()
                        .any(|t| matches!(t.value, Token::Label(_)))
                {
                    return None;
                }
                let index = reference_ranges(text, t)?
                    .iter()
                    .position(|v| *v == self.range)?;
                let mut expected = t.value.clone();
                if markers(&expected)?.get(index)? != &self.original {
                    return None;
                }
                match &mut expected {
                    Token::CommandReference(_, names) | Token::Ref(names) => {
                        names[index].clone_from(&self.replacement)
                    }
                    _ => return None,
                }
                if expected != u.value {
                    return None;
                }
                changed = true;
            }
        }
        changed.then_some((patched, after))
    }
}

pub fn apply(
    graph: &mut ResolvedSourceGraph,
    policy: &module_pipeline::VerificationPolicy,
    edit: &Candidate,
) -> Result<(), String> {
    if current_binary_fingerprint().is_empty() {
        return Err("verifier identity unavailable".into());
    }
    let sources = module_pipeline::prepare_sources(graph, &[]);
    if diagnostics::bind_toolchain(&diagnostics::snapshot(&sources, policy)) != edit.snapshot {
        return Err("source, import graph, verifier or solver settings changed".into());
    }
    let total: usize = graph.modules.iter().map(|m| m.source_bytes.len()).sum();
    let module = graph
        .modules
        .iter_mut()
        .find(|m| m.canonical_path == edit.path)
        .ok_or("unknown candidate module")?;
    let text = std::str::from_utf8(&module.source_bytes).map_err(|_| "invalid source")?;
    let (patched, scan) = edit
        .validate(text, &module.scan)
        .ok_or("edit outside one explicit proof reference")?;
    if total - text.len() + patched.len() > felix_syntax::SourceGraphLimits::default().total_bytes {
        return Err("graph exceeds byte limit".into());
    }
    module.source_bytes = patched.into_bytes();
    module.scan = scan;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const TEXT: &str = r"\import{dep}
\begin{theorem}\label{claim} For all $x$ we have $x=x$. \end{theorem}
\begin{proof}
% \obv{comment}
Follows by \obv{left,typo}.
\end{proof}
\begin{theorem}\label{tail} For all $x$ we have $x=x$. \end{theorem}";

    fn propose(original: &str, replacement: &str) -> Option<Candidate> {
        let start = TEXT.find(original)?;
        let span = Span::new(TEXT, start..start + original.len(), "reference");
        Candidate::new(
            Path::new("root.tex"),
            TEXT,
            &span,
            "snapshot",
            replacement.into(),
            "test".into(),
        )
    }

    #[test]
    fn never_accept_header_prose_or_escape_edits() {
        for original in ["dep", "claim", "comment", "tail", "yp", "theorem"] {
            assert!(propose(original, "fixed").is_none(), "{original}");
        }
        for replacement in [
            "",
            "typo",
            "a,b",
            "a%",
            "x}. Omitted.",
            r"foo}\end{proof}",
            r"x}\import{other}",
            "a\nb",
            "µ",
            "{y}",
        ] {
            assert!(propose("typo", replacement).is_none(), "{replacement}");
        }
        let mut valid = propose("typo", "fixed").unwrap();
        let scan =
            felix_syntax::scan_complete_verification_text(SourceDescriptor::anonymous(), TEXT)
                .unwrap();
        let (patched, after) = valid.validate(TEXT, &scan).unwrap();
        assert_eq!(patched, TEXT.replace("typo", "fixed"));
        assert_eq!(scan.imports, after.imports);
        valid.original = "different".into();
        assert!(valid.validate(TEXT, &scan).is_none());
    }
}
