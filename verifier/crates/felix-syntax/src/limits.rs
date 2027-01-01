//! Deterministic resource limits for untrusted Felix source.

use std::fmt;

/// A limit was reached before the source could be processed completely.
/// This is not a syntax error or a partial parse.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourceLimit {
    pub resource: &'static str,
    pub limit: usize,
}

impl fmt::Display for ResourceLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} limit exceeded (maximum {})",
            self.resource, self.limit
        )
    }
}

impl std::error::Error for ResourceLimit {}

impl ResourceLimit {
    pub(crate) const fn new(resource: &'static str, limit: usize) -> Self {
        Self { resource, limit }
    }

    pub(crate) fn check(self, amount: usize) -> Result<(), Self> {
        if amount > self.limit {
            Err(self)
        } else {
            Ok(())
        }
    }

    pub(crate) const fn budget(self) -> Budget {
        Budget {
            bound: self,
            remaining: self.limit,
        }
    }
}

#[derive(Debug)]
pub(crate) struct Budget {
    bound: ResourceLimit,
    remaining: usize,
}

impl Budget {
    pub(crate) fn consume(&mut self, amount: usize) -> Result<(), ResourceLimit> {
        self.remaining = self.remaining.checked_sub(amount).ok_or(self.bound)?;
        Ok(())
    }

    pub(crate) fn remaining(&self) -> usize {
        self.remaining
    }

    /// Apply a tighter limit to a single operation without refunding its work
    /// to the parent budget when an error triggers a diagnostic retry.
    pub(crate) fn within<R>(
        &mut self,
        limit: ResourceLimit,
        f: impl FnOnce(&mut Budget) -> R,
    ) -> R {
        if self.remaining <= limit.limit {
            return f(self);
        }
        let mut inner = limit.budget();
        let result = f(&mut inner);
        self.remaining -= limit.limit - inner.remaining;
        result
    }
}

// Check input length before allocating per-token keys or chart columns. The
// chart and forest limits apply even to grammars with just one semantic result.
pub(crate) const BLOCK_TOKENS: ResourceLimit = ResourceLimit::new("tokens per block", 65_536);
pub(crate) const CHART_ITEMS: ResourceLimit = ResourceLimit::new("Earley chart items", 1 << 20);
pub(crate) const BACKPOINTERS: ResourceLimit = ResourceLimit::new("Earley backpointers", 1 << 20);
pub(crate) const PARSE_WORK: ResourceLimit = ResourceLimit::new("Earley work per block", 8 << 20);
pub(crate) const MODULE_WORK: ResourceLimit =
    ResourceLimit::new("parser work per module", 128 << 20);

// Count both head declarations and their expansions. Include the static core
// on each rebuild so many tiny syntax changes cannot evade the aggregate cap.
pub(crate) const SYNTAX_ENTRIES: ResourceLimit = ResourceLimit::new("syntax entries", 16_384);
pub(crate) const PATTERN_WIDTH: ResourceLimit = ResourceLimit::new("syntax pattern width", 512);
pub(crate) const SYNTAX_SYMBOLS: ResourceLimit = ResourceLimit::new("syntax symbols", 131_072);
pub(crate) const GRAMMAR_SIZE: ResourceLimit = ResourceLimit::new("grammar size", 524_288);
pub(crate) const MODULE_GRAMMAR: ResourceLimit =
    ResourceLimit::new("grammar construction per module", 8 << 20);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        adapt_lexicon_for_chunk, scan_complete_verification_text, FelixParser, Lexicon,
        ParseChunkError, SourceDescriptor, SyntaxAdaptError,
    };

    #[test]
    fn wide_declaration_is_rejected_before_publishing_syntax() {
        let source = format!(
            "\\begin{{definition}}\\label{{wide}} $\\wide{} = x$. \\end{{definition}}",
            "{x}".repeat(PATTERN_WIDTH.limit / 3 + 1)
        );
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("wide.tex"), &source).unwrap();
        let mut lexicon = Lexicon::builtins();
        assert_eq!(
            adapt_lexicon_for_chunk(&mut lexicon, &scan.chunks[0]),
            Err(SyntaxAdaptError::ResourceLimit(PATTERN_WIDTH))
        );
        assert_eq!(lexicon, Lexicon::builtins());
    }

    #[test]
    fn direct_parser_checks_arity_before_expanding_a_manual_lexicon() {
        let mut lexicon = Lexicon::empty();
        lexicon.prefix_predicates.push((
            crate::PrefixPredicate {
                command: "p".into(),
                arity: usize::MAX,
            },
            crate::Marker::from("p"),
        ));
        let parser = FelixParser::from_lexicon(&lexicon);
        assert!(matches!(
            parser.parse_block(&[]),
            Err(ParseChunkError::ResourceLimit(PATTERN_WIDTH))
        ));
    }

    #[test]
    fn rebuilding_a_parser_debits_the_same_module_budget() {
        let lexicon = Lexicon::builtins();
        let mut builds = MODULE_GRAMMAR.budget();
        let parser = FelixParser::build(&lexicon, &mut builds);
        assert!(matches!(
            parser.parse_block(&[]),
            Err(ParseChunkError::NoParse(_))
        ));
        builds.consume(builds.remaining()).unwrap();
        let rebuilt = FelixParser::build(&lexicon, &mut builds);
        assert!(matches!(
            rebuilt.parse_block(&[]),
            Err(ParseChunkError::ResourceLimit(MODULE_GRAMMAR))
        ));
    }
}
