//! Versioned, untrusted proof DAGs. A frame may hold several records, sharing
//! nodes across roots. Global names are mapped by the caller, never persisted
//! as process-local IDs. All references point backwards in typed tables.
//!
//! Decoding checks syntax, types and resource limits. Only independent kernel
//! replay against the caller's *current* assumptions can produce a BuiltProof.

use std::collections::{BTreeSet, HashSet};
use std::fmt;
use std::ptr;

use felix_core::{
    counted_core_type_list_identity, counted_scoped_compatible_with_global_typing,
    counted_scoped_core_identity, CheckedFoundation, CoreContext, DecoderLimitFailure,
    DecoderLimits, DecoderResource, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore,
};

use crate::{
    derivation::DerivationNode, BuiltProof, HypothesisIx, ImportIx, KernelDerivation,
    KernelReplayLimits,
};

mod decode;
pub mod diagnostic;
mod encode;
#[cfg(test)]
mod tests;
mod wire;

pub use decode::decode;
pub use encode::encode;

/// A complete proof before any replacement by a reference to a sealed lemma.
#[derive(Clone, Debug)]
pub struct ProofRecord<G> {
    pub derivation: KernelDerivation<G>,
    pub imports: Vec<FrozenCheckedCore<G>>,
    pub context: CoreContext,
    pub hypotheses: Vec<ScopedCheckedCore<G>>,
    pub goal: ScopedCheckedCore<G>,
}

/// A candidate has no proof authority. Its claimed inputs are available only
/// for matching against the caller's own environment.
#[derive(Clone, Debug)]
pub struct ProofCandidate<G> {
    record: ProofRecord<G>,
    comparison_budget: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateError {
    Limit(DecoderLimitFailure),
    Invalid(&'static str),
    EnvironmentMismatch,
    ReplayFailed,
}

impl fmt::Display for CertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "proof certificate: {self:?}")
    }
}

impl std::error::Error for CertificateError {}

impl From<DecoderLimitFailure> for CertificateError {
    fn from(err: DecoderLimitFailure) -> Self {
        Self::Limit(err)
    }
}

type Result<T> = std::result::Result<T, CertificateError>;

fn check_depth(limits: DecoderLimits, depth: u64) -> Result<()> {
    if depth > limits.maximum_depth {
        return Err(DecoderLimitFailure {
            resource: DecoderResource::Depth,
            requested: depth.into(),
            limit: limits.maximum_depth,
        }
        .into());
    }
    Ok(())
}

// Separate cumulative bound for retyping and comparison. A small wire frame
// can name the same large term at many scopes. Count actual structural work.
fn structural_budget(limits: DecoderLimits) -> u64 {
    limits.maximum_nodes.saturating_mul(64)
}

fn charge(remaining: &mut u64) -> Result<()> {
    *remaining = remaining
        .checked_sub(1)
        .ok_or(CertificateError::Invalid("structural budget"))?;
    Ok(())
}

impl<G> ProofCandidate<G> {
    pub fn goal(&self) -> &ScopedCheckedCore<G> {
        &self.record.goal
    }

    pub fn imports(&self) -> &[FrozenCheckedCore<G>] {
        &self.record.imports
    }

    pub fn context(&self) -> &CoreContext {
        &self.record.context
    }

    pub fn hypotheses(&self) -> &[ScopedCheckedCore<G>] {
        &self.record.hypotheses
    }

    /// Which premise slots the candidate actually refers to. A shared subproof
    /// may occur at several assumption depths, so bound the inspection itself.
    pub fn used_imports_and_external_hypotheses(
        &self,
    ) -> Result<(BTreeSet<ImportIx>, BTreeSet<HypothesisIx>)> {
        self.dependencies_with_foundation(|_| true)
    }

    /// Inspect the same bounded DAG, rejecting foundation leaves outside a
    /// caller's proof language. This inspection supplies no proof authority.
    pub fn dependencies_with_foundation(
        &self,
        mut allowed: impl FnMut(felix_core::FoundationAxiomTag) -> bool,
    ) -> Result<(BTreeSet<ImportIx>, BTreeSet<HypothesisIx>)> {
        let usage = self.inspect_dependencies()?;
        if usage.foundations.iter().any(|&tag| !allowed(tag)) {
            return Err(CertificateError::Invalid("disallowed foundation fact"));
        }
        Ok((usage.imports, usage.hypotheses))
    }

    pub fn inspect_dependencies(&self) -> Result<ProofDependencies> {
        inspect_dependencies(&self.record.derivation)
    }
}

/// A bounded, read-only inventory. This is not a replay receipt.
#[derive(Debug)]
pub struct ProofDependencies {
    pub imports: BTreeSet<ImportIx>,
    pub hypotheses: BTreeSet<HypothesisIx>,
    pub foundations: BTreeSet<felix_core::FoundationAxiomTag>,
    pub nodes: usize,
}

/// Count each DAG node once, but resolve local indices at every distinct
/// assumption depth. Apply the same inspection bound to fresh and decoded DAGs.
pub fn inspect_dependencies<G>(derivation: &KernelDerivation<G>) -> Result<ProofDependencies> {
    let mut imports = BTreeSet::new();
    let mut hypotheses = BTreeSet::new();
    let mut foundations = BTreeSet::new();
    let mut nodes = HashSet::new();
    let mut seen = HashSet::new();
    let mut stack = vec![(derivation, 0u128)];
    let mut remaining = KernelReplayLimits::default().maximum_nodes();
    while let Some((proof, depth)) = stack.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or(CertificateError::Invalid("inspection budget"))?;
        if !seen.insert((ptr::from_ref(proof.node()), depth)) {
            continue;
        }
        nodes.insert(ptr::from_ref(proof.node()));
        match proof.node() {
            DerivationNode::UseFoundationFact(tag) => {
                foundations.insert(*tag);
            }
            DerivationNode::UseImportedFact(ix) => {
                imports.insert(*ix);
            }
            DerivationNode::UseLocalHypothesis(HypothesisIx(ix)) => {
                if let Some(external) = (*ix as u128).checked_sub(depth) {
                    hypotheses.insert(HypothesisIx(external as usize));
                }
            }
            _ => stack.extend(proof.children_with_hypothesis_depth(depth)),
        }
    }
    Ok(ProofDependencies {
        imports,
        hypotheses,
        foundations,
        nodes: nodes.len(),
    })
}

impl<G: Clone + Ord> ProofCandidate<G> {
    /// The caller supplies the exact ordered table of facts already justified
    /// in this run. Never populate it from candidate.imports().
    pub fn replay(
        &self,
        foundation: &CheckedFoundation,
        gt: &GlobalTyping<G>,
        trusted_imports: &[FrozenCheckedCore<G>],
        expected_context: &CoreContext,
        expected_hypotheses: &[ScopedCheckedCore<G>],
        expected_goal: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>> {
        use CertificateError::EnvironmentMismatch;
        let (contexts, mut work) = counted_core_type_list_identity(
            self.comparison_budget,
            self.context(),
            expected_context,
        );
        if contexts != Ok(true)
            || trusted_imports.len() != self.imports().len()
            || expected_hypotheses.len() != self.hypotheses().len()
        {
            return Err(EnvironmentMismatch);
        }

        let mut compare = |actual: &ScopedCheckedCore<G>, expected: &ScopedCheckedCore<G>| {
            let (equal, after) = counted_scoped_core_identity(work, actual, expected);
            let (valid, after) = counted_scoped_compatible_with_global_typing(after, gt, expected);
            work = after;
            if equal != Ok(true) || valid.is_err() {
                return Err(EnvironmentMismatch);
            }
            Ok(())
        };
        compare(self.goal(), expected_goal)?;
        for (actual, expected) in self.hypotheses().iter().zip(expected_hypotheses) {
            compare(actual, expected)?;
        }
        for (actual, expected) in self.imports().iter().zip(trusted_imports) {
            compare(
                &actual.embed_in_context(CoreContext::empty()),
                &expected.embed_in_context(CoreContext::empty()),
            )?;
        }
        // In particular, never return an unchecked conversion cost via an error.
        let proven = BuiltProof::replay(
            foundation,
            gt,
            trusted_imports,
            expected_context,
            expected_hypotheses,
            &self.record.derivation,
        )
        .map_err(|_| CertificateError::ReplayFailed)?;
        compare(proven.statement(), expected_goal)?;
        Ok(proven)
    }
}
