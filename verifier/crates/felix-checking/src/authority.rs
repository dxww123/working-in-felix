//! Fact authority, escape-hatch tracking, and authorization descriptors
//! (`Felix.Checking.Authority`).

/// Escape hatch categories matching `Felix.Checking.Authority.EscapeKind`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum EscapeKind {
    SourceAxiom,
    Omitted,
}

/// Bitmask of escape hatch kinds (`bit 0 = SourceAxiom`, `bit 1 = Omitted`).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct EscapeKinds(u8);

impl EscapeKinds {
    pub const EMPTY: Self = Self(0);
    pub const SOURCE_AXIOM: Self = Self(1 << 0);
    pub const OMITTED: Self = Self(1 << 1);

    pub const fn from_kind(kind: EscapeKind) -> Self {
        match kind {
            EscapeKind::SourceAxiom => Self::SOURCE_AXIOM,
            EscapeKind::Omitted => Self::OMITTED,
        }
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn contains(self, kind: EscapeKind) -> bool {
        (self.0 & Self::from_kind(kind).0) != 0
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn bits(self) -> u8 {
        self.0
    }
}

/// Authority safety status (`Clean` vs non-empty `EscapeHatchBacked`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum AuthoritySafety {
    Clean,
    EscapeHatchBacked(EscapeKinds),
}

impl AuthoritySafety {
    pub const fn from_escapes(escapes: EscapeKinds) -> Self {
        if escapes.is_empty() {
            Self::Clean
        } else {
            Self::EscapeHatchBacked(escapes)
        }
    }

    pub const fn escapes(self) -> EscapeKinds {
        match self {
            Self::Clean => EscapeKinds::EMPTY,
            Self::EscapeHatchBacked(e) => e,
        }
    }

    pub const fn is_clean(self) -> bool {
        matches!(self, Self::Clean)
    }

    pub const fn combine(self, other: Self) -> Self {
        Self::from_escapes(self.escapes().union(other.escapes()))
    }

    pub const fn add_escape(self, kind: EscapeKind) -> Self {
        Self::from_escapes(self.escapes().union(EscapeKinds::from_kind(kind)))
    }
}

/// Content-addressed digest of an external verification contract. Single-tier
/// `compute` and complete-chain `from_request` use separate versioned domains.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PreparedRequestId(pub [u8; 32]);

/// Sorted unique ATP provenance, shared by sealed facts and imported snapshots.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PreparedRequestSet(pub(crate) std::sync::Arc<[PreparedRequestId]>);

impl std::ops::Deref for PreparedRequestSet {
    type Target = [PreparedRequestId];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl PreparedRequestSet {
    /// Merge two sorted lists, preserving the allocation if either already
    /// contains the union. Imported snapshots always retain their original set.
    pub(crate) fn merge(&mut self, source: &Self) {
        if source.is_empty() || self == source {
            return;
        }
        if self.is_empty() {
            self.0 = source.0.clone();
            return;
        }

        let mut union = Vec::with_capacity(self.len().max(source.len()));
        let (mut i, mut j) = (0, 0);
        while let (Some(&left), Some(&right)) = (self.get(i), source.get(j)) {
            match left.cmp(&right) {
                std::cmp::Ordering::Less => {
                    union.push(left);
                    i += 1;
                }
                std::cmp::Ordering::Equal => {
                    union.push(left);
                    i += 1;
                    j += 1;
                }
                std::cmp::Ordering::Greater => {
                    union.push(right);
                    j += 1;
                }
            }
        }
        union.extend_from_slice(&self[i..]);
        union.extend_from_slice(&source[j..]);
        if union.len() != self.len() {
            self.0 = if union.len() == source.len() {
                source.0.clone()
            } else {
                union.into()
            };
        }
    }
}

impl From<std::collections::BTreeSet<PreparedRequestId>> for PreparedRequestSet {
    fn from(ids: std::collections::BTreeSet<PreparedRequestId>) -> Self {
        Self(ids.into_iter().collect())
    }
}

impl FromIterator<PreparedRequestId> for PreparedRequestSet {
    fn from_iter<T: IntoIterator<Item = PreparedRequestId>>(iter: T) -> Self {
        let mut ids: Vec<_> = iter.into_iter().collect();
        ids.sort_unstable();
        ids.dedup();
        Self(ids.into())
    }
}

impl Extend<PreparedRequestId> for PreparedRequestSet {
    fn extend<T: IntoIterator<Item = PreparedRequestId>>(&mut self, iter: T) {
        self.merge(&iter.into_iter().collect());
    }
}

impl PreparedRequestId {
    /// Single-tier v2 encoding: domain, dialect byte, mode byte, payload bytes.
    pub fn compute(dialect_tag: u8, mode_tag: u8, payload: &[u8]) -> Self {
        let mut hasher = felix_store::Sha256::new();
        hasher.update(b"felix-prepared-request-v2");
        hasher.update(&[dialect_tag, mode_tag]);
        hasher.update(payload);
        Self(hasher.finalize().0)
    }

    /// Identify the complete submitted task, including its ordered fallback chain.
    /// This identifies the verification contract, not the tier that eventually wins.
    pub fn from_request(request: &felix_provers::PreparedVerificationRequest) -> Self {
        let mut hasher = felix_store::Sha256::new();
        hasher.update(b"felix-prepared-request-chain-v1\0");
        let mut current = Some(request);
        while let Some(tier) = current {
            let dialect_byte = match tier.dialect {
                felix_provers::VerificationDialect::Fof => 0,
                felix_provers::VerificationDialect::Th0 => 1,
            };
            let mode_byte = match tier.mode {
                felix_provers::VampireTaskMode::Theorem => 0,
                felix_provers::VampireTaskMode::Contradiction => 1,
            };
            hasher.update(&[1, dialect_byte, mode_byte]);
            hasher.update(&(tier.problem_text.len() as u64).to_be_bytes());
            hasher.update(tier.problem_text.as_bytes());
            current = tier.fallback.as_deref();
        }
        hasher.update(&[0]);
        Self(hasher.finalize().0)
    }
}

/// The existing wire tag covers two replayed statements. Validation must
/// still check the specific law against its schema or selector pair.
pub(crate) const REDUCT_EXACT_OR_SELECTOR_DISTINCT: u8 = 8;

/// Kernel construction families matching `KernelConstructionDescriptor`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum KernelConstructionDescriptor {
    FoundationLeaf,
    GuardedFoundationRules,
    CheckedDefinitionEquation,
    CheckedDefinitionProjection,
    CheckedSetConstructionExtensionality,
    CheckedStructureLaw(u8),
    CheckedImplementationDefinition,
    CheckedDerivedConstruction,
}

/// Direct authorization evidence for a committed fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DirectAuthorization {
    CheckedKernelConstruction(KernelConstructionDescriptor),
    CheckedSourceProof {
        /// Unique complete prepared-task IDs, including dependencies inherited
        /// from cited ATP-backed facts. Deferred tasks still require the CLI executor.
        external_requests: std::sync::Arc<[PreparedRequestId]>,
    },
    SourceAxiomAuthorization,
    OmittedAuthorization,
}

/// Public authority record attached to every committed fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FactAuthority {
    pub marker: String,
    pub safety: AuthoritySafety,
    pub authorization: DirectAuthorization,
}

impl FactAuthority {
    pub(crate) fn has_pending_requests(&self) -> bool {
        matches!(&self.authorization, DirectAuthorization::CheckedSourceProof {
            external_requests
        } if !external_requests.is_empty())
    }

    pub fn kernel(marker: impl Into<String>, desc: KernelConstructionDescriptor) -> Self {
        Self {
            marker: marker.into(),
            safety: AuthoritySafety::Clean,
            authorization: DirectAuthorization::CheckedKernelConstruction(desc),
        }
    }

    pub fn source_axiom(marker: impl Into<String>) -> Self {
        Self {
            marker: marker.into(),
            safety: AuthoritySafety::EscapeHatchBacked(EscapeKinds::SOURCE_AXIOM),
            authorization: DirectAuthorization::SourceAxiomAuthorization,
        }
    }

    pub fn omitted(marker: impl Into<String>, inherited: AuthoritySafety) -> Self {
        Self {
            marker: marker.into(),
            safety: inherited.add_escape(EscapeKind::Omitted),
            authorization: DirectAuthorization::OmittedAuthorization,
        }
    }

    pub fn source_proof(
        marker: impl Into<String>,
        safety: AuthoritySafety,
        external_requests: Vec<PreparedRequestId>,
    ) -> Self {
        Self {
            marker: marker.into(),
            safety,
            authorization: DirectAuthorization::CheckedSourceProof {
                external_requests: external_requests.into(),
            },
        }
    }
}
