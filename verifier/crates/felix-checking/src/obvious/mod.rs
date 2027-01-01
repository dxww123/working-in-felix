//! Modular bounded kernel-replayable automatic theorem prover (`Felix.Checking.Obvious`).
//!
//! Layout mirrors Haskell `Felix/Checking/Obvious/`:
//! - `choice`: iterative stack-safe choice ownership forest (`Obvious/Choice.hs`).
//! - `conversion`: metered `ConversionPool` operations with `512`-unit preparatory slice (`Obvious/Conversion.hs`).
//! - `template`: compiled templates, eta-spine HO matching, counted shifted DAG identity (`Obvious/Template.hs`).
//! - `logical_view`: single-pass iterative head-residualized decomposition (`Obvious/LogicalView.hs`).
//! - `search`: shallow `TermId` / `FormulaId` / `TypeId` ground catalogue (`Obvious/Search.hs`).
//! - `equality`: branch-local proof-producing CC + product-state canonical BFS (`Obvious/Equality.hs`).
//! - `match_term`: FO rule projection (`RuleProjectionCursor`) & `UniversalHintCursor` (`Obvious/Match.hs`).
//! - `refutation`: resumable certified signed analytic tableau with delayed kernel replay (`Obvious/Refutation.hs`).
//! - `definitions`: `Pointwise` / `Exact` / `Membership` views & 5-slot `RootObservation`s.
//! - `driver`: two-phase cooperative focused + refutation engine (`Obvious/Driver.hs`).
//!
//! Every proof returned is a genuine `BuiltProof<GlobalId>` that passes independent replay
//! through `felix_kernel::replay_derivation` and `felix_kernel::replay_closed_derivation`,
//! with **zero** expansion of `felix-core` or `felix-kernel` TCB.

pub mod choice;
pub mod conversion;
pub mod definitions;
pub mod driver;
pub mod equality;
pub mod logical_view;
pub mod match_term;
pub(crate) mod observations;
pub mod refutation;
pub mod search;
pub mod template;

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use felix_core::{FrozenCheckedCore, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ConversionPool, ImportIx, ProofContext};

use crate::identity::GlobalId;
use crate::notion::NotionRegistry;

pub use conversion::PREPARATORY_CONVERSION_LIMIT;
pub use definitions::{
    classify_definition_view_kind, DefinitionViewKind, ObviousDefinitionView, RootObservation,
};

/// Default conversion work pool for one automatic proof request (`100,000,000`).
pub const DEFAULT_OBVIOUS_CONVERSION_POOL: ConversionPool = ConversionPool::new(100_000_000);

/// Canonical visible definition views indexed by defined head `GlobalId`
/// (`DefinitionPointwiseView`, `DefinitionExactView`, `DefinitionMembershipView`).
pub type DefinitionViewMap = BTreeMap<GlobalId, Vec<FrozenCheckedCore<GlobalId>>>;

/// Proof requirement (`Obvious/Driver.hs:357-360`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ProofRequirement {
    AnyObviousProof,
    MustUseCanonicalDefinition,
}

/// Which budget limit caused `ObviousError::ResourceExhausted` (`Obvious/Driver.hs:449-457`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ObviousLimit {
    FocusedWorkLimit,
    RefutationWorkLimit,
    ConversionOperationLimit,
    ConversionPoolLimit,
    GroundTermLimit,
    BranchNodeLimit,
    RuleInstanceLimit,
}

/// Structured failure variants mirroring Haskell `ObviousFailure` (`Obvious/Driver.hs:362-379`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObviousError {
    NoMatchingConclusion,
    AntecedentUnavailable,
    UndeterminedParameter(usize),
    FalsityPairUnavailable,
    UnsupportedHigherOrderInstantiation,
    UnsupportedTermOutsideUniverse,
    CanonicalDefinitionEvidenceRequired,
    RefutationSaturated,
    ResourceExhausted(ObviousLimit),
    MalformedInput(&'static str),
    RepeatedState,
    IntegrityFailure,
    ConversionFailed,
    RequiredConversionNotConvertible,
    ConversionAccountingInvariant,
}

impl ObviousError {
    /// True if failure was caused by exhausting any work, conversion, term, branch, or rule budget.
    #[inline]
    pub fn is_work_exhausted(&self) -> bool {
        matches!(self, Self::ResourceExhausted(_))
    }

    /// Short machine-readable tag for telemetry & error formatting.
    pub fn kind_tag(&self) -> &'static str {
        match self {
            Self::NoMatchingConclusion => "NoMatchingConclusion",
            Self::AntecedentUnavailable => "AntecedentUnavailable",
            Self::UndeterminedParameter(_) => "UndeterminedParameter",
            Self::FalsityPairUnavailable => "FalsityPairUnavailable",
            Self::UnsupportedHigherOrderInstantiation => "UnsupportedHigherOrderInstantiation",
            Self::UnsupportedTermOutsideUniverse => "UnsupportedTermOutsideUniverse",
            Self::CanonicalDefinitionEvidenceRequired => "CanonicalDefinitionEvidenceRequired",
            Self::RefutationSaturated => "RefutationSaturated",
            Self::ResourceExhausted(ObviousLimit::FocusedWorkLimit) => "Exhausted(FocusedWork)",
            Self::ResourceExhausted(ObviousLimit::RefutationWorkLimit) => {
                "Exhausted(RefutationWork)"
            }
            Self::ResourceExhausted(ObviousLimit::ConversionOperationLimit) => {
                "Exhausted(ConversionOp)"
            }
            Self::ResourceExhausted(ObviousLimit::ConversionPoolLimit) => {
                "Exhausted(ConversionPool)"
            }
            Self::ResourceExhausted(ObviousLimit::GroundTermLimit) => "Exhausted(GroundTerms)",
            Self::ResourceExhausted(ObviousLimit::BranchNodeLimit) => "Exhausted(Branches)",
            Self::ResourceExhausted(ObviousLimit::RuleInstanceLimit) => "Exhausted(RuleInstances)",
            Self::MalformedInput(_) => "MalformedInput",
            Self::RepeatedState => "RepeatedState",
            Self::IntegrityFailure => "IntegrityFailure",
            Self::ConversionFailed => "ConversionFailed",
            Self::RequiredConversionNotConvertible => "RequiredConversionNotConvertible",
            Self::ConversionAccountingInvariant => "ConversionAccountingInvariant",
        }
    }
}

impl std::fmt::Display for ObviousError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoMatchingConclusion => {
                write!(f, "obvious inference found no matching conclusion")
            }
            Self::AntecedentUnavailable => {
                write!(f, "obvious inference could not prove a required antecedent")
            }
            Self::UndeterminedParameter(slot) => {
                write!(
                    f,
                    "obvious inference left theorem parameter #{slot} undetermined"
                )
            }
            Self::FalsityPairUnavailable => {
                write!(f, "obvious inference found no contradictory pair")
            }
            Self::UnsupportedHigherOrderInstantiation => {
                write!(
                    f,
                    "obvious inference requires unsupported higher-order instantiation"
                )
            }
            Self::UnsupportedTermOutsideUniverse => {
                write!(
                    f,
                    "obvious inference encountered term outside frozen universe"
                )
            }
            Self::CanonicalDefinitionEvidenceRequired => {
                write!(f, "by definition requires canonical definition evidence")
            }
            Self::RefutationSaturated => {
                write!(
                    f,
                    "obvious refutation saturated without closing all branches"
                )
            }
            Self::ResourceExhausted(lim) => {
                write!(f, "obvious inference exhausted resource limit: {lim:?}")
            }
            Self::MalformedInput(msg) => write!(f, "malformed obvious request: {msg}"),
            Self::RepeatedState => write!(f, "obvious inference encountered repeated state"),
            Self::IntegrityFailure => write!(f, "obvious internal proof construction mismatch"),
            Self::ConversionFailed => write!(f, "obvious conversion failed"),
            Self::RequiredConversionNotConvertible => {
                write!(f, "obvious required conversion is not convertible")
            }
            Self::ConversionAccountingInvariant => {
                write!(f, "obvious conversion pool accounting invariant violated")
            }
        }
    }
}

/// Exact Haskell `defaultObviousBudget` (`Obvious/Driver.hs:396-423`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObviousBudget {
    pub focused_work_limit: usize,
    pub refutation_work_limit: usize,
    pub conversion_pool: ConversionPool,
    pub ground_term_limit: usize,
    pub branch_node_limit: usize,
    pub rule_instance_limit: usize,
    pub fact_domain_limit: usize,
}

impl Default for ObviousBudget {
    fn default() -> Self {
        Self {
            focused_work_limit: 30_000_000,
            refutation_work_limit: 10_000_000,
            conversion_pool: DEFAULT_OBVIOUS_CONVERSION_POOL,
            ground_term_limit: 100_000,
            branch_node_limit: 4_096,
            rule_instance_limit: 10_000,
            fact_domain_limit: 2,
        }
    }
}

impl ObviousBudget {
    /// Initial `div 4` slice used before recursive scope preparation (`Proof.hs:7335`).
    pub fn initial_slice(self) -> Self {
        Self {
            focused_work_limit: (self.focused_work_limit / 4).max(1),
            refutation_work_limit: (self.refutation_work_limit / 4).max(1),
            conversion_pool: ConversionPool::new((self.conversion_pool.amount() / 4).max(1)),
            ground_term_limit: (self.ground_term_limit / 4).max(1),
            branch_node_limit: (self.branch_node_limit / 4).max(1),
            rule_instance_limit: (self.rule_instance_limit / 4).max(1),
            fact_domain_limit: self.fact_domain_limit.max(1),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UniversalPolicy {
    Disabled,
    Existing(usize),
    Hinted(usize, usize), // (candidate attempts, hint turns)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessPolicy {
    Disabled,
    Existing {
        per_obligation: usize,
        request_attempts: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PremiseQueryPolicy {
    Disabled,
    Existing(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExistentialPolicy {
    Disabled,
    Supplied(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExtensionalityPolicy {
    Disabled,
    Membership(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndpointPolicy {
    Disabled,
    Applications(usize),
}

/// Exact Haskell `productionSearchPolicy` (`Obvious/Driver.hs:1196-1220`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SearchPolicy {
    pub endpoints: EndpointPolicy,
    pub extensionality: ExtensionalityPolicy,
    pub existentials: ExistentialPolicy,
    pub universals: UniversalPolicy,
    pub premise_queries: PremiseQueryPolicy,
    pub witnesses: WitnessPolicy,
}

impl Default for SearchPolicy {
    fn default() -> Self {
        Self::production()
    }
}

impl SearchPolicy {
    pub fn production() -> Self {
        Self {
            endpoints: EndpointPolicy::Applications(16),
            extensionality: ExtensionalityPolicy::Membership(1),
            existentials: ExistentialPolicy::Supplied(2),
            universals: UniversalPolicy::Hinted(32, 128),
            premise_queries: PremiseQueryPolicy::Existing(2),
            witnesses: WitnessPolicy::Existing {
                per_obligation: 4,
                request_attempts: 32,
            },
        }
    }

    pub fn disabled() -> Self {
        Self {
            endpoints: EndpointPolicy::Disabled,
            extensionality: ExtensionalityPolicy::Disabled,
            existentials: ExistentialPolicy::Disabled,
            universals: UniversalPolicy::Disabled,
            premise_queries: PremiseQueryPolicy::Disabled,
            witnesses: WitnessPolicy::Disabled,
        }
    }
}

/// Backwards-compatible compact limit configuration passed by existing callers.
#[derive(Clone, Copy, Debug)]
pub struct ObviousLimits {
    pub max_depth: usize,
    pub conversion_pool: ConversionPool,
}

impl Default for ObviousLimits {
    fn default() -> Self {
        Self {
            max_depth: 6,
            conversion_pool: DEFAULT_OBVIOUS_CONVERSION_POOL,
        }
    }
}

/// Read-only cumulative statistics from one `Obvious` run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ObviousStatistics {
    pub focused_work_consumed: usize,
    pub refutation_work_consumed: usize,
    pub conversion_work_consumed: u64,
    pub branch_nodes_created: usize,
    pub rule_instances_admitted: usize,
    pub witness_attempts: usize,
    pub premise_queries_started: usize,
    pub existential_openings: usize,
    pub extensionality_attempts: usize,
    pub universal_attempts: usize,
    pub universal_hint_steps: usize,
}

mod import_buffers {
    pub trait Sealed {}
    impl Sealed for Vec<super::FrozenCheckedCore<super::GlobalId>> {}
    impl Sealed for crate::declaration::ProofImports {}
}

/// A local proof search can intern anonymous evidence, but it may not
/// substitute an earlier named or solver import of the same proposition.
/// Plain vectors (the public standalone prover API) contain no source IDs.
pub trait AutoImports:
    import_buffers::Sealed
    + std::fmt::Debug
    + std::ops::Deref<Target = [FrozenCheckedCore<GlobalId>]>
    + 'static
{
    fn anonymous_slot(&self, fact: &FrozenCheckedCore<GlobalId>) -> Option<ImportIx>;
    fn push_anonymous(&mut self, fact: FrozenCheckedCore<GlobalId>);
    fn truncate(&mut self, len: usize);

    fn intern_anonymous(&mut self, fact: &FrozenCheckedCore<GlobalId>) -> ImportIx {
        if let Some(ix) = self.anonymous_slot(fact) {
            return ix;
        }
        let ix = ImportIx(self.len());
        self.push_anonymous(fact.clone());
        ix
    }
}

impl AutoImports for Vec<FrozenCheckedCore<GlobalId>> {
    fn anonymous_slot(&self, fact: &FrozenCheckedCore<GlobalId>) -> Option<ImportIx> {
        self.iter().position(|f| f == fact).map(ImportIx)
    }

    fn push_anonymous(&mut self, fact: FrozenCheckedCore<GlobalId>) {
        self.push(fact);
    }

    fn truncate(&mut self, len: usize) {
        self.truncate(len);
    }
}

pub(crate) type SearchRequest<'a> = ObviousRequest<'a, dyn AutoImports>;

/// Full structured request to `obvious_prove_detailed`.
#[derive(Debug)]
pub struct ObviousRequest<'a, I: ?Sized = Vec<FrozenCheckedCore<GlobalId>>> {
    pub ctx: &'a ProofContext<GlobalId>,
    pub imports: &'a [(ImportIx, FrozenCheckedCore<GlobalId>)],
    pub definition_map: Option<&'a DefinitionViewMap>,
    pub definition_views: &'a [ObviousDefinitionView],
    pub local_def_outer_positions: &'a [usize],
    pub notions: Option<&'a NotionRegistry>,
    pub auto_imports: Option<&'a mut I>,
    pub goal: &'a ScopedCheckedCore<GlobalId>,
    pub requirement: ProofRequirement,
    pub budget: ObviousBudget,
    pub policy: SearchPolicy,
    pub max_depth: usize,
}

/// Full structured run output including statistics and remaining conversion pool.
#[derive(Debug)]
pub struct ObviousRunReport {
    pub result: Result<BuiltProof<GlobalId>, ObviousError>,
    pub statistics: ObviousStatistics,
    pub remaining_pool: ConversionPool,
}

/// Execute a fully parameterized `Obvious` proof request (`Driver.hs` facade).
pub fn obvious_prove_detailed(req: ObviousRequest<'_>) -> ObviousRunReport {
    driver::run_obvious(req)
}

pub(crate) fn prove_with_origins(req: SearchRequest<'_>) -> ObviousRunReport {
    driver::run_with_trace(req, None)
}

pub fn obvious_prove(
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    limits: ObviousLimits,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    obvious_prove_with_imports(ctx, &[], goal, limits)
}

pub fn obvious_prove_with_imports(
    ctx: &ProofContext<GlobalId>,
    imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    limits: ObviousLimits,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let budget = ObviousBudget {
        conversion_pool: limits.conversion_pool,
        ..ObviousBudget::default()
    };
    driver::run_obvious(ObviousRequest {
        ctx,
        imports,
        definition_map: None,
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: None,
        goal,
        requirement: ProofRequirement::AnyObviousProof,
        budget,
        policy: SearchPolicy::production(),
        max_depth: limits.max_depth,
    })
    .result
}

pub fn obvious_prove_with_notions(
    ctx: &ProofContext<GlobalId>,
    imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    notions: &NotionRegistry,
    auto_imports: &mut impl AutoImports,
    goal: &ScopedCheckedCore<GlobalId>,
    limits: ObviousLimits,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let budget = ObviousBudget {
        conversion_pool: limits.conversion_pool,
        ..ObviousBudget::default()
    };
    prove_with_origins(ObviousRequest {
        ctx,
        imports,
        definition_map: None,
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: Some(notions),
        auto_imports: Some(auto_imports),
        goal,
        requirement: ProofRequirement::AnyObviousProof,
        budget,
        policy: SearchPolicy::production(),
        max_depth: limits.max_depth,
    })
    .result
}

pub fn obvious_prove_with_definition_views(
    ctx: &ProofContext<GlobalId>,
    imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    definition_views: &DefinitionViewMap,
    auto_imports: &mut Vec<FrozenCheckedCore<GlobalId>>,
    goal: &ScopedCheckedCore<GlobalId>,
    limits: ObviousLimits,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let budget = ObviousBudget {
        conversion_pool: limits.conversion_pool,
        ..ObviousBudget::default()
    };
    driver::run_obvious(ObviousRequest {
        ctx,
        imports,
        definition_map: Some(definition_views),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(auto_imports),
        goal,
        requirement: ProofRequirement::AnyObviousProof,
        budget,
        policy: SearchPolicy::production(),
        max_depth: limits.max_depth,
    })
    .result
}

pub fn obvious_prove_with_notions_and_defs(
    ctx: &ProofContext<GlobalId>,
    imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    notions: &NotionRegistry,
    definition_views: &DefinitionViewMap,
    auto_imports: &mut Vec<FrozenCheckedCore<GlobalId>>,
    goal: &ScopedCheckedCore<GlobalId>,
    limits: ObviousLimits,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let budget = ObviousBudget {
        conversion_pool: limits.conversion_pool,
        ..ObviousBudget::default()
    };
    driver::run_obvious(ObviousRequest {
        ctx,
        imports,
        definition_map: Some(definition_views),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: Some(notions),
        auto_imports: Some(auto_imports),
        goal,
        requirement: ProofRequirement::AnyObviousProof,
        budget,
        policy: SearchPolicy::production(),
        max_depth: limits.max_depth,
    })
    .result
}
