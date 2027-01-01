//! Declaration checking, prelude foundation/SetLfp authorization, and
//! step-by-step kernel-replayed proof execution (`Felix.Checking.Declaration` +
//! `Felix.Checking.Proof`).

pub use artifact::{DeclarationEnd, DeclarationJournal};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use felix_core::{
    check_canonical_core, checked_foundation, falsum_scoped_core, open_scoped_forall,
    open_scoped_implication, split_scoped_negation, CanonicalTerm, CheckedFoundation, CoreContext,
    CoreIntrinsicTag, CoreType, FoundationAxiomTag, FrozenCheckedCore, ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_left_proof, conjunction_right_proof, conversion_proof,
    disjunction_elimination_proof, disjunction_left_proof, disjunction_right_proof,
    double_negation_elimination_proof, equality_congruence_application_proof,
    equality_modus_ponens_proof, equality_reflexivity_proof, existential_elimination_proof,
    falsum_elimination_proof, forall_elimination_proof, forall_introduction_proof,
    hypothesis_proof, implication_elimination_proof, implication_introduction_proof,
    negation_elimination_proof, negation_introduction_proof, set_lfp_bound_proof,
    set_lfp_fixed_proof, set_lfp_induct_proof, set_lfp_least_proof, BuiltProof, ConversionDecision,
    HypothesisIx, ProofContext, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};
use felix_provers::{PreparedVerificationRequest, VampireTaskMode};
use felix_syntax::{Block, ClaimKind, Defn, DefnHead, FixBinder, Justification, Proof};

use crate::authority::{
    FactAuthority, KernelConstructionDescriptor, PreparedRequestId, PreparedRequestSet,
};
use crate::datatype_proofs::{
    carrier_terms, constructor_body, datatype_case_key, kuratowski_body,
    predicate_case_bounded_target, prove_bounded_mono, prove_carrier_bound, prove_carrier_fixed,
    prove_cases, prove_distinct, prove_domain_bound, prove_guard, prove_induction, prove_injective,
    prove_introduction, prove_kuratowski_injective, prove_predicate_case_from_bounded,
    prove_predicate_induction, prove_universe_empty, prove_universe_kuratowski,
    prove_universe_pair, validate_datatype_domain_syntax, DatatypeBasisResources, DatatypeClause,
    DatatypeDescriptor, DatatypePremise, UniverseImports,
};
use crate::elaboration::{
    adj_lookup_key, elaborate_bound_guard_checked_with_env, elaborate_claim_envelope,
    elaborate_claim_envelope_with_meta, elaborate_expr_checked_with_env,
    elaborate_predicate_defn_checked_with_env, elaborate_stmt_checked_with_env,
    elaborate_stmt_closing_free_vars_in_scope, elaborate_term_as_set_checked_with_env,
    ensure_distinct_var_symbols_iter, noun_lookup_key, unshift_unused_binder,
    validate_header_assumptions_with_mode, validate_set_term_defn_headers, verb_lookup_key,
    ClaimEnvelopeMeta, ContextualRequirements, ElaborationEnv, ElaborationError, ElaborationScope,
    HeaderAssumptionMode, PendingRecursionPrecondition, ProviderEvidenceEnv, RecursivePrecondition,
    StructVarEvidence,
};
use crate::final_prelude::{validate_final_prelude, FinalPreludeError, SealedFinalPrelude};
use crate::identity::{
    is_owner_visible, GlobalId, ModuleMask, ObjectClosure, ScopedSet, ScopedTable,
    BUILTIN_MODULE_ID,
};
use crate::inductive_proofs::{
    clause_guard_target, inductive_carrier_lambda, match_foundation_guard,
    nested_monotonicity_target, prove_inductive_bounded_mono, prove_inductive_cases,
    prove_inductive_dom_subset, prove_inductive_fixed, prove_inductive_induct,
    prove_inductive_intro, try_prove_structural_monotonicity, validate_direct_inductive,
    CheckedInductiveClause, CheckedInductiveCondition, CheckedInductiveSpec, GuardSource,
    ValidatedInductiveCondition,
};
use crate::notion::{prove_by_notion_auto_import, NotionRegistry};
use crate::obvious::{
    obvious_prove_detailed, AutoImports, DefinitionViewMap, ObviousBudget, ObviousError,
    ObviousRequest, ProofRequirement, SearchPolicy,
};
use crate::proof_archive::replay_closed_derivation;
use crate::record_proofs::{
    self, field_projection_body, field_selector_body, field_selector_digest, prove_aggregate_entry,
    prove_aggregate_exact, prove_aggregate_functional, prove_aggregate_pair_coded,
    prove_aggregate_projection, prove_aggregate_selector_closed, prove_aggregate_value_unique,
    prove_named_aggregate_projection, prove_named_exact_shape, prove_named_reduct_projection,
    prove_parent_inheritance, prove_predicate_component, prove_projection_agreement,
    prove_projection_entry, prove_projection_extensionality, prove_projection_membership,
    prove_realization_public_theorem, prove_reduct_exact, prove_reduct_identity,
    prove_reduct_membership, prove_reduct_projection, prove_selector_pair_distinct,
    recognize_record_aggregate, record_open_shape, replay_checked_proof,
};
use crate::recursion_proofs::{
    branch_type_for, decoded_evaluator, encode_branch, load_recursion_library,
    prove_branch_functionality, prove_constructor_equation, prove_graph_property,
    prove_named_constructor_equation, prove_relation_step, prove_subterm_induction,
    prove_subterm_well_founded, recursion_graph, recursive_slots, rewrite_branch_stmt,
    rewrite_set_branch_expr, ConstructorLaws, GraphLaws, RelationLaws,
};
use crate::structure::{FieldKey, FieldResources, StructureRegistry, StructureSchema};

pub mod artifact;
mod requests;
pub use requests::{AtpBudget, AtpLimits, AtpReservation, EmittedRequest};
mod atp;
mod blocks;
mod diagnostics;
pub use diagnostics::{
    LimitCounter, ProofDiagnostic, SolverIncompleteDetail, SolverIncompleteReason,
};
mod datatype_inductive;
mod prelude_proofs;
mod proof_checkpoint;
mod provenance;
pub(crate) use provenance::ProofImports;
use provenance::SelectedFact;
mod proofs;
mod recursion;
pub(crate) mod replay;
mod search_order;
mod selected_proof;
mod solver;
mod structure_laws;
mod term_helpers;

pub use artifact::{ModuleArtifact, ModuleSeedSnapshot, RestoreWork};
use search_order::SearchOrder;
use selected_proof::*;
use term_helpers::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum InductionKind {
    Set,
    Transfinite,
}

/// One hereditary predicate guard matched on a binder, with its multiplicity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HereditaryGuardCount {
    pub name: String,
    pub count: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AmbiguousInductionReason {
    /// Multiple eligible induction variables are in scope without an explicit target.
    MultipleBinders(Vec<String>),
    /// A single binder carries multiple hereditary predicate guards (either repeated or distinct),
    /// preserving source-order declaration and per-guard multiplicity.
    MultipleGuardsOnBinder {
        binder: String,
        guards: Vec<HereditaryGuardCount>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckingError {
    Elaboration(ElaborationError),
    NotClosed,
    NotProposition(CoreType),
    UnprovedClaim(String),
    ObviousFailed(ObviousError),
    ProofStepMismatch(String),
    AmbiguousInduction {
        kind: InductionKind,
        reason: AmbiguousInductionReason,
    },
    /// The source proof exhausted the checker's nesting budget before kernel replay.
    ProofDepthLimitExceeded {
        limit: usize,
    },
    AtpLimitExceeded {
        resource: &'static str,
        requested: usize,
        limit: usize,
    },
    KernelReplayFailed(String),
    KernelReplayLimitExceeded {
        resource: &'static str,
        limit: usize,
    },
    UnknownReference(String),
    ConflictingFactAlias {
        marker: String,
        first_module: u32,
        second_module: u32,
    },
    ConflictingGlobalName {
        name: String,
        first_module: u32,
        second_module: u32,
    },
    ModuleArtifact(String),
    IdentityMerge(String),
    UnexpectedProofBlock,
    FinalPrelude(FinalPreludeError),
    RecordProof(String),
    InductiveInvalid(String),
    DatatypeInvalid(String),
    RecursionInvalid(String),
}

#[derive(Clone, Debug)]
struct PendingRealization {
    marker: String,
    head_id: GlobalId,
    arity: usize,
    head_vars: Vec<String>,
    public_vars: Vec<String>,
    header_guard_count: usize,
    struct_marker: String,
    /// Schema marker of the body aggregate when explicitly annotated (may be a richer
    /// child structure than `struct_marker`, e.g. `exact-structure-instance.tex:82`).
    agg_struct_marker: Option<String>,
    head_def: FrozenCheckedCore<GlobalId>,
    body_term: CanonicalTerm<GlobalId>,
    public_goal: FrozenCheckedCore<GlobalId>,
    was_aggregate: bool,
    was_reduct_base: Option<CanonicalTerm<GlobalId>>,
    /// Complete pre-declaration snapshot of `ModuleDriver` captured before registering
    /// the construction/instance global, so any failed source proof or aborted realization
    /// cleanly rolls back the new global, `struct_globals`, and `inline_abbreviations`.
    pre_realization_snapshot: Option<Box<ModuleDriver>>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct SourceProofAudit {
    requests: BTreeSet<PreparedRequestId>,
    escapes: crate::authority::EscapeKinds,
    aliases: BTreeMap<String, (Option<FrozenCheckedCore<GlobalId>>, Option<FactAuthority>)>,
    published_facts: BTreeSet<FrozenCheckedCore<GlobalId>>,
}

#[derive(Clone, Debug)]
pub struct VerifiedFact {
    pub marker: String,
    pub statement: FrozenCheckedCore<GlobalId>,
}

/// Structured elaboration snapshot of a single emitted ATP obligation,
/// recorded only when `ModuleDriver::set_record_obligations(true)` is enabled.
#[derive(Clone, Debug)]
pub struct RecordedObligation {
    pub marker: String,
    pub origin: String,
    pub fallback_reason: Option<String>,
    pub dialect: felix_provers::VerificationDialect,
    pub mode: VampireTaskMode,
    /// Ambient local binder types in outermost-first order.
    pub ambient_types: Vec<CoreType>,
    /// Local premises under `ambient_types` (nearest-first de Bruijn indexing).
    pub local_premises: Vec<CanonicalTerm<GlobalId>>,
    /// Goal proposition under `ambient_types` (nearest-first de Bruijn indexing).
    pub goal: CanonicalTerm<GlobalId>,
}

type ClassificationEntry = (
    u32,
    String,
    std::collections::BTreeSet<GlobalId>,
    std::collections::BTreeSet<GlobalId>,
    FrozenCheckedCore<GlobalId>,
);
type FieldSpecLawList = Vec<(u32, String, FrozenCheckedCore<GlobalId>)>;
type StructParentLawEntry = (u32, String, GlobalId, FrozenCheckedCore<GlobalId>);
type ConstructionProjLawList = Vec<(u32, String, FrozenCheckedCore<GlobalId>)>;
type CurrentModuleLemmaEntry = (
    u32,
    String,
    std::collections::BTreeSet<GlobalId>,
    std::collections::BTreeSet<GlobalId>,
);
type PendingClaim = (
    ClaimKind,
    String,
    FrozenCheckedCore<GlobalId>,
    ClaimEnvelopeMeta,
);
type InstalledStructureRecordLaws = (
    FrozenCheckedCore<GlobalId>,
    Vec<FrozenCheckedCore<GlobalId>>,
    Vec<FrozenCheckedCore<GlobalId>>,
    String,
);
type CtorImportSlot = (usize, Option<usize>, Vec<(usize, usize)>);
type DatatypeMembershipCandidate = (
    GlobalId,
    Vec<CanonicalTerm<GlobalId>>,
    CanonicalTerm<GlobalId>,
);
type AggregateFieldList = Vec<(GlobalId, CanonicalTerm<GlobalId>)>;

/// Active induction-eligibility boundary mirroring Haskell `Proof.hs`
/// (`InitialSetInductionView` / `SourceStatementInduction` / `RecursiveProofInduction`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum InductionBoundary {
    Initial(usize),
    SourceStatement,
    Recursive,
}

/// Precomputed inverted index over `ModuleDriver::current_module_lemmas` (`R16-G7-P1-5`,
/// `R16-G6-P1-1`), built lazily on first internal compiler ATP obligation and synced
/// incrementally as new lemmas are registered.
#[derive(Clone, Debug, Default)]
pub(super) struct EligibleLemmaIndex {
    order: SearchOrder,
    pub(super) indexed_len: usize,
    pub(super) is_fof: Vec<bool>,
    pub(super) is_zero_prem_non_eq: Vec<bool>,
    pub(super) by_prem: BTreeMap<GlobalId, Vec<usize>>,
    pub(super) by_concl: BTreeMap<GlobalId, Vec<usize>>,
    /// Visible FOF-projectable lemmas whose conclusion mentions only built-in intrinsics
    /// (`concl_g.is_empty()`), including prelude foundation axioms (`setext`, `choice_member`)
    /// and user lemmas like `foo(x, y, z) -> x = y ∨ x = z`.
    pub(super) zero_concl: Vec<usize>,
    /// Visible FOF-projectable 0-premise non-`Eq(Set)` lemmas (precomputed once).
    pub(super) zero_prem_non_eq: Vec<usize>,
    /// For 0-premise FOF biconditional/equality lemmas `∀x. L ↔ R` or `∀x. L = R`:
    /// `(lhs_globals, rhs_globals)` indexed by every global on either side (`R17-G6-P1-1`).
    pub(super) zero_prem_eq_sides: Vec<Option<(BTreeSet<GlobalId>, BTreeSet<GlobalId>)>>,
    pub(super) by_zero_prem_eq_side: BTreeMap<GlobalId, Vec<usize>>,
    /// For 0-premise FOF disjunction lemmas `∀x. P ∨ Q`: indexed by each conclusion global.
    pub(super) zero_prem_or_by_concl: BTreeMap<GlobalId, Vec<usize>>,
}

impl EligibleLemmaIndex {
    pub(super) fn clear(&mut self) {
        self.indexed_len = 0;
        self.is_fof.clear();
        self.is_zero_prem_non_eq.clear();
        self.by_prem.clear();
        self.by_concl.clear();
        self.zero_concl.clear();
        self.zero_prem_non_eq.clear();
        self.zero_prem_eq_sides.clear();
        self.by_zero_prem_eq_side.clear();
        self.zero_prem_or_by_concl.clear();
    }
}

/// Lazily synced O(1) lookup index of multi-member visible unguarded transparent-definition
/// equivalence classes (`R17-G7-P1-3`), eliminating per-step `BTreeMap<CanonicalTerm, ...>`
/// grouping and redundant kernel replays on `discharge_scoped_auto_opts`.
type TransparentAliasSig = (Vec<CoreType>, CoreType, CanonicalTerm<GlobalId>);

#[derive(Clone, Debug, Default)]
pub(super) struct TransparentAliasCache {
    order: SearchOrder,
    pub(super) indexed_def_len: usize,
    pub(super) indexed_visible_ptr: usize,
    /// Newly added module owners whose `definition_facts` have not yet been scanned into
    /// `groups` under an incremental monotone visibility expansion (`R19-G7-P1-3`).
    pub(super) dirty_owners: Vec<u32>,
    /// Definitions already scanned into `groups` under the current visibility mask (`R18-G7-P1-4`).
    pub(super) seen_gids: std::collections::HashSet<GlobalId>,
    /// Incremental signature -> member list map so adding a new `Block::Defn` does not
    /// re-hash or re-clone imported definitions.
    pub(super) groups: std::collections::HashMap<TransparentAliasSig, Vec<GlobalId>>,
    /// Maps every `GlobalId` in a multi-member (`>= 2`) visible transparent alias class to
    /// its canonical representative in the active consumer's search order.
    pub(super) canon_by_gid: std::collections::HashMap<GlobalId, GlobalId>,
}

impl TransparentAliasCache {
    pub(super) fn clear(&mut self) {
        self.indexed_def_len = 0;
        self.indexed_visible_ptr = usize::MAX;
        self.dirty_owners.clear();
        self.seen_gids.clear();
        self.groups.clear();
        self.canon_by_gid.clear();
    }
}

/// Stateful module verification driver committing declarations in source order.
#[derive(Clone, Debug)]
pub struct ModuleDriver {
    foundation: CheckedFoundation,
    closure: ObjectClosure,
    notions: NotionRegistry,
    structures: StructureRegistry,
    /// Active module ID for tagging newly registered facts, symbols, and laws.
    current_module: u32,
    /// Runtime ordering only. Visibility, typing and certificate identities
    /// always refer to the original owner slots.
    search_order: SearchOrder,
    /// Active transitive import closure visibility mask (`None` = unrestricted, for single-module unit tests).
    visible_modules: Option<Arc<ModuleMask>>,
    /// Cumulative set of all module owners whose state has ever been loaded into this driver
    /// (`R19-G4-P2-6`: prevents `finish_module_with_seed` from snapshotting a scope-narrowed driver).
    loaded_owners: ModuleMask,
    /// In-process versions behind checked global identities and imported facts.
    origins: artifact::ModuleOrigins,
    /// True if `enter_module_mask` ever narrowed visibility to exclude a loaded owner (`R19-G4-P2-6`).
    scope_narrowed: bool,
    authorities: ScopedTable<String, FactAuthority>,
    final_prelude: Option<SealedFinalPrelude>,
    final_prelude_owner: Option<u32>,
    facts: ScopedTable<String, FrozenCheckedCore<GlobalId>>,
    /// Defining equations/extensionalities of `Block::Abbreviation` globals,
    /// transitively auto-included in ATP obligations and `Obvious` when referenced.
    abbreviation_facts: BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    /// FOF-safe `Block::Abbreviation` bodies inlined transparently during elaboration
    /// (matching Haskell `Felix.Checking.Binding` transparent expansion).
    inline_abbreviations: BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
    /// Contextual structure-field requirements for contextual `Block::Abbreviation` globals.
    contextual_abbreviations: BTreeMap<GlobalId, ContextualRequirements>,
    /// Defining equations/extensionalities of `Block::Defn` globals, used on
    /// implicit closes (`refs.is_none()`) when a proof relies on unfolding a goal symbol.
    definition_facts: BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    /// Markers of verified `ClaimKind::Composition` laws used to close `Calc` relation chains.
    compositions: Vec<(u32, felix_syntax::Marker)>,
    /// Verified `ClaimKind::Classification` facts `(owner, marker, premise_globals, conclusion_globals, fact)`
    /// used by `Notion` and implicit/auto ATP obligations.
    classifications: Vec<ClassificationEntry>,
    /// Ground 0-premise classifications (`prem_globals.is_empty()` and no outer `Forall`/`Imp`).
    ground_classifications: Vec<usize>,
    /// Inverted index from each `GlobalId` in `concl_globals` to indices in `classifications`.
    classifications_by_concl: BTreeMap<GlobalId, Vec<usize>>,
    /// Guarded typing classifications, indexed by the active carrier.
    typing_index: atp::TypingIndex,
    /// Structure extensionality law markers keyed by structure predicate `GlobalId`
    /// (used by `Justification::StructureExt`).
    struct_ext_laws: BTreeMap<GlobalId, String>,
    /// Parent-structure inheritance views: `child_pred_id -> [(owner, law_name, parent_pred_id, ∀S,p. M(S,p) → P(S,...))]`.
    struct_parent_laws: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    /// Structure parameter admissibility laws: `pred_id -> [(owner, law_name, param_struct_pred_id, ∀S,p. M(S,p) → P(p_i,...))]`.
    struct_admissibility_laws: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    /// Construction typing theorems: `construction_op_id -> (marker, ∀params. ... → M(C(params), ...))`.
    struct_construction_laws: ScopedTable<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    /// Kernel-replayed field projection reduction laws for constructions, instances, and
    /// record-aggregate definitions: `(head_op_id, field_proj_id) -> [(owner, marker, ∀params. proj(C(params)) = val)]`.
    struct_construction_proj_laws: BTreeMap<(GlobalId, GlobalId), ConstructionProjLawList>,
    /// Kernel-replayed set-construction membership extensionalities (`DefinitionMembershipView`):
    /// `set_op_id -> (marker, ∀args, z. z ∈ Op(args) ⇔ ...)`.
    set_construction_ext_facts: BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    /// Kernel-replayed forward predicate definition views (`RegisterNotionView`):
    /// `pred_id -> [(owner, view_name, target_global_id, ∀args. P(args) → Q(...))]`.
    pred_forward_views: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    /// Field-specification & field-property laws keyed by `(struct_pred_id, field_op_id)`
    /// (e.g. `(coordinate_pseudogroup, model) -> [pseudogroup_model]`,
    /// `(quasiordered_set, leq) -> [quasiorder_type, quasiorder_refl, quasiorder_tran]`).
    struct_field_spec_laws: BTreeMap<(GlobalId, GlobalId), FieldSpecLawList>,
    /// Globals whose return value is a structure record (`GlobalId -> struct_marker`).
    struct_globals: BTreeMap<GlobalId, String>,
    /// Adjective lookup keys defined for structure subjects (`LetStruct` parameter).
    struct_adjectives: ScopedSet<String>,
    /// Noun lookup keys defined for structure subjects.
    struct_nouns: ScopedSet<String>,
    /// Verified claims `(owner, marker, premise_globals, conclusion_globals)`
    /// available for internal compiler ATP obligations (`VampireEligiblePremises`).
    current_module_lemmas: Vec<CurrentModuleLemmaEntry>,
    /// Lazy incremental inverted index over `current_module_lemmas` (`R16-G7-P1-5`),
    /// populated only on modules that actually issue an internal compiler ATP obligation.
    eligible_lemma_index: std::cell::RefCell<EligibleLemmaIndex>,
    /// Lazy O(1) index of multi-member visible transparent-definition alias classes (`R17-G7-P1-3`).
    transparent_alias_cache: std::cell::RefCell<TransparentAliasCache>,
    pending_claim: Option<PendingClaim>,
    /// Active recursive source-proof checks. Sequential continuations share a frame.
    proof_depth: usize,
    /// True when inside a contradiction proof scope (`ByContradiction`, negated goal,
    /// or `Falsum` goal) so intermediate claims under contradictory locals use
    /// `VampireTaskMode::Contradiction` (matching Haskell `proofModeForProof`).
    in_contradiction_scope: bool,
    /// Diagnostic exports for unfinished obligations. They can never prove a goal.
    emitted_requests: requests::RequestBuffer,
    /// Leading universally quantified variable name from the active claim statement
    /// (used by `Proof::ByOrdInduction` when the ordinal is bound by `For every ordinal α ...`).
    current_claim_leading_var: Option<String>,
    /// Defining equation of the active `Block::Construction` while checking its own proof.
    active_construction_eq: Option<(String, FrozenCheckedCore<GlobalId>)>,
    /// Deferred realization metadata for an active `Block::Construction` or `Block::Instance`
    /// whose public structure theorem, exact-shape theorem, and projection equations are
    /// kernel-derived and committed only after its source proof succeeds.
    pending_realization: Option<PendingRealization>,
    /// True once prelude checking has been entered on this driver.
    saw_prelude: bool,
    /// True once builtin `record` and `onesorted_structure` have been installed.
    builtin_structures_installed: bool,
    /// Cached Kuratowski pair and universe closure basis shared across datatypes.
    datatype_basis: Option<DatatypeBasisResources>,
    /// Runtime-only flags recording whether transitive imports already supplied the
    /// canonical `BUILTIN_MODULE_ID` structure/datatype payloads so `finish_module()`
    /// does not duplicate them into every downstream `.flxmod` receipt (`R15-G7-P1-6`).
    imported_builtin_structures: bool,
    imported_datatype_basis: bool,
    /// Checked datatype descriptors keyed by carrier `GlobalId`.
    datatypes: BTreeMap<GlobalId, DatatypeDescriptor>,
    /// Kernel-replayed constructor equations for checked `Block::RecursiveDefinition` heads.
    recursive_equation_laws: BTreeMap<GlobalId, Vec<(String, FrozenCheckedCore<GlobalId>)>>,
    /// Datatype carrier `GlobalId` associated with each checked `Block::RecursiveDefinition` head.
    recursive_datatype_carriers: BTreeMap<GlobalId, GlobalId>,
    /// Formation contracts (`x ∈ carrier(params)` + header assumptions) for each checked
    /// `Block::RecursiveDefinition` head.
    recursive_preconditions: BTreeMap<GlobalId, RecursivePrecondition>,
    /// Call-site formation contracts (header assumptions) for non-recursive hosted `Defn`
    /// heads (`G6-B24`, Haskell `Elaboration.hs:5555, 5706, 10062`).
    formation_contracts: BTreeMap<GlobalId, RecursivePrecondition>,
    /// Deferred recursion & formation contract checks collected during elaboration.
    pending_recursion_preconditions: std::cell::RefCell<Vec<PendingRecursionPrecondition>>,
    /// Source location of the most recently entered block (for `file:line:column:` diagnostics).
    last_block_location: Option<felix_syntax::Location>,
    /// Display-only side table. Never persisted in a module artifact or used to infer facts.
    proof_trace: Box<diagnostics::ProofTrace>,
    /// Direct source-level escape hatches (`Block::Axiom`, `Proof::Omitted`) in declaration order.
    direct_escapes: Vec<(crate::authority::EscapeKind, felix_syntax::Location)>,
    /// Parallel module owners for each entry in `direct_escapes`.
    direct_escape_owners: Vec<u32>,
    /// Permit diagnostic exports even for nested inductive monotonicity.
    pipelined_atp: bool,
    /// Fast-path flag: true once any non-clean (`SourceAxiom` / `Omitted`) authority exists.
    has_escape_authorities: bool,
    /// Cached list of non-clean authority names (`R20-G7-P2-3`) so `imports_safety` scans only
    /// escape-bearing authorities instead of all 22k+ `self.authorities` entries.
    escape_authority_cache: std::cell::RefCell<Option<Vec<String>>>,
    /// Accumulated transitive `AuthoritySafety` for the currently executing `verify_proof`.
    current_proof_safety: crate::authority::AuthoritySafety,
    /// Active source proof's submitted verification tasks and inherited ATP dependencies.
    current_proof_requests: Option<SourceProofAudit>,
    /// Only ATP-backed facts are indexed; pure kernel proofs do not require a full fact scan.
    requests_by_fact: BTreeMap<FrozenCheckedCore<GlobalId>, BTreeMap<u32, PreparedRequestSet>>,
    /// Escape-backed anonymous and derived facts retain their module provenance.
    safety_by_fact:
        BTreeMap<FrozenCheckedCore<GlobalId>, BTreeMap<u32, crate::authority::AuthoritySafety>>,
    /// Deferred functionality obligations `(binder_types_outer_first, func_prop)` recorded
    /// whenever `Expr::ReplacePred` (`{ y | ∃x ∈ A. P(x, y) }`) is elaborated.
    pending_relational_obligations:
        std::cell::RefCell<Vec<(Vec<CoreType>, CanonicalTerm<GlobalId>)>>,
    /// Display-only innermost source location recorded during elaboration errors.
    elab_error_location: std::cell::RefCell<Option<felix_syntax::Location>>,
    /// Display-only source location of the prior conflicting binder on duplicate-binder errors.
    elab_prior_binder_location: std::cell::RefCell<Option<felix_syntax::Location>>,
    /// Active induction-eligibility boundary mirroring Haskell `Proof.hs`:
    /// - `Initial(n)`: top-level claim entry (`0..n` claim-header binders eligible).
    /// - `SourceStatement`: subclaim/suffices entry (or top-level claim with 0 header binders).
    /// - `Recursive`: after any intermediate proof step (`BySetInduction` on active binders
    ///   and `ByOrdInduction` are rejected).
    induction_boundary: InductionBoundary,
    /// Bottom-offset positions in `ctx.hypotheses()` corresponding to local definitions
    /// (`Proof::Define` / `Proof::DefineTyped` / `Proof::DefineFunctionLocal`), used both
    /// for local-alias normalization in `StructureExt` / `SetExt` and for enforcing
    /// canonical definition evidence on `Justification::Definition`.
    local_def_hyp_positions: Vec<usize>,
    /// Bottom-offset positions in `ctx.hypotheses()` corresponding to claim-header `Let x = e`
    /// (`Asm::LetEq`) equalities, used alongside `local_def_hyp_positions` for `Notion` subterm
    /// alias transport (`R20-G6-P2-3`) without treating claim headers as `by definition` steps.
    header_let_eq_positions: Vec<usize>,
    /// Bottom-offset positions of claim-header hypotheses that transparently expanded
    /// inline abbreviations `(pos, sorted_abbr_ids)` (`R13-G6-B38`).
    expanded_abbr_hyp_positions: Vec<(usize, Vec<GlobalId>)>,
    /// Inline abbreviation IDs transparently expanded in the active claim conclusion
    /// (`R13-G6-B38`).
    claim_body_expanded_abbrs: Vec<GlobalId>,
    /// Final canonical term of the active claim conclusion (so `by definition` recognizes
    /// genuine transparent abbreviation refolding at `Follows by definition.`, `R13-G6-B38`).
    claim_body_goal_term: Option<CanonicalTerm<GlobalId>>,
    /// Inline abbreviation IDs referenced by the step `Stmt` currently being discharged
    /// via `Justification::Definition` (`None` when discharging the ambient claim goal,
    /// `R13-G6-B38`).
    current_step_expanded_abbrs: Option<Vec<GlobalId>>,
    /// Opt-in structured obligation recording for elaboration differential testing.
    record_obligations: bool,
    recorded_obligations: Vec<RecordedObligation>,
    recorded_step_counts: BTreeMap<String, usize>,
    active_auto_origin: Option<String>,
    /// Monotonic counter for synthetic anonymous authority keys (prevents collisions
    /// across modules or across interleaved escapes).
    next_anonymous_authority_seq: u64,
    /// Escape safety and ATP request provenance accumulated by header recursion
    /// precondition checks during a declaration or pending claim header (outside an
    /// active `SourceProofAudit`).
    pending_header_provenance: (
        crate::authority::AuthoritySafety,
        BTreeSet<PreparedRequestId>,
    ),
    /// A failed checker cannot be exported as a successfully checked module.
    module_failed: bool,
    /// When set by a single-shot worker (e.g. `module_pipeline::run`) that drops
    /// `ModuleDriver` on the first error, skip full-driver deep clones inside
    /// `with_declaration_transaction` (still marking `module_failed = true` on `Err`,
    /// `R12-G7-6`). Defaults to `false` so API callers retain exact block rollback.
    discard_on_error: bool,
    /// Self-validating cache for post-elaboration structure-opacity checks.
    structure_soundness_cache:
        std::cell::RefCell<crate::structure_soundness::StructureSoundnessCache>,
    /// Filtered view of `inline_abbreviations` when a restricted (non-transitive)
    /// `ModuleMask` hides at least one entry (`None` in the common all-visible case,
    /// `R13-G4-F10`).
    visible_inline_abbreviations: Option<BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
    /// Memoized `check_canonical_core(definition_equation_target(gid, ...))` for
    /// `collect_canonical_definition_closure` (`R13-G7-P2-11`).
    def_eq_target_cache:
        std::cell::RefCell<std::collections::HashMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
    /// Configuration for the opt-in in-process `felix-solver` pre-ATP tier.
    pub(crate) certificates: crate::certificates::ModuleProofs,
    internal_solver: crate::VerificationPolicy,
    native_dump_dir: Option<Arc<std::path::Path>>,
    /// Aggregated telemetry collected from `felix-solver` during module checking.
    internal_solver_telemetry: felix_solver::SolverTelemetry,
}

/// Process-wide cached `CheckedFoundation` avoiding rebuilding and double-auditing
/// all 20 foundation axioms on every `ModuleDriver::new()` (`R14-G7-P1-3`).
pub(crate) fn cached_checked_foundation() -> CheckedFoundation {
    static FOUNDATION: std::sync::OnceLock<CheckedFoundation> = std::sync::OnceLock::new();
    FOUNDATION
        .get_or_init(|| checked_foundation().expect("compiled foundation must audit"))
        .clone()
}

impl Default for ModuleDriver {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleDriver {
    /// Replay the process-wide structure and datatype laws before any
    /// per-module recorder starts. Otherwise the first worker to initialize a
    /// basis would unpredictably include its proofs in the module transcript.
    /// Only the normal installation paths merge the checked state into a driver.
    pub fn prewarm_kernel_bases() {
        Self::cached_builtin_structures();
        Self::cached_datatype_basis();
    }

    pub fn new() -> Self {
        Self {
            foundation: cached_checked_foundation(),
            closure: ObjectClosure::new(),
            notions: NotionRegistry::new(),
            structures: StructureRegistry::new(),
            current_module: 0,
            search_order: SearchOrder::default(),
            visible_modules: None,
            loaded_owners: ModuleMask::default(),
            origins: artifact::ModuleOrigins::default(),
            scope_narrowed: false,
            authorities: ScopedTable::new(),
            final_prelude: None,
            final_prelude_owner: None,
            facts: ScopedTable::new(),
            abbreviation_facts: BTreeMap::new(),
            inline_abbreviations: BTreeMap::new(),
            contextual_abbreviations: BTreeMap::new(),
            definition_facts: BTreeMap::new(),
            compositions: Vec::new(),
            classifications: Vec::new(),
            ground_classifications: Vec::new(),
            classifications_by_concl: BTreeMap::new(),
            typing_index: atp::TypingIndex::default(),
            struct_ext_laws: BTreeMap::new(),
            struct_parent_laws: BTreeMap::new(),
            struct_admissibility_laws: BTreeMap::new(),
            struct_construction_laws: ScopedTable::new(),
            struct_construction_proj_laws: BTreeMap::new(),
            set_construction_ext_facts: BTreeMap::new(),
            pred_forward_views: BTreeMap::new(),
            struct_field_spec_laws: BTreeMap::new(),
            struct_globals: BTreeMap::new(),
            struct_adjectives: ScopedSet::new(),
            struct_nouns: ScopedSet::new(),
            current_module_lemmas: Vec::new(),
            eligible_lemma_index: std::cell::RefCell::new(EligibleLemmaIndex::default()),
            transparent_alias_cache: std::cell::RefCell::new(TransparentAliasCache::default()),
            pending_claim: None,
            proof_depth: 0,
            in_contradiction_scope: false,
            emitted_requests: requests::RequestBuffer::default(),
            current_claim_leading_var: None,
            active_construction_eq: None,
            pending_realization: None,
            saw_prelude: false,
            builtin_structures_installed: false,
            datatype_basis: None,
            imported_builtin_structures: false,
            imported_datatype_basis: false,
            datatypes: BTreeMap::new(),
            recursive_equation_laws: BTreeMap::new(),
            recursive_datatype_carriers: BTreeMap::new(),
            recursive_preconditions: BTreeMap::new(),
            formation_contracts: BTreeMap::new(),
            pending_recursion_preconditions: std::cell::RefCell::new(Vec::new()),
            last_block_location: None,
            proof_trace: Box::default(),
            direct_escapes: Vec::new(),
            direct_escape_owners: Vec::new(),
            pipelined_atp: false,
            has_escape_authorities: false,
            escape_authority_cache: std::cell::RefCell::new(None),
            current_proof_safety: crate::authority::AuthoritySafety::Clean,
            current_proof_requests: None,
            requests_by_fact: BTreeMap::new(),
            safety_by_fact: BTreeMap::new(),
            pending_relational_obligations: std::cell::RefCell::new(Vec::new()),
            elab_error_location: std::cell::RefCell::new(None),
            elab_prior_binder_location: std::cell::RefCell::new(None),
            induction_boundary: InductionBoundary::Recursive,
            local_def_hyp_positions: Vec::new(),
            header_let_eq_positions: Vec::new(),
            expanded_abbr_hyp_positions: Vec::new(),
            claim_body_expanded_abbrs: Vec::new(),
            claim_body_goal_term: None,
            current_step_expanded_abbrs: None,
            record_obligations: false,
            recorded_obligations: Vec::new(),
            recorded_step_counts: BTreeMap::new(),
            active_auto_origin: None,
            next_anonymous_authority_seq: 0,
            pending_header_provenance: (crate::authority::AuthoritySafety::Clean, BTreeSet::new()),
            module_failed: false,
            discard_on_error: false,
            structure_soundness_cache: std::cell::RefCell::new(
                crate::structure_soundness::StructureSoundnessCache::default(),
            ),
            visible_inline_abbreviations: None,
            def_eq_target_cache: std::cell::RefCell::new(std::collections::HashMap::new()),
            certificates: Default::default(),
            internal_solver: crate::VerificationPolicy::current(),
            native_dump_dir: None,
            internal_solver_telemetry: felix_solver::SolverTelemetry::default(),
        }
    }

    /// Optional diagnostics are configured by the caller, never by a worker.
    pub fn set_native_dump_dir(&mut self, directory: Option<&std::path::Path>) {
        self.native_dump_dir = directory.map(Arc::from);
    }

    /// Opt into single-shot mode where `with_declaration_transaction` skips
    /// deep-cloning `ModuleDriver` before every declaration block and instead marks
    /// `module_failed = true` on `Err` (preventing `finish_module()` export).
    pub fn set_discard_on_error(&mut self, discard: bool) {
        self.discard_on_error = discard;
    }

    #[inline(never)]
    pub(super) fn clone_driver_boxed(&self) -> Box<Self> {
        Box::new(self.clone())
    }

    /// Execute a multi-step declaration transactionally: if `f` returns `Err`,
    /// restore the complete `ModuleDriver` snapshot so no partial globals, facts,
    /// schemas, notions, laws, or escape records leak into subsequent checks
    /// (unless `discard_on_error` is enabled by a single-shot module worker).
    #[inline(never)]
    pub(super) fn with_declaration_transaction<T, F>(&mut self, f: F) -> Result<T, CheckingError>
    where
        F: FnOnce(&mut Self) -> Result<T, CheckingError>,
    {
        if self.discard_on_error {
            let res = f(self);
            if res.is_err() {
                self.module_failed = true;
            }
            return res;
        }
        // Box the snapshot on the heap so unoptimized debug builds do not reserve
        // an entire `ModuleDriver` stack frame across deep declaration/proof calls.
        let snapshot = self.clone_driver_boxed();
        match f(self) {
            Ok(value) => Ok(value),
            Err(err) => {
                blocks::restore_driver_snapshot(self, snapshot);
                Err(err)
            }
        }
    }

    #[inline]
    pub(super) fn is_global_visible(&self, gid: GlobalId) -> bool {
        self.closure
            .lookup_id(gid)
            .is_some_and(|info| self.is_module_visible(info.owner))
    }

    #[inline]
    pub(super) fn visible_definition_fact(
        &self,
        gid: GlobalId,
    ) -> Option<&(String, FrozenCheckedCore<GlobalId>)> {
        self.is_global_visible(gid)
            .then(|| self.definition_facts.get(&gid))
            .flatten()
    }

    #[inline]
    pub(super) fn visible_abbreviation_fact(
        &self,
        gid: GlobalId,
    ) -> Option<&(String, FrozenCheckedCore<GlobalId>)> {
        self.is_global_visible(gid)
            .then(|| self.abbreviation_facts.get(&gid))
            .flatten()
    }

    #[inline]
    pub(super) fn visible_set_ext_fact(
        &self,
        gid: GlobalId,
    ) -> Option<&(String, FrozenCheckedCore<GlobalId>)> {
        self.is_global_visible(gid)
            .then(|| self.set_construction_ext_facts.get(&gid))
            .flatten()
    }

    #[inline]
    pub(super) fn visible_recursive_laws(
        &self,
        gid: GlobalId,
    ) -> Option<&Vec<(String, FrozenCheckedCore<GlobalId>)>> {
        self.is_global_visible(gid)
            .then(|| self.recursive_equation_laws.get(&gid))
            .flatten()
    }

    /// Scope all semantic visibility (symbols, facts, authorities, structures,
    /// notions, classifications, compositions, and derived laws) to `module_id`
    /// and its transitive import closure `visible_module_ids`.
    /// Imported modules and previously checked owners are read-only once
    /// checking starts under a different owner.
    pub fn enter_module(
        &mut self,
        module_id: u32,
        visible_module_ids: &[u32],
    ) -> Result<(), CheckingError> {
        let mut mask = ModuleMask::from_ids(visible_module_ids);
        mask.insert(module_id);
        self.enter_module_mask(module_id, Arc::new(mask))
    }

    /// Scope all semantic visibility to `module_id` using a precomputed `ModuleMask`
    /// (which should include `module_id` and all of its transitive imports).
    pub fn enter_module_mask(
        &mut self,
        module_id: u32,
        mask: Arc<ModuleMask>,
    ) -> Result<(), CheckingError> {
        if self.pending_claim.is_some() || self.pending_realization.is_some() {
            return Err(CheckingError::ModuleArtifact(
                "cannot enter a new module scope with an uncompleted claim or realization".into(),
            ));
        }
        if !mask.contains(module_id) {
            return Err(CheckingError::ModuleArtifact(
                "module visibility mask must include the active module_id".into(),
            ));
        }
        if let Some((marker, first_module, second_module)) = self.facts.first_conflict_in(&mask) {
            return Err(CheckingError::ConflictingFactAlias {
                marker: marker.clone(),
                first_module,
                second_module,
            });
        }
        if let Some((marker, first_module, second_module)) =
            self.authorities.first_conflict_in(&mask)
        {
            return Err(CheckingError::ConflictingFactAlias {
                marker: marker.clone(),
                first_module,
                second_module,
            });
        }
        if let Some((name, first_module, second_module)) =
            self.closure.first_name_conflict_in(&mask)
        {
            return Err(CheckingError::ConflictingGlobalName {
                name: name.clone(),
                first_module,
                second_module,
            });
        }
        // Track scope narrowing (`R19-G4-P2-6`): if any previously populated owner is
        // excluded from `mask`, mark `scope_narrowed = true` so `finish_module_with_seed`
        // can never export out-of-mask state inside a `ModuleSeedSnapshot`.
        if !self.facts.entries.is_empty()
            || !self.closure.objects().is_empty()
            || !self.authorities.entries.is_empty()
        {
            self.loaded_owners.insert(self.current_module);
        }
        if !self.loaded_owners.is_subset_of(&mask) {
            self.scope_narrowed = true;
        }
        self.loaded_owners.insert(module_id);
        self.transparent_alias_cache.borrow_mut().clear();
        self.eligible_lemma_index.borrow_mut().clear();
        self.apply_module_visibility_fast(module_id, mask);
        self.refresh_visible_inline_abbreviations();
        Ok(())
    }

    /// O(1) visibility pointer update when every entry in `self` is already validated
    /// conflict-free and strictly contained within `mask` (`R18-G7-P1-2`, `R19-G7-P1-3`).
    pub(super) fn apply_module_visibility_fast(&mut self, module_id: u32, mask: Arc<ModuleMask>) {
        self.search_order = SearchOrder::default();
        self.current_module = module_id;
        self.loaded_owners.insert(module_id);
        let vis_ptr = Arc::as_ptr(&mask) as usize;
        self.visible_modules = Some(Arc::clone(&mask));
        // Preserve already-indexed `TransparentAliasCache` entries across monotone visibility
        // expansions (`seed.visible_mask ⊆ mask`): only record `module_id` as dirty.
        {
            let mut cache = self.transparent_alias_cache.borrow_mut();
            if cache.indexed_visible_ptr != usize::MAX {
                cache.indexed_visible_ptr = vis_ptr;
                if !cache.dirty_owners.contains(&module_id) {
                    cache.dirty_owners.push(module_id);
                }
            }
        }
        self.closure
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.structures
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.notions
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.facts
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.authorities
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.escape_authority_cache.borrow_mut().take();
        self.struct_adjectives
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.struct_nouns
            .set_module_visibility(module_id, Some(Arc::clone(&mask)));
        self.struct_construction_laws
            .set_module_visibility(module_id, Some(mask));
    }

    pub(super) fn refresh_visible_inline_abbreviations(&mut self) {
        if self.visible_modules.is_none()
            || self
                .inline_abbreviations
                .keys()
                .all(|gid| self.is_global_visible(*gid))
        {
            self.visible_inline_abbreviations = None;
        } else {
            let filtered = self
                .inline_abbreviations
                .iter()
                .filter(|(gid, _)| self.is_global_visible(**gid))
                .map(|(gid, def)| (*gid, def.clone()))
                .collect();
            self.visible_inline_abbreviations = Some(filtered);
        }
    }

    pub(super) fn insert_inline_abbreviation(
        &mut self,
        id: GlobalId,
        def: FrozenCheckedCore<GlobalId>,
    ) {
        self.inline_abbreviations.insert(id, def.clone());
        if let Some(ref mut vis) = self.visible_inline_abbreviations {
            if self
                .closure
                .lookup_id(id)
                .is_some_and(|info| is_owner_visible(self.visible_modules.as_deref(), info.owner))
            {
                vis.insert(id, def);
            }
        } else if self.visible_modules.is_some() && !self.is_global_visible(id) {
            self.refresh_visible_inline_abbreviations();
        }
    }

    pub(super) fn remove_inline_abbreviation(&mut self, id: GlobalId) {
        self.inline_abbreviations.remove(&id);
        if let Some(ref mut vis) = self.visible_inline_abbreviations {
            vis.remove(&id);
        }
    }

    pub(super) fn visible_inline_abbreviations_ref(
        &self,
    ) -> &BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>> {
        self.visible_inline_abbreviations
            .as_ref()
            .unwrap_or(&self.inline_abbreviations)
    }

    pub(super) fn has_visible_safety_escapes(&self) -> bool {
        self.safety_by_fact.values().any(|by_owner| {
            by_owner
                .iter()
                .any(|(&owner, safety)| self.is_module_visible(owner) && !safety.is_clean())
        })
    }

    fn insert_fact_alias(
        &mut self,
        marker: String,
        fact: FrozenCheckedCore<GlobalId>,
    ) -> Result<(), CheckingError> {
        if let Some((owner, existing)) = self.facts.get_with_owner(&marker) {
            // Internal construction helpers may republish the same fact in their own scope.
            if owner != self.current_module || existing != &fact {
                return Err(CheckingError::ConflictingFactAlias {
                    marker,
                    first_module: owner,
                    second_module: self.current_module,
                });
            }
        }
        if let Some(audit) = &mut self.current_proof_requests {
            audit.aliases.entry(marker.clone()).or_insert_with(|| {
                (
                    self.facts.get(&marker).cloned(),
                    self.authorities.get(&marker).cloned(),
                )
            });
        }
        if let Some(audit) = &mut self.current_proof_requests {
            audit.published_facts.insert(fact.clone());
        } else if self.current_module != BUILTIN_MODULE_ID {
            let header_safety = self.pending_header_provenance.0;
            if !header_safety.is_clean() {
                self.record_fact_safety(&fact, header_safety);
            }
            if !self.pending_header_provenance.1.is_empty() {
                self.requests_by_fact
                    .entry(fact.clone())
                    .or_default()
                    .entry(self.current_module)
                    .or_default()
                    .extend(self.pending_header_provenance.1.iter().copied());
            }
        }
        self.facts.insert(marker, fact);
        Ok(())
    }

    fn register_global(
        &mut self,
        name: impl Into<String>,
        ty: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> Result<GlobalId, CheckingError> {
        let name = name.into();
        if let Some(existing) = self.closure.lookup_name(&name) {
            return Err(CheckingError::ConflictingGlobalName {
                name,
                first_module: existing.owner,
                second_module: self.current_module,
            });
        }
        self.closure
            .try_register(name, ty, definition)
            .map_err(|error| CheckingError::IdentityMerge(error.to_string()))
    }

    fn bind_global_alias(&mut self, alias: &str, id: GlobalId) -> Result<(), CheckingError> {
        if let Some(existing) = self.closure.lookup_name(alias) {
            if existing.id != id {
                return Err(CheckingError::ConflictingGlobalName {
                    name: alias.to_string(),
                    first_module: existing.owner,
                    second_module: self.current_module,
                });
            }
        }
        self.closure.alias_name(alias, id);
        Ok(())
    }

    #[inline]
    fn is_module_visible(&self, owner: u32) -> bool {
        is_owner_visible(self.visible_modules.as_deref(), owner)
    }

    fn set_current_module_owner(&mut self, module_id: u32) {
        self.current_module = module_id;
        self.closure.set_current_module(module_id);
        self.structures.set_current_module(module_id);
        self.notions.set_current_module(module_id);
        self.facts.set_current_module(module_id);
        self.authorities.set_current_module(module_id);
        self.struct_adjectives.set_current_module(module_id);
        self.struct_nouns.set_current_module(module_id);
        self.struct_construction_laws.set_current_module(module_id);
    }

    fn visible_compositions(&self) -> Vec<felix_syntax::Marker> {
        self.compositions
            .iter()
            .filter(|(owner, _)| self.is_module_visible(*owner))
            .map(|(_, m)| m.clone())
            .collect()
    }

    // Synthetic names can outlive this process in the verified export store.
    // Base them on the same logical identity as field selectors. A user's
    // explicit marker never goes through this function.
    fn anonymous_global_name(&self, prefix: &str, id: GlobalId) -> String {
        match self.certificates.module_path((id.0 >> 32) as u32) {
            Some(path) => format!(
                "{prefix}_{}_{}",
                felix_store::ContentHash(*path).to_hex(),
                id.0 as u32
            ),
            None => format!("{prefix}_{}", id.0),
        }
    }

    /// Single-entry allocator for unique, module-scoped synthetic authority keys
    /// used by anonymous axioms and anonymous omitted/escape proofs.
    pub(super) fn allocate_anonymous_authority_key(&mut self, prefix: &str) -> String {
        let namespace = self
            .certificates
            .module_path(self.current_module)
            .map(|path| felix_store::ContentHash(*path).to_hex())
            .unwrap_or_else(|| self.current_module.to_string());
        loop {
            let seq = self.next_anonymous_authority_seq;
            self.next_anonymous_authority_seq = self.next_anonymous_authority_seq.saturating_add(1);
            let candidate = format!("__{prefix}_m{namespace}_{seq}");
            if !self.authorities.contains_key(&candidate) {
                return candidate;
            }
        }
    }

    fn push_direct_escape(
        &mut self,
        kind: crate::authority::EscapeKind,
        loc: felix_syntax::Location,
    ) {
        self.direct_escapes.push((kind, loc));
        self.direct_escape_owners.push(self.current_module);
    }

    fn has_visible_direct_escapes(&self) -> bool {
        self.direct_escape_owners
            .iter()
            .any(|&owner| self.is_module_visible(owner))
    }

    /// Enable diagnostic request collection for otherwise unsupported obligations.
    pub fn set_pipelined_atp(&mut self, enabled: bool) {
        self.pipelined_atp = enabled;
    }

    /// True even after requests have been drained for inspection or export.
    pub fn has_pending_obligations(&self) -> bool {
        self.emitted_requests.has_pending()
    }

    /// Enable structured recording of emitted ATP obligations (used by elaboration
    /// differential testing; disabled by default for zero runtime overhead).
    pub fn set_record_obligations(&mut self, enabled: bool) {
        self.record_obligations = enabled;
    }

    /// Drain all structured ATP obligations recorded since the previous drain.
    pub fn drain_recorded_obligations(&mut self) -> Vec<RecordedObligation> {
        std::mem::take(&mut self.recorded_obligations)
    }

    /// Drain per-origin discharge telemetry counters recorded when `record_obligations` is enabled.
    pub fn drain_recorded_step_counts(&mut self) -> BTreeMap<String, usize> {
        std::mem::take(&mut self.recorded_step_counts)
    }

    /// Install the same policy used for this module's cache and snapshot keys.
    pub fn set_solver_policy(&mut self, policy: crate::VerificationPolicy) {
        self.internal_solver = policy;
    }

    pub fn solver_policy(&self) -> &crate::VerificationPolicy {
        &self.internal_solver
    }

    /// Attach or remove an advisor on a standalone driver before checking.
    #[cfg(feature = "guidance")]
    pub fn set_guidance(&mut self, guidance: Option<crate::guidance::Guidance>) {
        self.internal_solver.guidance = guidance.map(Arc::new);
    }

    /// Change the engine and budget settings without replacing the advisor.
    pub fn set_internal_solver_config(&mut self, config: felix_solver::SolverConfig) {
        self.internal_solver.config = config;
    }

    /// Inspect the active `felix-solver` configuration on this driver.
    pub fn internal_solver_config(&self) -> felix_solver::SolverConfig {
        self.internal_solver.config
    }

    /// Inspect accumulated `felix-solver` telemetry for this driver.
    pub fn internal_solver_telemetry(&self) -> &felix_solver::SolverTelemetry {
        &self.internal_solver_telemetry
    }

    /// Drain accumulated `felix-solver` telemetry for cross-worker aggregation.
    pub fn take_internal_solver_telemetry(&mut self) -> felix_solver::SolverTelemetry {
        std::mem::take(&mut self.internal_solver_telemetry)
    }

    #[inline]
    pub(super) fn bump_step_count(&mut self, key: impl Into<String>) {
        if self.record_obligations {
            *self.recorded_step_counts.entry(key.into()).or_insert(0) += 1;
        }
    }

    /// True if `id` was declared as a `Block::Abbreviation` (inlined or non-inlined).
    pub fn is_abbreviation(&self, id: GlobalId) -> bool {
        self.abbreviation_facts.contains_key(&id) || self.inline_abbreviations.contains_key(&id)
    }

    fn push_classification(
        &mut self,
        marker: String,
        prem_globals: std::collections::BTreeSet<GlobalId>,
        concl_globals: std::collections::BTreeSet<GlobalId>,
        fact: FrozenCheckedCore<GlobalId>,
    ) {
        let idx = self.classifications.len();
        self.classifications.push((
            self.current_module,
            marker,
            prem_globals,
            concl_globals,
            fact,
        ));
        self.index_classifications_from(idx);
    }

    pub(super) fn pending_header_provenance_is_clean(&self) -> bool {
        self.pending_header_provenance.0.is_clean() && self.pending_header_provenance.1.is_empty()
    }

    pub(super) fn attach_pending_header_provenance(&mut self, fact: &FrozenCheckedCore<GlobalId>) {
        if self.current_module == BUILTIN_MODULE_ID {
            return;
        }
        let header_safety = self.pending_header_provenance.0;
        if let Some(audit) = &mut self.current_proof_requests {
            audit
                .requests
                .extend(self.pending_header_provenance.1.iter().copied());
            audit.escapes = audit.escapes.union(header_safety.escapes());
            audit.published_facts.insert(fact.clone());
            self.current_proof_safety = self.current_proof_safety.combine(header_safety);
        } else {
            if !header_safety.is_clean() {
                self.record_fact_safety(fact, header_safety);
            }
            if !self.pending_header_provenance.1.is_empty() {
                self.requests_by_fact
                    .entry(fact.clone())
                    .or_default()
                    .entry(self.current_module)
                    .or_default()
                    .extend(self.pending_header_provenance.1.iter().copied());
            }
        }
    }

    pub fn last_block_location(&self) -> Option<&felix_syntax::Location> {
        self.last_block_location.as_ref()
    }

    /// Publicly expose only local-module direct source escapes (`R13-G6-B46`) so a failing
    /// module reports its own partial escape prefix without double-counting completed imports.
    pub fn local_direct_escapes(
        &self,
    ) -> Vec<(crate::authority::EscapeKind, felix_syntax::Location)> {
        self.direct_escapes
            .iter()
            .zip(&self.direct_escape_owners)
            .filter(|(_, &owner)| owner == self.current_module)
            .map(|(esc, _)| esc.clone())
            .collect()
    }

    pub fn direct_escapes(&self) -> &[(crate::authority::EscapeKind, felix_syntax::Location)] {
        &self.direct_escapes
    }

    // A diagnostic assumption can be used while checking later blocks, but neither
    // the numeral basis nor module exports may depend on it, even after a drain.
    fn ready_for_publication(&self) -> bool {
        !self.module_failed
            && self.pending_claim.is_none()
            && self.pending_realization.is_none()
            && self.current_proof_requests.is_none()
            && self.active_construction_eq.is_none()
            && !self.has_pending_obligations()
            && self.requests_by_fact.is_empty()
            && self.pending_relational_obligations.borrow().is_empty()
            && self.pending_recursion_preconditions.borrow().is_empty()
    }

    /// Verify and seal `FinalPrelude` strictly (called by `felix-cli` after checking `prelude.tex`).
    pub fn seal_final_prelude(&mut self) -> Result<&SealedFinalPrelude, CheckingError> {
        self.try_seal_prelude()?.ok_or_else(|| {
            CheckingError::FinalPrelude(FinalPreludeError::EscapeHatchInPrelude {
                marker: "<incomplete_or_failed_prelude>".to_string(),
            })
        })
    }

    /// Incomplete diagnostic passes retain the requests but publish no seal.
    fn try_seal_prelude(&mut self) -> Result<Option<&SealedFinalPrelude>, CheckingError> {
        if self
            .final_prelude_owner
            .is_some_and(|owner| owner != self.current_module)
        {
            return Err(CheckingError::FinalPrelude(
                FinalPreludeError::AlreadySealed,
            ));
        }
        if self.has_visible_direct_escapes() || self.has_visible_safety_escapes() {
            return Err(CheckingError::FinalPrelude(
                FinalPreludeError::EscapeHatchInPrelude {
                    marker: "<direct_escape>".to_string(),
                },
            ));
        }
        if !self.ready_for_publication() {
            return Ok(None);
        }
        let sealed = validate_final_prelude(
            &self.foundation,
            &self.closure,
            &self.authorities,
            &self.facts,
            &self.definition_facts,
            &self.abbreviation_facts,
        )
        .map_err(CheckingError::FinalPrelude)?;
        self.origins
            .begin_write(self.current_module, self.visible_modules.as_deref())?;
        self.ensure_builtin_structures()?;
        self.final_prelude = Some(sealed);
        self.final_prelude_owner = Some(self.current_module);
        Ok(self.final_prelude.as_ref())
    }

    /// Independently replay a closed `BuiltProof` in `felix_kernel` and commit it
    /// to `self.facts` and `self.authorities` as a `FactAuthority::kernel` fact.
    fn commit_replayed_kernel_fact(
        &mut self,
        name: String,
        imports: &[FrozenCheckedCore<GlobalId>],
        built: &BuiltProof<GlobalId>,
        descriptor: KernelConstructionDescriptor,
    ) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
        self.commit_replayed_kernel_fact_with_provenance(name, imports, imports, built, descriptor)
    }

    /// Replay `built` against `replay_imports` while computing escape safety and ATP
    /// provenance from `provenance_imports` (used when an intermediate replay step
    /// wraps an unconditional replayed fact that is not itself persisted in `safety_by_fact`).
    pub(super) fn commit_replayed_kernel_fact_with_provenance(
        &mut self,
        name: String,
        replay_imports: &[FrozenCheckedCore<GlobalId>],
        provenance_imports: &[FrozenCheckedCore<GlobalId>],
        built: &BuiltProof<GlobalId>,
        descriptor: KernelConstructionDescriptor,
    ) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
        let gt = self.closure.global_typing();
        let root = ProofContext::root(self.foundation.clone(), gt);
        let replayed = replay_checked_proof(&root, replay_imports, built)
            .map_err(CheckingError::KernelReplayFailed)?;
        let provenance = self.record_replayed_fact_dependencies(&replayed, provenance_imports);
        if !name.is_empty() {
            self.insert_fact_alias(name.clone(), replayed.clone())?;
            self.publish_replayed_authority(
                name,
                descriptor,
                crate::authority::AuthoritySafety::Clean,
                provenance,
            );
        }
        Ok(replayed)
    }
}

/// Transitive closure of visible canonical definition views reachable from a
/// proof problem (`Felix.Checking.Proof.resolveCanonicalDefinitionClosure`,
/// `Proof.hs:7763-7806`, and `Declaration.hs:3357-3389`).
pub(super) struct CanonicalDefinitionClosure {
    /// Head-indexed views for O(1) lazy on-demand unfolding inside `Obvious`
    /// without crowding `MAX_FORWARD_FACTS`.
    pub(super) by_head: DefinitionViewMap,
    /// Deterministic `(fact_name, fact)` list of all collected views for
    /// staged ATP fallback & provenance accounting.
    pub(super) all_views: Vec<(String, FrozenCheckedCore<GlobalId>)>,
}

impl ModuleDriver {
    /// Iteratively collect all visible canonical definition views
    /// (`definition_facts`, `abbreviation_facts`, `set_construction_ext_facts`)
    /// transitively reachable from `seed_terms`, mirroring Haskell's
    /// `resolveCanonicalDefinitionClosure`.
    ///
    /// Strictly checks module visibility per `GlobalId`, uses DAG-deduplicated
    /// `collect_global_ids`, and visits each `GlobalId` at most once (`BTreeSet`),
    /// guaranteeing O(V + E) cycle-safe, stack-safe termination on deep or diamond
    /// definition graphs.
    /// Resolve explicit citation markers and collect direct-parent inheritance views
    /// for any explicitly cited structure predicate definition, enforcing Haskell's
    /// 64-view bound (`Declaration.hs:3058-3090`, `Proof.hs:7250, 7483-7484`).
    #[allow(clippy::type_complexity)]
    pub(super) fn resolve_cited_struct_views(
        &self,
        refs: &[felix_syntax::Marker],
    ) -> Result<
        (
            Vec<(String, FrozenCheckedCore<GlobalId>)>,
            Vec<(String, FrozenCheckedCore<GlobalId>)>,
        ),
        CheckingError,
    > {
        let mut resolved_refs = Vec::with_capacity(refs.len());
        let mut cited_struct_views: Vec<(String, FrozenCheckedCore<GlobalId>)> = Vec::new();
        let mut seen_cited_structs = std::collections::HashSet::new();
        for m in refs {
            if m.0.starts_with('\0') {
                return Err(CheckingError::UnknownReference(m.0.clone()));
            }
            let fact = self
                .facts
                .get(&m.0)
                .cloned()
                .ok_or_else(|| CheckingError::UnknownReference(m.0.clone()))?;
            if let Some(desc) = self.structures.get(&m.0) {
                if desc.pred_def.as_ref() == Some(&fact) {
                    if let Some(pred_id) = desc.pred_id {
                        if seen_cited_structs.insert(pred_id) {
                            if let Some(parents) = self.struct_parent_laws.get(&pred_id) {
                                for (owner, law_name, _, parent_fact) in parents {
                                    if self.is_module_visible(*owner) {
                                        cited_struct_views
                                            .push((law_name.clone(), parent_fact.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            resolved_refs.push((m.0.clone(), fact));
        }
        if cited_struct_views.len() > 64 {
            return Err(CheckingError::ProofStepMismatch(
                "cited structure definitions expose more than 64 direct-parent views; select fewer definitions or cite the needed inheritance laws".into(),
            ));
        }
        Ok((resolved_refs, cited_struct_views))
    }

    pub(super) fn collect_canonical_definition_closure<'a>(
        &self,
        seed_terms: impl IntoIterator<Item = &'a CanonicalTerm<GlobalId>>,
    ) -> CanonicalDefinitionClosure {
        let mut pending = BTreeSet::new();
        let mut buf = Vec::new();
        for term in seed_terms {
            buf.clear();
            collect_global_ids(term, &mut buf);
            pending.extend(buf.iter().copied());
        }
        let mut visited = BTreeSet::new();
        let mut by_head: DefinitionViewMap = BTreeMap::new();
        let mut all_views: Vec<(String, FrozenCheckedCore<GlobalId>)> = Vec::new();
        while let Some(gid) = pending.pop_first() {
            if !visited.insert(gid) {
                continue;
            }
            let Some(info) = self.closure.lookup_id(gid) else {
                continue;
            };
            if !self.is_module_visible(info.owner) {
                continue;
            }
            let mut per_head: Vec<FrozenCheckedCore<GlobalId>> = Vec::new();
            let mut push_view = |name: String, fact: FrozenCheckedCore<GlobalId>| {
                if per_head.iter().any(|existing| existing == &fact) {
                    return;
                }
                buf.clear();
                collect_global_ids(fact.term(), &mut buf);
                for discovered in &buf {
                    if !visited.contains(discovered) {
                        pending.insert(*discovered);
                    }
                }
                per_head.push(fact.clone());
                all_views.push((name, fact));
            };
            // `R20-G6-P2-5`: datatype carrier `SetLfp` equations are opaque
            // `CheckedImplementationDefinition`s, never canonical user-visible views.
            // `R20-G6-P1-2`: `abbreviation_facts` are abbreviations, never canonical
            // definitions for `by definition` / `Obvious`.
            if !self.datatypes.contains_key(&gid) {
                for candidate in [
                    self.definition_facts.get(&gid),
                    self.set_construction_ext_facts.get(&gid),
                ]
                .into_iter()
                .flatten()
                {
                    push_view(candidate.0.clone(), candidate.1.clone());
                }
            }
            // Expose canonical `DefinitionPointwiseView` (`∀p. f(p) = body`) alongside
            // `DefinitionMembershipView` for named set constructions AND for verified
            // `Block::Construction` / `Block::Instance` definitions (strictly excluding
            // recursive definitions, datatype constructors, and internal structure
            // selectors/projections/predicates, `R12-G6-10`, `R13-G4-F4`).
            let has_raw_pointwise_source = self.set_construction_ext_facts.contains_key(&gid)
                || (self.struct_globals.contains_key(&gid)
                    && self.struct_construction_laws.get(&gid).is_some());
            // Check the `O(log N)` positive gate FIRST before scanning datatypes or
            // structure boundary tables (`R14-G7-P1-6`).
            let want_raw_pointwise = has_raw_pointwise_source
                && !self.recursive_equation_laws.contains_key(&gid)
                && !self.recursive_datatype_carriers.contains_key(&gid)
                && !self
                    .datatypes
                    .values()
                    .any(|d| d.clauses.iter().any(|c| c.constructor == gid))
                && !self.structures.is_boundary_global(gid);
            if want_raw_pointwise {
                if let Some(def) = &info.definition {
                    let cached = self.def_eq_target_cache.borrow().get(&gid).cloned();
                    let eq_frozen_opt = match cached {
                        Some(hit) => Some(hit),
                        None => {
                            let eq_term = CanonicalTerm::definition_equation_target(
                                gid,
                                &info.core_type,
                                def.term(),
                            );
                            match check_canonical_core(&self.closure.global_typing(), &eq_term) {
                                Ok(eq_frozen) => {
                                    self.def_eq_target_cache
                                        .borrow_mut()
                                        .insert(gid, eq_frozen.clone());
                                    Some(eq_frozen)
                                }
                                Err(_) => None,
                            }
                        }
                    };
                    if let Some(eq_frozen) = eq_frozen_opt {
                        let view_name = self
                            .definition_facts
                            .get(&gid)
                            .or_else(|| self.set_construction_ext_facts.get(&gid))
                            .map(|(n, _)| n.clone())
                            .or_else(|| {
                                self.struct_construction_laws
                                    .get(&gid)
                                    .map(|(n, _)| n.clone())
                            })
                            .unwrap_or_else(|| self.anonymous_global_name("def", gid));
                        push_view(view_name, eq_frozen);
                    }
                }
            }
            if !per_head.is_empty() {
                by_head.insert(gid, per_head);
            }
        }
        CanonicalDefinitionClosure { by_head, all_views }
    }
}

impl ModuleDriver {
    pub fn elab_env(&self) -> ElaborationEnv<'_> {
        let prelude_visible = self
            .final_prelude_owner
            .is_none_or(|o| self.is_module_visible(o));
        ElaborationEnv {
            numeral_basis: if prelude_visible {
                self.final_prelude.as_ref().map(|fp| &fp.numeral_basis)
            } else {
                None
            },
            structures: Some(&self.structures),
            abbreviations: Some(self.visible_inline_abbreviations_ref()),
            contextual_abbreviations: Some(&self.contextual_abbreviations),
            struct_globals: Some(&self.struct_globals),
            verified_instances: Some(&self.struct_construction_laws),
            provider_evidence: Some(ProviderEvidenceEnv {
                classifications: &self.classifications,
                classifications_by_concl: &self.classifications_by_concl,
                published_facts: &self.facts,
                visible_modules: self.visible_modules.as_deref(),
            }),
            struct_nouns: Some(&self.struct_nouns),
            expected_struct_schema: None,
            relational_obligations: Some(&self.pending_relational_obligations),
            allow_outer_replace_pred: false,
            recursive_preconditions: Some(&self.recursive_preconditions),
            formation_contracts: Some(&self.formation_contracts),
            pending_recursion_preconditions: Some(&self.pending_recursion_preconditions),
            ast_depth: 0,
            soundness_cache: Some(&self.structure_soundness_cache),
            error_location: Some(&self.elab_error_location),
            prior_binder_location: Some(&self.elab_prior_binder_location),
        }
    }

    pub fn structures(&self) -> &StructureRegistry {
        &self.structures
    }

    /// Provisional checking state, including pending diagnostic requests.
    /// Only a successfully finalized artifact can supply module imports.
    pub fn authorities(&self) -> &ScopedTable<String, FactAuthority> {
        &self.authorities
    }

    pub fn final_prelude(&self) -> Option<&SealedFinalPrelude> {
        self.final_prelude.as_ref()
    }

    pub fn foundation(&self) -> &CheckedFoundation {
        &self.foundation
    }

    pub fn closure(&self) -> &ObjectClosure {
        &self.closure
    }

    pub fn notions(&self) -> &NotionRegistry {
        &self.notions
    }

    /// Inspect the elaboration environment, which can include pending goals.
    /// Use `finish_module` to obtain verified exports.
    pub fn facts(&self) -> &ScopedTable<String, FrozenCheckedCore<GlobalId>> {
        &self.facts
    }

    /// Set limits before the first proof, or after draining a module.
    pub fn set_atp_limits(&mut self, limits: AtpLimits) -> Result<(), CheckingError> {
        self.emitted_requests.set_limits(limits)
    }

    /// Attach this module's shared byte account before checking any proofs.
    /// All speculative snapshots will use the same account.
    pub fn set_atp_budget(&mut self, budget: Arc<dyn AtpBudget>) {
        self.emitted_requests.set_budget(budget);
    }

    pub fn emitted_requests(&self) -> &[(String, EmittedRequest)] {
        self.emitted_requests.as_slice()
    }

    /// Transfer diagnostics to the caller without discharging any obligation.
    pub fn drain_emitted_requests(&mut self) -> Vec<(String, EmittedRequest)> {
        self.emitted_requests.take()
    }

    /// Check whether `goal` is convertible to one of the 20 compiled foundation axioms.
    pub fn match_foundation_axiom(
        &self,
        goal: &FrozenCheckedCore<GlobalId>,
    ) -> Option<FoundationAxiomTag> {
        let gt = self.closure.global_typing();
        let goal_scoped = goal.embed_in_context(CoreContext::empty());
        for tag in FoundationAxiomTag::ALL {
            let ax = self
                .foundation
                .axiom_frozen(tag)
                .eliminate_void::<GlobalId>();
            if ax == *goal {
                return Some(tag);
            }
            let ax_scoped = ax.embed_in_context(CoreContext::empty());
            let rep = felix_kernel::convertible_checked(
                &gt,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &ax_scoped,
                &goal_scoped,
            );
            if rep.result() == &Ok(ConversionDecision::Convertible) {
                return Some(tag);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod publication_tests;

#[cfg(test)]
mod fidelity_tests;

#[cfg(test)]
#[path = "../audit_tests.rs"]
mod audit_tests;

#[cfg(test)]
pub(crate) use audit_tests::parse as parse_test_blocks;
