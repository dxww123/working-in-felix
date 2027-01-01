//! Resumable certified signed analytic tableau + congruence closure + FO E-matching
//! (`Felix.Checking.Obvious.Refutation`).
//!
//! Architecture:
//! - Manipulates shallow `TermId` / `FormulaId` / `ReasonId` handles — **zero `BuiltProof`s
//!   are allocated during search**!
//! - Supports cooperative quantum execution (`advance_refutation(quantum)`) and incremental
//!   fact injection (`resume_refutation_with_input(fact)`) so `Driver` can lazily publish
//!   unfolded canonical definition views into a running tableau without starting over.
//! - Implements alpha (non-branching), beta (fair classical case splitting on `T(A∨B)`,
//!   `F(A∧B)`, `T(A→B)`, `T(A =_Prop B)`, `F(A =_Prop B)`), boolean unit propagation,
//!   congruence closure (`EqualityState`), extended rule projection (`RuleProjectionCursor`),
//!   and `HintedUniversals(32, 128)` with **4:1 hint/fallback fairness** (so 64/128 noise
//!   hypotheses never starve hinted witnesses!).
//! - Supports native `MustUseCanonicalDefinition` tracking: every `ProofReason` carries a
//!   `has_canonical: bool` bit, boolean unit-prop keeps canonical splits when needed, and a
//!   closed proof tree is accepted ONLY when at least one leaf uses a canonical source!
//! - Only when ALL branches close does `materialize_tree` replay the compact `ProofReason`
//!   DAG through sealed `felix-kernel` combinators (memoized per branch!).

use std::collections::{HashMap, HashSet, VecDeque};

use felix_core::{CanonicalTerm, FoundationAxiomTag, ScopedCheckedCore};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    disjunction_elimination_proof, disjunction_left_proof, disjunction_right_proof,
    double_negation_elimination_proof, equality_congruence_application_proof,
    equality_modus_ponens_proof, equality_reflexivity_proof, falsum_elimination_proof,
    forall_elimination_proof, foundation_proof, hypothesis_proof, implication_elimination_proof,
    implication_introduction_proof, negation_elimination_proof, negation_introduction_proof,
    truth_introduction_proof, BuiltProof, ConversionPool, HypothesisIx, ProofContext,
};

use crate::identity::GlobalId;

use super::equality::{EqualityClash, EqualityDirection, EqualityPath, EqualityState};
use super::match_term::{
    compile_projected_rules, ematch_catalogued, extract_universal_hints, rigid_head_of,
    CompiledRule, EliminationStep, RigidHead, UniversalHint,
};
use super::search::{Catalogue, FormulaId, FormulaShape, SignedFormula, TermId};
use super::template::instantiate_slots;
use super::{ObviousError, ObviousLimit, UniversalPolicy};

/// Compact handle into a `RefutationSession`'s `ProofReason` arena.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ReasonId(pub u32);

/// Source fact supplied into a `RefutationSession`.
#[derive(Clone, Debug)]
pub struct RefutationInput {
    pub proof: BuiltProof<GlobalId>,
    pub is_canonical: bool,
}

/// Limits governing one `RefutationSession`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefutationLimits {
    pub work_limit: usize,
    pub ground_term_limit: usize,
    pub branch_node_limit: usize,
    pub rule_instance_limit: usize,
    pub universals: UniversalPolicy,
    pub require_canonical: bool,
}

/// Compact proof-reason DAG node producing a signed judgment in its branch `ProofContext`:
/// - Positive `FormulaId(f)` yields a `BuiltProof` of `f`.
/// - Negative `FormulaId(f)` yields a `BuiltProof` of `¬f`.
#[derive(Clone, Debug)]
enum ProofReason {
    /// Supplied root fact `inputs[idx]` (positive `formula`).
    Input(usize),
    /// Root classical contradiction assumption `¬goal` (at root hypothesis depth `0` in `root_neg_ctx`).
    NegGoal,
    /// Beta-split branch assumption added when extending the branch `ProofContext`.
    BranchAssumption {
        /// Branch assumption ordinal (0 = root `¬goal`, 1 = first split, ...).
        depth_from_root: usize,
    },
    TruthIntro,
    AndLeft(ReasonId),
    AndRight(ReasonId),
    AndIntro(ReasonId, ReasonId),
    /// From `T(¬A)`, yield `F(A)` with its own `ReasonId` so `reason_formulas` records
    /// `Some(A)` rather than keeping `Some(¬A)` (`R17-G3-P1-1`).
    NotElim(ReasonId),
    /// From `F(¬A)` (= `¬¬A`), yield `T(A)` via DNE.
    Dne(ReasonId),
    /// From `F(A ∨ B)`, yield `F(A)` (`left=true`) or `F(B)` (`left=false`).
    NegOrElim {
        neg_or: ReasonId,
        formula_or: FormulaId,
        left: bool,
    },
    /// From `F(A → B)`, yield `T(A)` (`left=true`) or `F(B)` (`left=false`).
    NegImpElim {
        neg_imp: ReasonId,
        formula_imp: FormulaId,
        left: bool,
    },
    /// Unit prop: from `T(A ∨ B)` and `F(A)`, yield `T(B)`.
    OrUnitRight {
        or_r: ReasonId,
        neg_l: ReasonId,
        formula_or: FormulaId,
    },
    /// Unit prop: from `T(A ∨ B)` and `F(B)`, yield `T(A)`.
    OrUnitLeft {
        or_r: ReasonId,
        neg_r: ReasonId,
        formula_or: FormulaId,
    },
    /// Unit prop: from `T(A → B)` and `T(A)`, yield `T(B)`.
    ImpMp(ReasonId, ReasonId),
    /// Unit prop: from `T(A → B)` and `F(B)`, yield `F(A)`.
    ImpMt {
        imp_r: ReasonId,
        neg_rhs: ReasonId,
        formula_imp: FormulaId,
    },
    /// Unit prop: from `F(A ∧ B)` and `T(A)`, yield `F(B)`.
    NegAndUnitRight {
        neg_and: ReasonId,
        pos_l: ReasonId,
        formula_and: FormulaId,
    },
    /// Unit prop: from `F(A ∧ B)` and `T(B)`, yield `F(A)`.
    NegAndUnitLeft {
        neg_and: ReasonId,
        pos_r: ReasonId,
        formula_and: FormulaId,
    },
    /// From `T(A =_Prop B)` and `T(A)` -> `T(B)` (`forward=true`), or `T(B)` -> `T(A)` (`forward=false`).
    PropEqMp {
        eq_r: ReasonId,
        arg_r: ReasonId,
        forward: bool,
    },
    /// From `T(A =_Prop B)` and `F(A)` -> `F(B)` (`forward=true`), or `F(B)` -> `F(A)` (`forward=false`).
    PropEqMt {
        eq_r: ReasonId,
        neg_r: ReasonId,
        forward: bool,
        target: FormulaId,
    },
    /// From `F(A =_Prop B)` and `T(A)` -> `F(B)` (if `B` held, `PropositionalExtensionality` gives `A = B`).
    NegPropEqUnit {
        neg_eq: ReasonId,
        known_r: ReasonId,
        known_is_left: bool,
        known_is_pos: bool,
        formula_eq: FormulaId,
    },
    /// Equality congruence `f1 a1 = f2 a2` derived from `fn_path` & `arg_path`.
    Congruence {
        fn_path: EqualityPath<ReasonId>,
        arg_path: EqualityPath<ReasonId>,
    },
    /// Equality transport along `path`: from `T(P)` and `P =_Prop Q` -> `T(Q)`, or `F(P)` -> `F(Q)`.
    EqTransport {
        src: ReasonId,
        path: EqualityPath<ReasonId>,
        positive: bool,
        target: FormulaId,
    },
    /// Equality reflexivity `t = t`.
    EqRefl(TermId),
    /// Equality path chain `source = target`.
    EqPath(EqualityPath<ReasonId>),
    /// Applied `CompiledRule` producing `T(result_inst)`.
    RuleApp {
        source: ReasonId,
        eliminations: Vec<EliminationStep>,
        subst: Vec<TermId>,
        premises: Vec<ReasonId>,
    },
    /// Direct universal instantiation `∀x1..xk. body` with `subst` (from `HintedUniversals`).
    ForallInst {
        source: ReasonId,
        subst: Vec<TermId>,
    },
}

/// How a single tableau leaf branch closes to `⊥` (`Falsum`).
#[derive(Clone, Debug)]
enum BranchClosure {
    DirectFalsum(ReasonId),
    NegTruth(ReasonId),
    Complementary { pos: ReasonId, neg: ReasonId },
    EqClash(EqualityClash<ReasonId>),
}

/// Closed tableau proof tree (internal split nodes + closed leaf nodes).
#[derive(Clone, Debug)]
enum ClosedTree {
    Leaf {
        closure: BranchClosure,
        has_canonical: bool,
    },
    /// Split on `T(A ∨ B)`: left branch assumes `T(A)`, right branch assumes `T(B)`.
    SplitOr {
        or_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
        left: Box<ClosedTree>,
        right: Box<ClosedTree>,
        has_canonical: bool,
    },
    /// Split on `F(A ∧ B)`: left branch assumes `F(A)`, right branch assumes `F(B)`.
    SplitNegAnd {
        neg_and_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
        left: Box<ClosedTree>,
        right: Box<ClosedTree>,
        has_canonical: bool,
    },
    /// Split on `T(A → B)`: left branch assumes `F(A)`, right branch assumes `T(B)`.
    SplitImp {
        imp_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
        left: Box<ClosedTree>,
        right: Box<ClosedTree>,
        has_canonical: bool,
    },
    /// Split on `T(A =_Prop B)`: left branch assumes `T(A)` (then unit-props `T(B)`), right assumes `F(A)`.
    SplitLem {
        pivot: FormulaId,
        pos_branch: Box<ClosedTree>,
        neg_branch: Box<ClosedTree>,
        has_canonical: bool,
    },
}

impl Drop for ClosedTree {
    fn drop(&mut self) {
        if matches!(self, ClosedTree::Leaf { .. }) {
            return;
        }
        let mut stack: Vec<ClosedTree> = Vec::new();
        let take_children = |node: &mut ClosedTree, stack: &mut Vec<ClosedTree>| match node {
            ClosedTree::Leaf { .. } => {}
            ClosedTree::SplitOr { left, right, .. }
            | ClosedTree::SplitNegAnd { left, right, .. }
            | ClosedTree::SplitImp { left, right, .. } => {
                let empty = || ClosedTree::Leaf {
                    closure: BranchClosure::DirectFalsum(ReasonId(0)),
                    has_canonical: false,
                };
                stack.push(std::mem::replace(left.as_mut(), empty()));
                stack.push(std::mem::replace(right.as_mut(), empty()));
            }
            ClosedTree::SplitLem {
                pos_branch,
                neg_branch,
                ..
            } => {
                let empty = || ClosedTree::Leaf {
                    closure: BranchClosure::DirectFalsum(ReasonId(0)),
                    has_canonical: false,
                };
                stack.push(std::mem::replace(pos_branch.as_mut(), empty()));
                stack.push(std::mem::replace(neg_branch.as_mut(), empty()));
            }
        };
        take_children(self, &mut stack);
        while let Some(mut cur) = stack.pop() {
            take_children(&mut cur, &mut stack);
        }
    }
}

impl ClosedTree {
    #[inline]
    fn has_canonical(&self) -> bool {
        match self {
            Self::Leaf { has_canonical, .. }
            | Self::SplitOr { has_canonical, .. }
            | Self::SplitNegAnd { has_canonical, .. }
            | Self::SplitImp { has_canonical, .. }
            | Self::SplitLem { has_canonical, .. } => *has_canonical,
        }
    }
}

/// Active quantified source inside a branch for E-matching & `HintedUniversals`.
#[derive(Clone, Debug)]
struct BranchRule {
    source: ReasonId,
    source_canonical: bool,
    rule: std::sync::Arc<CompiledRule>,
    last_epoch: u64,
    last_atom_count: usize,
    last_app_count: usize,
    last_expand_epoch: u64,
    last_expand_atoms: usize,
}

#[derive(Clone, Debug)]
struct BranchUniversal {
    source: ReasonId,
    source_canonical: bool,
    formula: FormulaId,
    arity: usize,
    hints: std::sync::Arc<[UniversalHint]>,
    fallback_cursor: usize,
    hint_cursor: usize,
    last_epoch: u64,
    last_atom_count: usize,
}

#[derive(Clone, Debug)]
enum PendingBeta {
    Or(ReasonId, FormulaId, FormulaId),
    NegAnd(ReasonId, FormulaId, FormulaId),
    Imp(ReasonId, FormulaId, FormulaId),
    Lem(FormulaId),
}

/// Waitable internal parent node in the open-branch forest (enables fair interleaving!).
#[derive(Clone, Debug)]
struct SplitNode {
    parent: Option<(usize, bool)>, // (parent_split_id, is_left_child)
    kind: SplitKind,
    left: Option<ClosedTree>,
    right: Option<ClosedTree>,
}

#[derive(Clone, Debug)]
enum SplitKind {
    Or {
        or_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
    },
    NegAnd {
        neg_and_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
    },
    Imp {
        imp_reason: ReasonId,
        left_formula: FormulaId,
        right_formula: FormulaId,
    },
    Lem {
        pivot: FormulaId,
    },
}

type AtomHeadIndex = HashMap<(bool, RigidHead), Vec<(FormulaId, ReasonId, bool)>>;
type JoinedSubstList = Vec<(Vec<Option<TermId>>, bool)>;

/// Lazily synced O(1) congruence lookup index for `justify_branch_leaf` (`R15-G7-P1-7`).
/// Avoids O(|br.atoms|) linear scans on every rule premise probe when `br.eq.merge_epoch > 0`.
#[derive(Clone, Debug, Default)]
struct AtomCongruenceIndex {
    atoms_indexed: usize,
    merge_epoch: u64,
    by_class: HashMap<(bool, u32), usize>,
    by_app_sig: HashMap<(bool, u32, u32), usize>,
}

#[derive(Clone, Debug)]
struct BranchState {
    /// Link to enclosing `SplitNode` (`None` = root branch).
    parent: Option<(usize, bool)>,
    /// Number of branch-local assumptions above `base_ctx` (0 if goal is `Falsum` at root, 1 if `¬goal` assumed).
    assumption_depth: usize,
    /// Map from `SignedFormula` to `(first_reason, optional_canonical_reason)`.
    signed: HashMap<SignedFormula, (ReasonId, Option<ReasonId>)>,
    /// All asserted signed formulas for fast E-matching & unit-prop scans.
    atoms: Vec<(SignedFormula, ReasonId, bool)>,
    /// Atoms indexed by `(positive, RigidHead)` for O(1) E-matching & universal hint triggers!
    atoms_by_head: AtomHeadIndex,
    /// Lazy congruence lookup index keyed by `(positive, rep)` and `(positive, fn_rep, arg_rep)`.
    atom_cong_index: Option<Box<AtomCongruenceIndex>>,
    /// Active alpha/unit propagation queue.
    alpha_queue: VecDeque<(SignedFormula, ReasonId)>,
    /// Active binary clauses waiting for unit propagation (`T(A∨B)`, `F(A∧B)`, `T(A→B)`, `T(A=B)`, `F(A=B)`).
    watchers: HashMap<FormulaId, Vec<(SignedFormula, ReasonId)>>,
    /// Pending branching formulas (`beta`).
    beta_queue: VecDeque<PendingBeta>,
    /// Keyed by `(tag, formula, is_canonical_when_required)` so a beta formula first asserted
    /// non-canonically and later upgraded canonically is re-queued (`R14-G3-F10`).
    beta_seen: HashSet<(u8, FormulaId, bool)>,
    /// Compiled E-matching rules (`∀x. P(x) → Q(x)`).
    rules: Vec<BranchRule>,
    /// Raw outer-`Set` universals for `HintedUniversals(32, 128)`.
    universals: Vec<BranchUniversal>,
    /// Deduplication of `(source_reason, subst_term_ids)` already instantiated on this branch.
    instantiated: HashSet<(ReasonId, Vec<u32>)>,
    /// Deduplication of `(rule_index, subst_term_ids)` already emitted on this branch
    /// (with canonical support when `require_canonical == true`), avoiding repeated `instantiate_slots`
    /// allocations on unchanged candidate tuples (`R15-G7-P1-7`).
    rule_fired: HashSet<(usize, Vec<u32>)>,
    /// Branch-local congruence closure state.
    eq: EqualityState<ReasonId>,
    /// True once this branch exhausted all alpha/CC/E-match/hint/beta steps without closing.
    saturated: bool,
    /// Deferred non-canonical leaf closure saved when `require_canonical == true` so a
    /// branching proof succeeds whenever at least one sibling leaf closes canonically (`R15-G3-P2-4`).
    non_canon_fallback: Option<BranchClosure>,
    /// Hint/fallback 4:1 fairness counter (0..3 = hint turn, 4 = fallback turn).
    fair_turn: u8,
}

impl BranchState {
    fn new(assumption_depth: usize, initial_terms: usize) -> Self {
        Self {
            parent: None,
            assumption_depth,
            signed: HashMap::with_capacity(64),
            atoms: Vec::with_capacity(64),
            atoms_by_head: HashMap::new(),
            atom_cong_index: None,
            alpha_queue: VecDeque::with_capacity(32),
            watchers: HashMap::new(),
            beta_queue: VecDeque::new(),
            beta_seen: HashSet::new(),
            rules: Vec::new(),
            universals: Vec::new(),
            instantiated: HashSet::new(),
            rule_fired: HashSet::new(),
            eq: EqualityState::new(initial_terms),
            saturated: false,
            non_canon_fallback: None,
            fair_turn: 0,
        }
    }

    #[inline]
    fn get_reason(&self, sf: SignedFormula, prefer_canon: bool) -> Option<ReasonId> {
        let &(first, canon) = self.signed.get(&sf)?;
        if prefer_canon {
            canon.or(Some(first))
        } else {
            Some(first)
        }
    }
}

/// Progress returned by `advance_refutation(quantum)`.
#[derive(Debug)]
pub enum RefutationProgress {
    /// Quantum expired; caller may resume with `advance_refutation` or inject more inputs.
    Pending,
    /// All branches closed and a valid kernel `BuiltProof<GlobalId>` has been materialized!
    Proved(BuiltProof<GlobalId>),
    /// All current open branches saturated without closing (caller may still call
    /// `resume_refutation_with_input` with newly unfolded definition views!).
    Saturated { missing_canonical: bool },
    /// Hard budget/resource limit reached.
    Exhausted(ObviousError),
}

/// Cumulative statistics for diagnostics/telemetry.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RefutationStats {
    pub work_consumed: usize,
    pub branch_nodes_created: usize,
    pub rule_instances_admitted: usize,
    pub universal_attempts: usize,
    pub universal_hint_steps: usize,
    pub equality_events: usize,
}

/// Resumable signed analytic tableau session for one `goal` in one `ProofContext`.
#[derive(Debug)]
pub struct RefutationSession {
    goal: ScopedCheckedCore<GlobalId>,
    goal_is_falsum: bool,
    inputs: Vec<RefutationInput>,
    input_formulas: Vec<(FormulaId, ReasonId, bool)>,
    pub catalogue: Catalogue,
    /// Generation tag per interned `TermId` (`0` = input/goal/definition, `g+1` = rule output).
    term_gens: Vec<u8>,
    /// Lazy `RigidHead -> Vec<TermId>` index over ground `App` terms with `generation <= 2`.
    apps_by_head: HashMap<RigidHead, Vec<TermId>>,
    indexed_app_count: usize,
    reasons: Vec<ProofReason>,
    reason_canonical: Vec<bool>,
    reason_formulas: Vec<Option<FormulaId>>,
    open_branches: VecDeque<BranchState>,
    saturated_branches: Vec<BranchState>,
    splits: Vec<SplitNode>,
    closed_root: Option<ClosedTree>,
    /// Even if `require_canonical == true`, remember if we found a non-canonical proof so we
    /// report `CanonicalDefinitionEvidenceRequired` accurately instead of `RefutationSaturated`!
    saw_non_canonical_closure: bool,
    work_remaining: usize,
    limits: RefutationLimits,
    univ_attempts_remaining: usize,
    univ_hints_remaining: usize,
    pub stats: RefutationStats,
}

impl RefutationSession {
    /// Start a new resumable refutation session for `goal` using initial certified `inputs`.
    pub fn start(
        ctx: &ProofContext<GlobalId>,
        inputs: Vec<RefutationInput>,
        goal: &ScopedCheckedCore<GlobalId>,
        limits: RefutationLimits,
    ) -> Result<Self, ObviousError> {
        let mut work = limits.work_limit;
        let mut catalogue = Catalogue::new(limits.ground_term_limit);
        catalogue.seed_context_binders(ctx, &mut work, ObviousLimit::RefutationWorkLimit)?;
        let goal_is_falsum = *goal.term() == CanonicalTerm::Falsum;
        let goal_formula =
            catalogue.intern_formula(ctx, goal, &mut work, ObviousLimit::RefutationWorkLimit)?;
        let (univ_attempts, univ_hints) = match limits.universals {
            UniversalPolicy::Disabled => (0, 0),
            UniversalPolicy::Existing(a) => (a, 0),
            UniversalPolicy::Hinted(a, h) => (a, h),
        };
        let mut sess = Self {
            goal: goal.clone(),
            goal_is_falsum,
            inputs: Vec::with_capacity(inputs.len()),
            input_formulas: Vec::with_capacity(inputs.len()),
            catalogue,
            term_gens: Vec::new(),
            apps_by_head: HashMap::new(),
            indexed_app_count: 0,
            reasons: Vec::with_capacity(128),
            reason_canonical: Vec::with_capacity(128),
            reason_formulas: Vec::with_capacity(128),
            open_branches: VecDeque::new(),
            saturated_branches: Vec::new(),
            splits: Vec::new(),
            closed_root: None,
            saw_non_canonical_closure: false,
            work_remaining: work,
            limits,
            univ_attempts_remaining: univ_attempts,
            univ_hints_remaining: univ_hints,
            stats: RefutationStats {
                work_consumed: limits.work_limit - work,
                branch_nodes_created: 1,
                ..Default::default()
            },
        };
        let mut root = BranchState::new(usize::from(!goal_is_falsum), sess.catalogue.term_count());
        if !goal_is_falsum {
            let ng_r = sess.add_reason(ProofReason::NegGoal, false);
            root.alpha_queue
                .push_back((SignedFormula::neg(goal_formula), ng_r));
        }
        sess.open_branches.push_back(root);
        for inp in inputs {
            sess.resume_with_input(ctx, inp)?;
        }
        Ok(sess)
    }

    #[inline]
    fn charge(&mut self) -> Result<(), ObviousError> {
        if self.work_remaining == 0 {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::RefutationWorkLimit,
            ));
        }
        self.work_remaining -= 1;
        self.stats.work_consumed += 1;
        Ok(())
    }

    #[inline]
    fn add_reason(&mut self, reason: ProofReason, is_canonical: bool) -> ReasonId {
        let id = ReasonId(self.reasons.len() as u32);
        self.reasons.push(reason);
        self.reason_canonical.push(is_canonical);
        self.reason_formulas.push(None);
        id
    }

    #[inline]
    fn note_reason_formula(&mut self, id: ReasonId, formula: FormulaId) {
        if let Some(slot) = self.reason_formulas.get_mut(id.0 as usize) {
            slot.get_or_insert(formula);
        }
    }

    #[inline]
    fn reason_formula(&self, id: ReasonId) -> Option<FormulaId> {
        self.reason_formulas.get(id.0 as usize).copied().flatten()
    }

    #[inline]
    fn is_canon(&self, id: ReasonId) -> bool {
        self.reason_canonical[id.0 as usize]
    }

    #[inline]
    fn commit_work(&mut self, remaining_after: usize) {
        self.stats.work_consumed += self.work_remaining.saturating_sub(remaining_after);
        self.work_remaining = remaining_after;
    }

    /// Returns `true` iff `root`'s proof-reason DAG transitively references `target`
    /// (iterative, pointer/id-memoized). Prevents `by definition` canonical round-trip
    /// laundering such as `Q -> D -> Q` or `P(∅) -> P(z) -> P(∅)` (`R15-G3-P1-2`).
    fn reason_depends_on(&self, root: ReasonId, target: ReasonId) -> bool {
        if root == target {
            return true;
        }
        let mut stack = vec![root];
        let mut seen: HashSet<u32> = HashSet::new();
        while let Some(rid) = stack.pop() {
            if rid == target {
                return true;
            }
            if !seen.insert(rid.0) {
                continue;
            }
            match &self.reasons[rid.0 as usize] {
                ProofReason::Input(_)
                | ProofReason::NegGoal
                | ProofReason::BranchAssumption { .. }
                | ProofReason::TruthIntro
                | ProofReason::EqRefl(_) => {}
                ProofReason::AndLeft(a)
                | ProofReason::AndRight(a)
                | ProofReason::NotElim(a)
                | ProofReason::Dne(a)
                | ProofReason::NegOrElim { neg_or: a, .. }
                | ProofReason::NegImpElim { neg_imp: a, .. }
                | ProofReason::ForallInst { source: a, .. } => stack.push(*a),
                ProofReason::AndIntro(a, b)
                | ProofReason::OrUnitRight {
                    or_r: a, neg_l: b, ..
                }
                | ProofReason::OrUnitLeft {
                    or_r: a, neg_r: b, ..
                }
                | ProofReason::ImpMp(a, b)
                | ProofReason::ImpMt {
                    imp_r: a,
                    neg_rhs: b,
                    ..
                }
                | ProofReason::NegAndUnitRight {
                    neg_and: a,
                    pos_l: b,
                    ..
                }
                | ProofReason::NegAndUnitLeft {
                    neg_and: a,
                    pos_r: b,
                    ..
                }
                | ProofReason::PropEqMp {
                    eq_r: a, arg_r: b, ..
                }
                | ProofReason::PropEqMt {
                    eq_r: a, neg_r: b, ..
                }
                | ProofReason::NegPropEqUnit {
                    neg_eq: a,
                    known_r: b,
                    ..
                } => {
                    stack.push(*a);
                    stack.push(*b);
                }
                ProofReason::Congruence { fn_path, arg_path } => {
                    for s in &fn_path.steps {
                        stack.push(s.reason);
                    }
                    for s in &arg_path.steps {
                        stack.push(s.reason);
                    }
                }
                ProofReason::EqTransport { src, path, .. } => {
                    stack.push(*src);
                    for s in &path.steps {
                        stack.push(s.reason);
                    }
                }
                ProofReason::EqPath(path) => {
                    for s in &path.steps {
                        stack.push(s.reason);
                    }
                }
                ProofReason::RuleApp {
                    source, premises, ..
                } => {
                    stack.push(*source);
                    for &p in premises {
                        stack.push(p);
                    }
                }
            }
        }
        false
    }

    /// Collect all `ProofReason::Input(idx)` indices reachable from `start_reasons` in `self.reasons`,
    /// returning `(any_canonical_input, non_canonical_input_indices)`.
    fn collect_reachable_root_inputs(&self, start_reasons: &[ReasonId]) -> (bool, Vec<usize>) {
        let mut seen_reasons = vec![false; self.reasons.len()];
        let mut seen_inputs = vec![false; self.inputs.len()];
        let mut stack: Vec<ReasonId> = start_reasons.to_vec();
        let push_path = |path: &EqualityPath<ReasonId>, stack: &mut Vec<ReasonId>| {
            for step in &path.steps {
                stack.push(step.reason);
            }
        };
        while let Some(r) = stack.pop() {
            let idx = r.0 as usize;
            if idx >= seen_reasons.len() || seen_reasons[idx] {
                continue;
            }
            seen_reasons[idx] = true;
            match &self.reasons[idx] {
                ProofReason::Input(inp_idx) => {
                    if *inp_idx < seen_inputs.len() {
                        seen_inputs[*inp_idx] = true;
                    }
                }
                ProofReason::NegGoal
                | ProofReason::BranchAssumption { .. }
                | ProofReason::TruthIntro
                | ProofReason::EqRefl(_) => {}
                ProofReason::AndLeft(p)
                | ProofReason::AndRight(p)
                | ProofReason::NotElim(p)
                | ProofReason::Dne(p)
                | ProofReason::NegOrElim { neg_or: p, .. }
                | ProofReason::NegImpElim { neg_imp: p, .. }
                | ProofReason::ForallInst { source: p, .. } => stack.push(*p),
                ProofReason::AndIntro(a, b)
                | ProofReason::OrUnitRight {
                    or_r: a, neg_l: b, ..
                }
                | ProofReason::OrUnitLeft {
                    or_r: a, neg_r: b, ..
                }
                | ProofReason::ImpMp(a, b)
                | ProofReason::ImpMt {
                    imp_r: a,
                    neg_rhs: b,
                    ..
                }
                | ProofReason::NegAndUnitRight {
                    neg_and: a,
                    pos_l: b,
                    ..
                }
                | ProofReason::NegAndUnitLeft {
                    neg_and: a,
                    pos_r: b,
                    ..
                }
                | ProofReason::PropEqMp {
                    eq_r: a, arg_r: b, ..
                }
                | ProofReason::PropEqMt {
                    eq_r: a, neg_r: b, ..
                }
                | ProofReason::NegPropEqUnit {
                    neg_eq: a,
                    known_r: b,
                    ..
                } => {
                    stack.push(*a);
                    stack.push(*b);
                }
                ProofReason::Congruence { fn_path, arg_path } => {
                    push_path(fn_path, &mut stack);
                    push_path(arg_path, &mut stack);
                }
                ProofReason::EqTransport { src, path, .. } => {
                    stack.push(*src);
                    push_path(path, &mut stack);
                }
                ProofReason::EqPath(path) => {
                    push_path(path, &mut stack);
                }
                ProofReason::RuleApp {
                    source, premises, ..
                } => {
                    stack.push(*source);
                    for &p in premises {
                        stack.push(p);
                    }
                }
            }
        }
        let mut any_canon = false;
        let mut non_canon = Vec::new();
        for (idx, used) in seen_inputs.into_iter().enumerate() {
            if !used {
                continue;
            }
            if self.inputs[idx].is_canonical {
                any_canon = true;
            } else {
                non_canon.push(idx);
            }
        }
        (any_canon, non_canon)
    }

    fn push_closure_reasons(closure: &BranchClosure, out: &mut Vec<ReasonId>) {
        match closure {
            BranchClosure::DirectFalsum(r) | BranchClosure::NegTruth(r) => out.push(*r),
            BranchClosure::Complementary { pos, neg } => {
                out.push(*pos);
                out.push(*neg);
            }
            BranchClosure::EqClash(EqualityClash::Disequality { path, diseq_reason }) => {
                out.push(*diseq_reason);
                for s in &path.steps {
                    out.push(s.reason);
                }
            }
            BranchClosure::EqClash(EqualityClash::Proposition {
                true_reason,
                false_reason,
                path,
            }) => {
                out.push(*true_reason);
                out.push(*false_reason);
                for s in &path.steps {
                    out.push(s.reason);
                }
            }
        }
    }

    /// Run a lightweight non-canonical tableau (without materialization) to test whether
    /// `non_canon_indices` already refute `self.goal` without any canonical definition input.
    fn non_canonical_inputs_already_refute(
        &self,
        ctx: &ProofContext<GlobalId>,
        non_canon_indices: &[usize],
    ) -> bool {
        let non_canon_inputs: Vec<RefutationInput> = non_canon_indices
            .iter()
            .map(|&idx| self.inputs[idx].clone())
            .collect();
        let univ = match self.limits.universals {
            UniversalPolicy::Disabled => UniversalPolicy::Disabled,
            UniversalPolicy::Existing(a) => UniversalPolicy::Existing(a.min(16)),
            UniversalPolicy::Hinted(a, h) => UniversalPolicy::Hinted(a.min(16), h.min(64)),
        };
        let check_limits = RefutationLimits {
            work_limit: self.limits.work_limit.min(8_000),
            ground_term_limit: self.limits.ground_term_limit.min(512),
            branch_node_limit: self.limits.branch_node_limit.min(32),
            rule_instance_limit: self.limits.rule_instance_limit.min(64),
            universals: univ,
            require_canonical: false,
        };
        let Ok(mut sess) = Self::start(ctx, non_canon_inputs, &self.goal, check_limits) else {
            return false;
        };
        let mut steps_left = 1_024usize;
        while steps_left > 0 {
            if sess.closed_root.is_some() {
                return true;
            }
            let Some(mut branch) = sess.open_branches.pop_front() else {
                return false;
            };
            steps_left -= 1;
            match sess.step_branch(ctx, &mut branch) {
                Ok(StepOutcome::Closed(closure, has_canon)) => {
                    let leaf = ClosedTree::Leaf {
                        closure,
                        has_canonical: has_canon,
                    };
                    sess.record_branch_closed(branch.parent, leaf);
                }
                Ok(StepOutcome::Continue) => {
                    sess.open_branches.push_front(branch);
                }
                Ok(StepOutcome::Split(left, right)) => {
                    sess.open_branches.push_front(*left);
                    sess.open_branches.push_back(*right);
                }
                Ok(StepOutcome::Saturated) | Err(_) => return false,
            }
        }
        sess.closed_root.is_some()
    }

    /// Reject laundered canonical closures (`R19-G3-P1-1`, `R19-G3-P1-2`): verify that the
    /// closed tableau tree genuinely consumes at least one canonical input AND that the
    /// non-canonical inputs used by the tree do not already refute `self.goal` on their own.
    fn tree_genuinely_needs_canonical(
        &self,
        ctx: &ProofContext<GlobalId>,
        tree: &ClosedTree,
    ) -> bool {
        if !tree.has_canonical() {
            return false;
        }
        let mut roots = Vec::new();
        let mut stack = vec![tree];
        while let Some(node) = stack.pop() {
            match node {
                ClosedTree::Leaf { closure, .. } => Self::push_closure_reasons(closure, &mut roots),
                ClosedTree::SplitOr {
                    or_reason,
                    left,
                    right,
                    ..
                } => {
                    roots.push(*or_reason);
                    stack.push(right);
                    stack.push(left);
                }
                ClosedTree::SplitNegAnd {
                    neg_and_reason,
                    left,
                    right,
                    ..
                } => {
                    roots.push(*neg_and_reason);
                    stack.push(right);
                    stack.push(left);
                }
                ClosedTree::SplitImp {
                    imp_reason,
                    left,
                    right,
                    ..
                } => {
                    roots.push(*imp_reason);
                    stack.push(right);
                    stack.push(left);
                }
                ClosedTree::SplitLem {
                    pos_branch,
                    neg_branch,
                    ..
                } => {
                    stack.push(neg_branch);
                    stack.push(pos_branch);
                }
            }
        }
        let (any_canon, non_canon) = self.collect_reachable_root_inputs(&roots);
        if !any_canon {
            return false;
        }
        !self.non_canonical_inputs_already_refute(ctx, &non_canon)
    }

    /// Root-branch fast anti-laundering check (`R19-G3-P1-1`): if a single root leaf tries to
    /// close via a canonical `EqTransport` -> `ImpMp`/`RuleApp` detour whose non-canonical
    /// leaves already refute `self.goal`, reject the laundered leaf so search can continue.
    fn root_leaf_genuinely_needs_canonical(
        &self,
        ctx: &ProofContext<GlobalId>,
        closure: &BranchClosure,
    ) -> bool {
        let mut roots = Vec::new();
        Self::push_closure_reasons(closure, &mut roots);
        let (any_canon, non_canon) = self.collect_reachable_root_inputs(&roots);
        if !any_canon {
            return false;
        }
        !self.non_canonical_inputs_already_refute(ctx, &non_canon)
    }

    /// Peel any chain of proposition-level equality transports (`PropEqMp`, `PropEqMt`,
    /// `EqTransport`) back to the underlying non-transport origin reason (`R16-G3-P1-1`).
    fn peel_prop_transport_origin(&self, mut r: ReasonId) -> ReasonId {
        let mut guard = 0usize;
        while guard < self.reasons.len() {
            guard += 1;
            match &self.reasons[r.0 as usize] {
                ProofReason::PropEqMp { arg_r, .. } => r = *arg_r,
                ProofReason::PropEqMt { neg_r, .. } => r = *neg_r,
                ProofReason::EqTransport { src, .. } => r = *src,
                _ => break,
            }
        }
        r
    }

    /// Unified canonical-definition anti-laundering check (`R15-G3-P1-2`, `R16-G3-P1-1`):
    /// returns `true` iff closing `pos` against `neg` (directly or across `path`) genuinely
    /// requires canonical evidence, rejecting ALL 1-hop, N-hop, mixed `PropEqMp`/`EqTransport`,
    /// and `EqualityClash::Proposition` round-trips `T(Q) -> ... -> F(Q)` (or detours over
    /// formulas already connected by non-canonical equalities in `br.eq`).
    fn pair_closure_is_canonical(
        &mut self,
        br: &mut BranchState,
        pos: ReasonId,
        neg: ReasonId,
        path: Option<&EqualityPath<ReasonId>>,
    ) -> Result<bool, ObviousError> {
        let any_canon = self.is_canon(pos)
            || self.is_canon(neg)
            || path.is_some_and(|p| p.steps.iter().any(|s| s.is_canonical));
        if !any_canon {
            return Ok(false);
        }
        let orig_pos = self.peel_prop_transport_origin(pos);
        let orig_neg = self.peel_prop_transport_origin(neg);
        if self.is_canon(orig_pos) || self.is_canon(orig_neg) {
            return Ok(true);
        }
        if let (Some(pf), Some(nf)) = (self.reason_formula(orig_pos), self.reason_formula(orig_neg))
        {
            if pf == nf {
                return Ok(false);
            }
            if self.limits.require_canonical && br.eq.non_canon_pending {
                let mut w_nc = self.work_remaining;
                let nc_res = br
                    .eq
                    .refresh_non_canonical_congruence(&self.catalogue, &mut w_nc);
                self.commit_work(w_nc);
                nc_res?;
            }
            let pt = self.catalogue.formula(pf).term_id;
            let nt = self.catalogue.formula(nf).term_id;
            if br.eq.has_non_canonical_path(pt, nt) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Incrementally inject a newly derived/unfolded fact into ALL currently open & saturated
    /// branches (`resumeRefutationWithInput`), waking saturated branches back up!
    pub fn resume_with_input(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        input: RefutationInput,
    ) -> Result<(), ObviousError> {
        if self.closed_root.is_some() {
            return Ok(());
        }
        let is_canon = input.is_canonical;
        let mut work = self.work_remaining;
        let fid_res = self.catalogue.intern_formula(
            ctx,
            input.proof.statement(),
            &mut work,
            ObviousLimit::RefutationWorkLimit,
        );
        self.commit_work(work);
        let fid = fid_res?;
        let idx = self.inputs.len();
        self.inputs.push(input);
        let r = self.add_reason(ProofReason::Input(idx), is_canon);
        self.input_formulas.push((fid, r, is_canon));
        let sf = SignedFormula::pos(fid);
        let tcount = self.catalogue.term_count();
        for br in self.open_branches.iter_mut() {
            br.eq.ensure_capacity(tcount);
            br.alpha_queue.push_back((sf, r));
        }
        while let Some(mut br) = self.saturated_branches.pop() {
            br.saturated = false;
            br.eq.ensure_capacity(tcount);
            br.alpha_queue.push_back((sf, r));
            self.open_branches.push_back(br);
        }
        Ok(())
    }

    /// Run at most `quantum` tableau steps and return `Pending`, `Proved`, `Saturated`, or `Exhausted`.
    pub fn advance(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        quantum: usize,
    ) -> RefutationProgress {
        let mut steps_left = quantum.max(1);
        while steps_left > 0 {
            if let Some(tree) = self.closed_root.take() {
                if !self.limits.require_canonical || self.tree_genuinely_needs_canonical(ctx, &tree)
                {
                    match self.materialize_root(ctx, pool, conv_spent, &tree) {
                        Ok(pf) => return RefutationProgress::Proved(pf),
                        Err(e) => return RefutationProgress::Exhausted(e),
                    }
                }
                self.saw_non_canonical_closure = true;
                return RefutationProgress::Saturated {
                    missing_canonical: true,
                };
            }
            let Some(mut branch) = self.open_branches.pop_front() else {
                return RefutationProgress::Saturated {
                    missing_canonical: self.saw_non_canonical_closure,
                };
            };
            steps_left -= 1;
            match self.step_branch(ctx, &mut branch) {
                Ok(StepOutcome::Closed(closure, has_canon)) => {
                    if self.limits.require_canonical
                        && branch.parent.is_none()
                        && has_canon
                        && !self.root_leaf_genuinely_needs_canonical(ctx, &closure)
                    {
                        branch.non_canon_fallback.get_or_insert(closure);
                        self.saw_non_canonical_closure = true;
                        self.open_branches.push_front(branch);
                    } else {
                        let leaf = ClosedTree::Leaf {
                            closure,
                            has_canonical: has_canon,
                        };
                        self.record_branch_closed(branch.parent, leaf);
                    }
                }
                Ok(StepOutcome::Continue) => {
                    self.open_branches.push_front(branch);
                }
                Ok(StepOutcome::Split(left, right)) => {
                    // Breadth/fairness: push left to front and right to back so independent
                    // branches share universal & work budgets fairly.
                    self.open_branches.push_front(*left);
                    self.open_branches.push_back(*right);
                }
                Ok(StepOutcome::Saturated) => {
                    // Under `require_canonical`, if a sibling leaf already found a valid
                    // non-canonical closure, close that leaf with `has_canonical = false`
                    // so the proof still succeeds when a sibling branch closes canonically
                    // (`l.has_canonical() || r.has_canonical()`, `R15-G3-P2-4`).
                    if self.limits.require_canonical && branch.parent.is_some() {
                        if let Some(fb) = branch.non_canon_fallback.take() {
                            let leaf = ClosedTree::Leaf {
                                closure: fb,
                                has_canonical: false,
                            };
                            self.record_branch_closed(branch.parent, leaf);
                            continue;
                        }
                    }
                    branch.saturated = true;
                    self.saturated_branches.push(branch);
                    // Fail fast: if a branch saturated with no closure at all, the whole
                    // tableau cannot close until `resume_with_input` adds a new fact.
                    return RefutationProgress::Saturated {
                        missing_canonical: self.saw_non_canonical_closure,
                    };
                }
                Err(e) => return RefutationProgress::Exhausted(e),
            }
        }
        if let Some(tree) = self.closed_root.take() {
            if !self.limits.require_canonical || self.tree_genuinely_needs_canonical(ctx, &tree) {
                match self.materialize_root(ctx, pool, conv_spent, &tree) {
                    Ok(pf) => return RefutationProgress::Proved(pf),
                    Err(e) => return RefutationProgress::Exhausted(e),
                }
            }
            self.saw_non_canonical_closure = true;
            return RefutationProgress::Saturated {
                missing_canonical: true,
            };
        }
        RefutationProgress::Pending
    }

    fn record_branch_closed(&mut self, mut parent: Option<(usize, bool)>, mut tree: ClosedTree) {
        while let Some((split_id, is_left)) = parent {
            let node = &mut self.splits[split_id];
            if is_left {
                node.left = Some(tree);
            } else {
                node.right = Some(tree);
            }
            if node.left.is_some() && node.right.is_some() {
                let l = node.left.take().expect("left");
                let r = node.right.take().expect("right");
                let kind = node.kind.clone();
                let next_parent = node.parent;
                let combined_canon = l.has_canonical() || r.has_canonical();
                tree = match kind {
                    SplitKind::Or {
                        or_reason,
                        left_formula,
                        right_formula,
                    } => ClosedTree::SplitOr {
                        or_reason,
                        left_formula,
                        right_formula,
                        has_canonical: combined_canon,
                        left: Box::new(l),
                        right: Box::new(r),
                    },
                    SplitKind::NegAnd {
                        neg_and_reason,
                        left_formula,
                        right_formula,
                    } => ClosedTree::SplitNegAnd {
                        neg_and_reason,
                        left_formula,
                        right_formula,
                        has_canonical: combined_canon,
                        left: Box::new(l),
                        right: Box::new(r),
                    },
                    SplitKind::Imp {
                        imp_reason,
                        left_formula,
                        right_formula,
                    } => ClosedTree::SplitImp {
                        imp_reason,
                        left_formula,
                        right_formula,
                        has_canonical: combined_canon,
                        left: Box::new(l),
                        right: Box::new(r),
                    },
                    SplitKind::Lem { pivot } => ClosedTree::SplitLem {
                        pivot,
                        pos_branch: Box::new(l),
                        neg_branch: Box::new(r),
                        has_canonical: combined_canon,
                    },
                };
                parent = next_parent;
            } else {
                return;
            }
        }
        self.closed_root = Some(tree);
    }

    fn step_branch(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
    ) -> Result<StepOutcome, ObviousError> {
        self.charge()?;
        // Priority 1: Drain alpha & unit-propagation queue (fast non-branching work).
        if let Some((sf, reason)) = br.alpha_queue.pop_front() {
            if let Some((closure, hc)) = self.assert_signed(br, sf, reason)? {
                return Ok(StepOutcome::Closed(closure, hc));
            }
            return Ok(StepOutcome::Continue);
        }

        // Priority 2: Congruence closure refresh (`O(|apps|)` signature table).
        if br.eq.pending_refresh {
            let mut work = self.work_remaining;
            let reqs_res =
                br.eq
                    .refresh_congruence(&self.catalogue, self.limits.require_canonical, &mut work);
            self.commit_work(work);
            let reqs = reqs_res?;
            for req in reqs {
                self.stats.equality_events += 1;
                let r = self.add_reason(
                    ProofReason::Congruence {
                        fn_path: req.fn_path,
                        arg_path: req.arg_path,
                    },
                    req.has_canonical,
                );
                let mut w2 = self.work_remaining;
                let clash_res = br.eq.record_equality(
                    req.left_app,
                    req.right_app,
                    r,
                    req.has_canonical,
                    self.limits.require_canonical,
                    &mut w2,
                );
                self.commit_work(w2);
                let clash = clash_res?;
                if let Some(c) = clash {
                    let hc = self.clash_is_canonical(br, &c)?;
                    if !self.limits.require_canonical || hc {
                        return Ok(StepOutcome::Closed(BranchClosure::EqClash(c), hc));
                    }
                    br.non_canon_fallback
                        .get_or_insert(BranchClosure::EqClash(c));
                    self.saw_non_canonical_closure = true;
                }
                // Propagate `Prop`-level congruence directly into `alpha_queue`!
                if let (Some(lf), Some(rf)) = (
                    self.catalogue.lookup_formula_by_term(req.left_app),
                    self.catalogue.lookup_formula_by_term(req.right_app),
                ) {
                    self.propagate_prop_eq_congruence(br, lf, rf, req.left_app, req.right_app, r);
                }
            }
            if !br.alpha_queue.is_empty() || br.eq.pending_refresh {
                return Ok(StepOutcome::Continue);
            }
        }

        // Priority 3: Goal-directed + frozen-universe (zero term-growth) compiled rule E-matching!
        if self.limits.rule_instance_limit > 0 && self.try_fire_compiled_rules(ctx, br, false)? {
            return Ok(StepOutcome::Continue);
        }

        // Priority 4: Beta split (`T(A∨B)`, `F(A∧B)`, `T(A→B)`, `Lem(A)` for `Eq(Prop)`).
        while let Some(beta) = br.beta_queue.pop_front() {
            // Skip redundant splits whose conclusion is already decided on this branch
            // (retaining canonical splits when `require_canonical` is active and branch lacks canonical!).
            if self.beta_already_satisfied(br, &beta) {
                continue;
            }
            if self.stats.branch_nodes_created + 2 > self.limits.branch_node_limit {
                return Err(ObviousError::ResourceExhausted(
                    ObviousLimit::BranchNodeLimit,
                ));
            }
            let split_id = self.splits.len();
            let depth = br.assumption_depth;
            let (kind, left_sf, right_sf) = match beta {
                PendingBeta::Or(or_reason, lf, rf) => (
                    SplitKind::Or {
                        or_reason,
                        left_formula: lf,
                        right_formula: rf,
                    },
                    SignedFormula::pos(lf),
                    SignedFormula::pos(rf),
                ),
                PendingBeta::NegAnd(neg_and_reason, lf, rf) => (
                    SplitKind::NegAnd {
                        neg_and_reason,
                        left_formula: lf,
                        right_formula: rf,
                    },
                    SignedFormula::neg(lf),
                    SignedFormula::neg(rf),
                ),
                PendingBeta::Imp(imp_reason, lf, rf) => (
                    SplitKind::Imp {
                        imp_reason,
                        left_formula: lf,
                        right_formula: rf,
                    },
                    SignedFormula::neg(lf),
                    SignedFormula::pos(rf),
                ),
                PendingBeta::Lem(pivot) => (
                    SplitKind::Lem { pivot },
                    SignedFormula::pos(pivot),
                    SignedFormula::neg(pivot),
                ),
            };
            let parent_canon = match &kind {
                SplitKind::Or { or_reason, .. } => self.is_canon(*or_reason),
                SplitKind::NegAnd { neg_and_reason, .. } => self.is_canon(*neg_and_reason),
                SplitKind::Imp { imp_reason, .. } => self.is_canon(*imp_reason),
                SplitKind::Lem { .. } => false,
            };
            self.splits.push(SplitNode {
                parent: br.parent,
                kind,
                left: None,
                right: None,
            });
            // Propagate parent canonical support to the branch assumptions so leaves that
            // genuinely use a split of a canonical definition close with `has_canonical = true`,
            // while unrelated non-canonical leaves remain `false` (`R14-G3-F10`).
            let lr = self.add_reason(
                ProofReason::BranchAssumption {
                    depth_from_root: depth,
                },
                parent_canon,
            );
            let rr = self.add_reason(
                ProofReason::BranchAssumption {
                    depth_from_root: depth,
                },
                parent_canon,
            );
            let mut right_br = br.clone();
            br.parent = Some((split_id, true));
            br.assumption_depth = depth + 1;
            br.alpha_queue.push_back((left_sf, lr));

            right_br.parent = Some((split_id, false));
            right_br.assumption_depth = depth + 1;
            right_br.alpha_queue.push_back((right_sf, rr));
            self.stats.branch_nodes_created += 2;
            let left_br = std::mem::replace(br, BranchState::new(0, 0));
            return Ok(StepOutcome::Split(Box::new(left_br), Box::new(right_br)));
        }

        // Priority 5: Bounded generation-0 -> 1 term-generating forward rules (only after beta splits!).
        if self.limits.rule_instance_limit > 0 && self.try_fire_compiled_rules(ctx, br, true)? {
            return Ok(StepOutcome::Continue);
        }

        // Priority 6: `HintedUniversals(32, 128)` with **4:1 hint/fallback fairness**!
        if self.univ_attempts_remaining > 0 && self.try_instantiate_universal(ctx, br)? {
            return Ok(StepOutcome::Continue);
        }

        Ok(StepOutcome::Saturated)
    }

    fn beta_already_satisfied(&self, br: &BranchState, beta: &PendingBeta) -> bool {
        // Never re-split an already-satisfied disjunction/implication/negated-conjunction
        // or a syntactic tautology (`P → P`, `P ∨ ¬P`, `¬(P ∧ ¬P)`) solely to mint canonical
        // `BranchAssumption`s (`R19-G3-P1-2`).
        let has = |sf: SignedFormula| br.signed.contains_key(&sf);
        let is_neg_of = |a: FormulaId, b: FormulaId| {
            matches!(self.catalogue.formula(a).shape, FormulaShape::Not(inner) if inner == b)
                || matches!(self.catalogue.formula(b).shape, FormulaShape::Not(inner) if inner == a)
        };
        match *beta {
            PendingBeta::Or(_, lf, rf) => {
                has(SignedFormula::pos(lf)) || has(SignedFormula::pos(rf)) || is_neg_of(lf, rf)
            }
            PendingBeta::NegAnd(_, lf, rf) => {
                has(SignedFormula::neg(lf)) || has(SignedFormula::neg(rf)) || is_neg_of(lf, rf)
            }
            PendingBeta::Imp(_, lf, rf) => {
                lf == rf || has(SignedFormula::neg(lf)) || has(SignedFormula::pos(rf))
            }
            PendingBeta::Lem(pivot) => {
                has(SignedFormula::pos(pivot)) || has(SignedFormula::neg(pivot))
            }
        }
    }

    fn assert_signed(
        &mut self,
        br: &mut BranchState,
        sf: SignedFormula,
        reason: ReasonId,
    ) -> Result<Option<(BranchClosure, bool)>, ObviousError> {
        self.note_reason_formula(reason, sf.formula);
        let is_canon = self.is_canon(reason);
        let req_c = self.limits.require_canonical;
        if let Some(&(first_r, canon_opt)) = br.signed.get(&sf) {
            let is_branch_assump = matches!(
                self.reasons[reason.0 as usize],
                ProofReason::BranchAssumption { .. }
            );
            if is_canon
                && canon_opt.is_none()
                && !is_branch_assump
                && !self.reason_depends_on(reason, first_r)
            {
                if let Some(entry) = br.signed.get_mut(&sf) {
                    entry.1 = Some(reason);
                }
            } else {
                return Ok(None);
            }
        } else {
            br.signed
                .insert(sf, (reason, if is_canon { Some(reason) } else { None }));
        }

        let shape = self.catalogue.formula(sf.formula).shape.clone();
        let tid = self.catalogue.formula(sf.formula).term_id;

        // Direct ⊥ / ¬⊤ closure.
        if sf.positive && matches!(shape, FormulaShape::Falsum) {
            if !req_c || is_canon {
                return Ok(Some((BranchClosure::DirectFalsum(reason), is_canon)));
            }
            br.non_canon_fallback
                .get_or_insert(BranchClosure::DirectFalsum(reason));
            self.saw_non_canonical_closure = true;
        }
        if !sf.positive && matches!(shape, FormulaShape::Truth) {
            if !req_c || is_canon {
                return Ok(Some((BranchClosure::NegTruth(reason), is_canon)));
            }
            br.non_canon_fallback
                .get_or_insert(BranchClosure::NegTruth(reason));
            self.saw_non_canonical_closure = true;
        }

        // Direct complementary contradiction `T(P)` vs `F(P)`.
        if let Some(&(opp_first, opp_canon)) = br.signed.get(&sf.flipped()) {
            let opp_r = if req_c && !is_canon {
                opp_canon.unwrap_or(opp_first)
            } else {
                opp_first
            };
            let (pos, neg) = if sf.positive {
                (reason, opp_r)
            } else {
                (opp_r, reason)
            };
            let hc = if req_c {
                self.pair_closure_is_canonical(br, pos, neg, None)?
            } else {
                is_canon || self.is_canon(opp_r)
            };
            if !req_c || hc {
                return Ok(Some((BranchClosure::Complementary { pos, neg }, hc)));
            }
            br.non_canon_fallback
                .get_or_insert(BranchClosure::Complementary { pos, neg });
            self.saw_non_canonical_closure = true;
        }

        // Record in branch atom indices (for E-matching & universal hint matching).
        br.atoms.push((sf, reason, is_canon));
        if let Some(rh) = rigid_head_of(self.catalogue.formula_term(sf.formula), 0) {
            br.atoms_by_head
                .entry((sf.positive, rh))
                .or_default()
                .push((sf.formula, reason, is_canon));
        }

        // Record polarity in `EqualityState` (detects `T(P)`, `F(Q)`, `P =_Prop Q` clashes!).
        let mut work = self.work_remaining;
        let pol_clash_res = br.eq.record_polarity(
            tid,
            sf.formula,
            sf.positive,
            reason,
            is_canon,
            req_c,
            &mut work,
        );
        self.commit_work(work);
        let pol_clash = pol_clash_res?;
        if let Some(c) = pol_clash {
            let hc = self.clash_is_canonical(br, &c)?;
            if !req_c || hc {
                return Ok(Some((BranchClosure::EqClash(c), hc)));
            }
            br.non_canon_fallback
                .get_or_insert(BranchClosure::EqClash(c));
            self.saw_non_canonical_closure = true;
        }

        // Trigger boolean unit-propagation watchers referencing `sf.formula`.
        if let Some(ws) = br.watchers.get(&sf.formula).cloned() {
            for (wsf, wr) in ws {
                self.fire_unit_watcher(br, wsf, wr);
            }
        }

        // Decompose connective according to sign (alpha immediately, beta queued).
        match (sf.positive, shape) {
            (true, FormulaShape::Not(inner)) => {
                // `T(¬A)` IS `BuiltProof` of `¬A`, but allocate a dedicated `NotElim`
                // `ReasonId` so `reason_formulas[nr]` records `Some(inner)` instead of
                // keeping `Some(¬inner)` (`R17-G3-P1-1`).
                let nr = self.add_reason(ProofReason::NotElim(reason), is_canon);
                br.alpha_queue.push_back((SignedFormula::neg(inner), nr));
            }
            (false, FormulaShape::Not(inner)) => {
                // `F(¬A)` (= `¬¬A`) -> `T(A)` via DNE!
                let dr = self.add_reason(ProofReason::Dne(reason), is_canon);
                br.alpha_queue.push_back((SignedFormula::pos(inner), dr));
            }
            (true, FormulaShape::And(lf, rf)) => {
                let lr = self.add_reason(ProofReason::AndLeft(reason), is_canon);
                let rr = self.add_reason(ProofReason::AndRight(reason), is_canon);
                br.alpha_queue.push_back((SignedFormula::pos(lf), lr));
                br.alpha_queue.push_back((SignedFormula::pos(rf), rr));
            }
            (false, FormulaShape::Or(lf, rf)) => {
                let lr = self.add_reason(
                    ProofReason::NegOrElim {
                        neg_or: reason,
                        formula_or: sf.formula,
                        left: true,
                    },
                    is_canon,
                );
                let rr = self.add_reason(
                    ProofReason::NegOrElim {
                        neg_or: reason,
                        formula_or: sf.formula,
                        left: false,
                    },
                    is_canon,
                );
                br.alpha_queue.push_back((SignedFormula::neg(lf), lr));
                br.alpha_queue.push_back((SignedFormula::neg(rf), rr));
            }
            (false, FormulaShape::Imp(lf, rf)) => {
                let lr = self.add_reason(
                    ProofReason::NegImpElim {
                        neg_imp: reason,
                        formula_imp: sf.formula,
                        left: true,
                    },
                    is_canon,
                );
                let rr = self.add_reason(
                    ProofReason::NegImpElim {
                        neg_imp: reason,
                        formula_imp: sf.formula,
                        left: false,
                    },
                    is_canon,
                );
                br.alpha_queue.push_back((SignedFormula::pos(lf), lr));
                br.alpha_queue.push_back((SignedFormula::neg(rf), rr));
            }
            (true, FormulaShape::Or(lf, rf)) => {
                br.watchers.entry(lf).or_default().push((sf, reason));
                br.watchers.entry(rf).or_default().push((sf, reason));
                self.fire_unit_watcher(br, sf, reason);
                if br.beta_seen.insert((1, sf.formula, req_c && is_canon)) {
                    br.beta_queue.push_back(PendingBeta::Or(reason, lf, rf));
                }
            }
            (false, FormulaShape::And(lf, rf)) => {
                br.watchers.entry(lf).or_default().push((sf, reason));
                br.watchers.entry(rf).or_default().push((sf, reason));
                self.fire_unit_watcher(br, sf, reason);
                if br.beta_seen.insert((2, sf.formula, req_c && is_canon)) {
                    br.beta_queue.push_back(PendingBeta::NegAnd(reason, lf, rf));
                }
            }
            (true, FormulaShape::Imp(lf, rf)) => {
                br.watchers.entry(lf).or_default().push((sf, reason));
                br.watchers.entry(rf).or_default().push((sf, reason));
                self.fire_unit_watcher(br, sf, reason);
                if br.beta_seen.insert((3, sf.formula, req_c && is_canon)) {
                    br.beta_queue.push_back(PendingBeta::Imp(reason, lf, rf));
                }
            }
            (
                true,
                FormulaShape::Eq {
                    left,
                    right,
                    prop_pair,
                    ..
                },
            ) => {
                self.stats.equality_events += 1;
                let mut w2 = self.work_remaining;
                let clash_res = br
                    .eq
                    .record_equality(left, right, reason, is_canon, req_c, &mut w2);
                self.commit_work(w2);
                let clash = clash_res?;
                if let Some(c) = clash {
                    let hc = self.clash_is_canonical(br, &c)?;
                    if !req_c || hc {
                        return Ok(Some((BranchClosure::EqClash(c), hc)));
                    }
                    br.non_canon_fallback
                        .get_or_insert(BranchClosure::EqClash(c));
                    self.saw_non_canonical_closure = true;
                }
                if let Some((lf, rf)) = prop_pair {
                    br.watchers.entry(lf).or_default().push((sf, reason));
                    br.watchers.entry(rf).or_default().push((sf, reason));
                    self.fire_unit_watcher(br, sf, reason);
                    // Only queue `Lem(lf)` split when `lf` or `rf` is compound, and NEVER
                    // from a canonical `Prop` definition under `MustUseCanonicalDefinition`
                    // (prevents laundering non-canonical contradictions via `LEM(D)` on an
                    // unused compound local definition `D =_Prop ¬P` / `P ∧ P`, `R17-G3-P1-2`).
                    let compound = !matches!(self.catalogue.formula(lf).shape, FormulaShape::Atom)
                        || !matches!(self.catalogue.formula(rf).shape, FormulaShape::Atom);
                    if !(req_c && is_canon) && compound && br.beta_seen.insert((4, lf, false)) {
                        br.beta_queue.push_back(PendingBeta::Lem(lf));
                    }
                }
            }
            (
                false,
                FormulaShape::Eq {
                    left,
                    right,
                    prop_pair,
                    ..
                },
            ) => {
                self.stats.equality_events += 1;
                let mut w2 = self.work_remaining;
                let clash_res = br
                    .eq
                    .record_disequality(left, right, reason, is_canon, req_c, &mut w2);
                self.commit_work(w2);
                let clash = clash_res?;
                if let Some(c) = clash {
                    let hc = self.clash_is_canonical(br, &c)?;
                    if !req_c || hc {
                        return Ok(Some((BranchClosure::EqClash(c), hc)));
                    }
                    br.non_canon_fallback
                        .get_or_insert(BranchClosure::EqClash(c));
                    self.saw_non_canonical_closure = true;
                }
                if let Some((lf, rf)) = prop_pair {
                    br.watchers.entry(lf).or_default().push((sf, reason));
                    br.watchers.entry(rf).or_default().push((sf, reason));
                    self.fire_unit_watcher(br, sf, reason);
                    if br.beta_seen.insert((4, lf, false)) {
                        br.beta_queue.push_back(PendingBeta::Lem(lf));
                    }
                }
            }
            (true, FormulaShape::Forall(_)) => {
                // Compile extended projected rules (`RuleProjectionCursor`, splitting `∀x. A ∧ B`!).
                let fterm = self.catalogue.formula_term(sf.formula);
                let projected = compile_projected_rules(fterm, 32);
                for rule in projected {
                    if rule.premises_cover_all
                        || rule.goal_trigger
                        || !rule.endpoint_triggers.is_empty()
                    {
                        br.rules.push(BranchRule {
                            source: reason,
                            source_canonical: is_canon,
                            rule: std::sync::Arc::new(rule),
                            last_epoch: u64::MAX,
                            last_atom_count: usize::MAX,
                            last_app_count: usize::MAX,
                            last_expand_epoch: u64::MAX,
                            last_expand_atoms: usize::MAX,
                        });
                    }
                }
                // Register for `HintedUniversals(32, 128)` if outer binders are `Set`.
                if self.limits.universals != UniversalPolicy::Disabled {
                    let (arity, hints) = extract_universal_hints(fterm, 24);
                    if arity > 0 && arity <= 6 {
                        br.universals.push(BranchUniversal {
                            source: reason,
                            source_canonical: is_canon,
                            formula: sf.formula,
                            arity,
                            hints: hints.into(),
                            fallback_cursor: 0,
                            hint_cursor: 0,
                            last_epoch: u64::MAX,
                            last_atom_count: usize::MAX,
                        });
                    }
                }
            }
            _ => {}
        }
        Ok(None)
    }

    fn propagate_prop_eq_congruence(
        &mut self,
        br: &mut BranchState,
        lf: FormulaId,
        rf: FormulaId,
        lt: TermId,
        rt: TermId,
        eq_reason: ReasonId,
    ) {
        let ec = self.is_canon(eq_reason);
        let fwd = EqualityPath {
            source: lt,
            target: rt,
            steps: vec![super::equality::EqualityStep {
                reason: eq_reason,
                direction: EqualityDirection::Forward,
                is_canonical: ec,
            }],
        };
        let bwd = EqualityPath {
            source: rt,
            target: lt,
            steps: vec![super::equality::EqualityStep {
                reason: eq_reason,
                direction: EqualityDirection::Reverse,
                is_canonical: ec,
            }],
        };
        let req_c = self.limits.require_canonical;
        let edge_canon = ec && (!req_c || !br.eq.are_non_canonically_equal(lt, rt));
        if let Some(lr) = br.get_reason(SignedFormula::pos(lf), req_c) {
            let tr = self.add_reason(
                ProofReason::EqTransport {
                    src: lr,
                    path: fwd.clone(),
                    positive: true,
                    target: rf,
                },
                edge_canon || self.is_canon(lr),
            );
            br.alpha_queue.push_back((SignedFormula::pos(rf), tr));
        }
        if let Some(ln) = br.get_reason(SignedFormula::neg(lf), req_c) {
            let tr = self.add_reason(
                ProofReason::EqTransport {
                    src: ln,
                    path: fwd,
                    positive: false,
                    target: rf,
                },
                edge_canon || self.is_canon(ln),
            );
            br.alpha_queue.push_back((SignedFormula::neg(rf), tr));
        }
        if let Some(rr) = br.get_reason(SignedFormula::pos(rf), req_c) {
            let tr = self.add_reason(
                ProofReason::EqTransport {
                    src: rr,
                    path: bwd.clone(),
                    positive: true,
                    target: lf,
                },
                edge_canon || self.is_canon(rr),
            );
            br.alpha_queue.push_back((SignedFormula::pos(lf), tr));
        }
        if let Some(rn) = br.get_reason(SignedFormula::neg(rf), req_c) {
            let tr = self.add_reason(
                ProofReason::EqTransport {
                    src: rn,
                    path: bwd,
                    positive: false,
                    target: lf,
                },
                edge_canon || self.is_canon(rn),
            );
            br.alpha_queue.push_back((SignedFormula::neg(lf), tr));
        }
    }

    fn fire_unit_watcher(&mut self, br: &mut BranchState, wsf: SignedFormula, wr: ReasonId) {
        let wc = self.is_canon(wr);
        let req_c = self.limits.require_canonical;
        let shape = self.catalogue.formula(wsf.formula).shape.clone();
        match (wsf.positive, shape) {
            (true, FormulaShape::Or(lf, rf)) => {
                if let Some(nl) = br.get_reason(SignedFormula::neg(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::OrUnitRight {
                            or_r: wr,
                            neg_l: nl,
                            formula_or: wsf.formula,
                        },
                        wc || self.is_canon(nl),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(rf), r));
                }
                if let Some(nr) = br.get_reason(SignedFormula::neg(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::OrUnitLeft {
                            or_r: wr,
                            neg_r: nr,
                            formula_or: wsf.formula,
                        },
                        wc || self.is_canon(nr),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(lf), r));
                }
            }
            (false, FormulaShape::And(lf, rf)) => {
                if let Some(pl) = br.get_reason(SignedFormula::pos(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegAndUnitRight {
                            neg_and: wr,
                            pos_l: pl,
                            formula_and: wsf.formula,
                        },
                        wc || self.is_canon(pl),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(rf), r));
                }
                if let Some(pr) = br.get_reason(SignedFormula::pos(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegAndUnitLeft {
                            neg_and: wr,
                            pos_r: pr,
                            formula_and: wsf.formula,
                        },
                        wc || self.is_canon(pr),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(lf), r));
                }
            }
            (true, FormulaShape::Imp(lf, rf)) => {
                if let Some(pl) = br.get_reason(SignedFormula::pos(lf), req_c) {
                    let r = self.add_reason(ProofReason::ImpMp(wr, pl), wc || self.is_canon(pl));
                    br.alpha_queue.push_back((SignedFormula::pos(rf), r));
                }
                if let Some(nr) = br.get_reason(SignedFormula::neg(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::ImpMt {
                            imp_r: wr,
                            neg_rhs: nr,
                            formula_imp: wsf.formula,
                        },
                        wc || self.is_canon(nr),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(lf), r));
                }
            }
            (
                true,
                FormulaShape::Eq {
                    prop_pair: Some((lf, rf)),
                    ..
                },
            ) => {
                let lt = self.catalogue.formula(lf).term_id;
                let rt = self.catalogue.formula(rf).term_id;
                let eq_canon = wc && (!req_c || !br.eq.are_non_canonically_equal(lt, rt));
                if let Some(pl) = br.get_reason(SignedFormula::pos(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::PropEqMp {
                            eq_r: wr,
                            arg_r: pl,
                            forward: true,
                        },
                        eq_canon || self.is_canon(pl),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(rf), r));
                }
                if let Some(pr) = br.get_reason(SignedFormula::pos(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::PropEqMp {
                            eq_r: wr,
                            arg_r: pr,
                            forward: false,
                        },
                        eq_canon || self.is_canon(pr),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(lf), r));
                }
                if let Some(nl) = br.get_reason(SignedFormula::neg(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::PropEqMt {
                            eq_r: wr,
                            neg_r: nl,
                            forward: true,
                            target: rf,
                        },
                        eq_canon || self.is_canon(nl),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(rf), r));
                }
                if let Some(nr) = br.get_reason(SignedFormula::neg(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::PropEqMt {
                            eq_r: wr,
                            neg_r: nr,
                            forward: false,
                            target: lf,
                        },
                        eq_canon || self.is_canon(nr),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(lf), r));
                }
            }
            (
                false,
                FormulaShape::Eq {
                    prop_pair: Some((lf, rf)),
                    ..
                },
            ) => {
                if let Some(pl) = br.get_reason(SignedFormula::pos(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegPropEqUnit {
                            neg_eq: wr,
                            known_r: pl,
                            known_is_left: true,
                            known_is_pos: true,
                            formula_eq: wsf.formula,
                        },
                        wc || self.is_canon(pl),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(rf), r));
                }
                if let Some(nl) = br.get_reason(SignedFormula::neg(lf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegPropEqUnit {
                            neg_eq: wr,
                            known_r: nl,
                            known_is_left: true,
                            known_is_pos: false,
                            formula_eq: wsf.formula,
                        },
                        wc || self.is_canon(nl),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(rf), r));
                }
                if let Some(pr) = br.get_reason(SignedFormula::pos(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegPropEqUnit {
                            neg_eq: wr,
                            known_r: pr,
                            known_is_left: false,
                            known_is_pos: true,
                            formula_eq: wsf.formula,
                        },
                        wc || self.is_canon(pr),
                    );
                    br.alpha_queue.push_back((SignedFormula::neg(lf), r));
                }
                if let Some(nr) = br.get_reason(SignedFormula::neg(rf), req_c) {
                    let r = self.add_reason(
                        ProofReason::NegPropEqUnit {
                            neg_eq: wr,
                            known_r: nr,
                            known_is_left: false,
                            known_is_pos: false,
                            formula_eq: wsf.formula,
                        },
                        wc || self.is_canon(nr),
                    );
                    br.alpha_queue.push_back((SignedFormula::pos(lf), r));
                }
            }
            _ => {}
        }
    }

    /// Fire compiled FO E-matching rules (`∀x. P_1(x) ∧ ... → Q(x)`) against branch assertions.
    fn sync_app_index(&mut self, default_gen: u8) {
        let tc = self.catalogue.term_count();
        if self.term_gens.len() < tc {
            self.term_gens.resize(tc, default_gen);
        }
        let app_len = self.catalogue.app_terms().len();
        while self.indexed_app_count < app_len {
            let (tid, _, _) = self.catalogue.app_terms()[self.indexed_app_count];
            self.indexed_app_count += 1;
            if self.term_gens.get(tid.0 as usize).copied().unwrap_or(0) <= 2 {
                if let Some(rh) = rigid_head_of(&self.catalogue.term(tid).term, 0) {
                    self.apps_by_head.entry(rh).or_default().push(tid);
                }
            }
        }
    }

    /// True if every ground compound `App` argument inside `formula` already exists in
    /// `self.catalogue` (modulo congruence closure `br.eq` when `br.eq.merge_epoch > 0`!).
    /// Example: if `carrier[S] == carrier[R]` in `br.eq` and `carrier[S] × carrier[S]` is in
    /// `catalogue`, then `carrier[R] × carrier[R]` resolves to the SAME congruence signature
    /// `(find(times), find(carrier[S]), find(carrier[S]))`, allowing `magma_mul_graph(R)` /
    /// `ring_add_graph(R)` to fire in O(1) while STILL rejecting self-expanding `(w, w) ∈ S×S`!
    fn resolve_term_class_mod_eq(
        &self,
        br: &BranchState,
        sig_index: Option<&HashMap<(u32, u32), TermId>>,
        term: &CanonicalTerm<GlobalId>,
        fuel: &mut usize,
    ) -> Option<u32> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        if let Some(tid) = self.catalogue.lookup_term(term) {
            return Some(br.eq.find_const(tid).0);
        }
        let sig_map = sig_index?;
        if let CanonicalTerm::App(f, a) = term {
            let fr = self.resolve_term_class_mod_eq(br, sig_index, f, fuel)?;
            let ar = self.resolve_term_class_mod_eq(br, sig_index, a, fuel)?;
            sig_map.get(&(fr, ar)).map(|&t| br.eq.find_const(t).0)
        } else {
            None
        }
    }

    fn build_sig_index(&self, br: &BranchState) -> HashMap<(u32, u32), TermId> {
        let apps = self.catalogue.app_terms();
        let mut map = HashMap::with_capacity(apps.len());
        for &(app_id, fn_id, arg_id) in apps {
            let sig = (br.eq.find_const(fn_id).0, br.eq.find_const(arg_id).0);
            map.entry(sig).or_insert(app_id);
        }
        map
    }

    fn formula_args_in_catalogue(
        &self,
        br: &BranchState,
        sig_index: &mut Option<HashMap<(u32, u32), TermId>>,
        formula: &CanonicalTerm<GlobalId>,
    ) -> bool {
        let mut stack = vec![(formula, true)]; // (term, is_prop_level)
        let mut steps = 0usize;
        while let Some((cur, is_prop)) = stack.pop() {
            steps += 1;
            if steps > 128 {
                return false;
            }
            if is_prop {
                match cur {
                    CanonicalTerm::Not(inner) => stack.push((inner.as_ref(), true)),
                    CanonicalTerm::And(l, r)
                    | CanonicalTerm::Or(l, r)
                    | CanonicalTerm::Imp(l, r) => {
                        stack.push((r.as_ref(), true));
                        stack.push((l.as_ref(), true));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        let sub_prop = *ty == felix_core::CoreType::Prop;
                        stack.push((r.as_ref(), sub_prop));
                        stack.push((l.as_ref(), sub_prop));
                    }
                    CanonicalTerm::App(_, _) => {
                        let (_, args) = cur.application_spine();
                        for arg in args {
                            stack.push((arg, false));
                        }
                    }
                    CanonicalTerm::Forall(_, _)
                    | CanonicalTerm::Exists(_, _)
                    | CanonicalTerm::Truth
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::Bound(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::Lam(_, _) => {}
                }
            } else if matches!(cur, CanonicalTerm::App(_, _))
                && self.catalogue.lookup_term(cur).is_none()
            {
                if br.eq.merge_epoch == 0 {
                    return false;
                }
                if sig_index.is_none() {
                    *sig_index = Some(self.build_sig_index(br));
                }
                let mut fuel = 64usize;
                if self
                    .resolve_term_class_mod_eq(br, sig_index.as_ref(), cur, &mut fuel)
                    .is_none()
                {
                    return false;
                }
            }
        }
        true
    }

    fn try_fire_compiled_rules(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
        allow_new_terms: bool,
    ) -> Result<bool, ObviousError> {
        self.sync_app_index(0);
        let cur_epoch = br.eq.merge_epoch;
        let cur_atoms = br.atoms.len();
        let cur_apps = self.indexed_app_count;
        let mut fired_any = false;
        let mut sig_index: Option<HashMap<(u32, u32), TermId>> = None;
        let num_rules = br.rules.len();
        for ri in 0..num_rules {
            if self.stats.rule_instances_admitted >= self.limits.rule_instance_limit {
                return Err(ObviousError::ResourceExhausted(
                    ObviousLimit::RuleInstanceLimit,
                ));
            }
            if allow_new_terms {
                if !br.rules[ri].rule.premises_cover_all {
                    continue;
                }
                if br.rules[ri].last_expand_epoch == cur_epoch
                    && br.rules[ri].last_expand_atoms == cur_atoms
                {
                    continue;
                }
                br.rules[ri].last_expand_epoch = cur_epoch;
                br.rules[ri].last_expand_atoms = cur_atoms;
            } else {
                let needs_apps = !br.rules[ri].rule.endpoint_triggers.is_empty();
                if br.rules[ri].last_epoch == cur_epoch
                    && br.rules[ri].last_atom_count == cur_atoms
                    && (!needs_apps || br.rules[ri].last_app_count == cur_apps)
                {
                    continue;
                }
                br.rules[ri].last_epoch = cur_epoch;
                br.rules[ri].last_atom_count = cur_atoms;
                br.rules[ri].last_app_count = cur_apps;
            }
            self.charge()?;
            let source = br.rules[ri].source;
            let source_canon = br.rules[ri].source_canonical;
            let rule = std::sync::Arc::clone(&br.rules[ri].rule);
            let arity = rule.binder_types.len();

            // Build candidate substitutions:
            // In frozen mode (`!allow_new_terms`), try GOAL-DIRECTED complementary-polarity
            // matching against `rule.result_inner` FIRST (e.g. `times_tuple_intro` hits
            // `F((a,c) ∈ A×C)` in O(1) without ever pairing unrelated `w ∈ S` atoms!), PLUS
            // rigid equality endpoint triggers (`fst_eq`, `snd_eq`), PLUS premise-driven join.
            let mut candidates: Vec<(Vec<Option<TermId>>, bool, bool)> = Vec::new(); // (sub, hc, from_endpoint)

            if !allow_new_terms {
                // Sub-pass 1: Goal-directed match against complementary branch atoms.
                if let Some(rh) = rule.result_head {
                    let goal_cands: Vec<FormulaId> = br
                        .atoms_by_head
                        .get(&(!rule.result_positive, rh))
                        .map(|v| v.iter().map(|x| x.0).collect())
                        .unwrap_or_default();
                    let mut goal_partial = Vec::new();
                    for fid in goal_cands {
                        self.charge()?;
                        let mut trial = vec![None; arity];
                        let mut fuel = 256usize;
                        if ematch_catalogued(
                            &rule.result_inner,
                            self.catalogue.formula(fid).term_id,
                            arity,
                            &self.catalogue,
                            &br.eq,
                            &mut trial,
                            &mut fuel,
                        ) {
                            goal_partial.push((trial, source_canon));
                            if goal_partial.len() >= 64 {
                                break;
                            }
                        }
                    }
                    if !goal_partial.is_empty() {
                        let joined = self.join_rule_premises(br, &rule, goal_partial, 64)?;
                        for (s, hc) in joined {
                            candidates.push((s, hc, false));
                        }
                    }
                }
                // Sub-pass 1b: Rigid equality / property `endpoint_triggers` matched directly
                // against existing `apps_by_head` terms FIRST (REGARDLESS of `premises_cover_all`!),
                // THEN filtered via `join_rule_premises`! Prevents conditional commutativity /
                // associativity rules (`surreal_add_commutative`, 17×17 = 289 `surreal(_)` pairs)
                // from dropping the actual branch terms `add(x*v, u*y)` under `cap = 128`!
                let mut ep_exhausted = false;
                if !rule.endpoint_triggers.is_empty() {
                    let mut ep_partial: Vec<(Vec<Option<TermId>>, bool)> = Vec::new();
                    for (trig_head, trig_pat) in &rule.endpoint_triggers {
                        let cands: Vec<TermId> = self
                            .apps_by_head
                            .get(trig_head)
                            .cloned()
                            .unwrap_or_default();
                        for tid in cands {
                            self.charge()?;
                            let mut trial = vec![None; arity];
                            let mut fuel = 256usize;
                            if ematch_catalogued(
                                trig_pat,
                                tid,
                                arity,
                                &self.catalogue,
                                &br.eq,
                                &mut trial,
                                &mut fuel,
                            ) {
                                ep_partial.push((trial, source_canon));
                                if ep_partial.len() >= 128 {
                                    ep_exhausted = true;
                                    break;
                                }
                            }
                        }
                        if ep_exhausted {
                            break;
                        }
                    }
                    if !ep_partial.is_empty() {
                        let joined = self.join_rule_premises(br, &rule, ep_partial, 128)?;
                        let ep_flag = !rule.premises_cover_all;
                        for (s, hc) in joined {
                            candidates.push((s, hc, ep_flag));
                        }
                    }
                }
                // Skip Sub-pass 2's redundant Cartesian premise join when Sub-pass 1b already
                // exhaustively matched a full-coverage rigid `App` endpoint trigger on a positive
                // `Eq(_, l, r)` rule (e.g. `add(x, y) = add(y, x)`, `add(add(x, y), z) = ...`)!
                let skip_subpass2 = !ep_exhausted
                    && rule.result_positive
                    && matches!(rule.result_inner, CanonicalTerm::Eq(_, _, _))
                    && rule.endpoint_triggers.iter().any(|(_, pat)| {
                        let mut slots = std::collections::BTreeSet::new();
                        crate::notion::formula_index::collect_outer_binder_slots(
                            pat, arity, &mut slots,
                        );
                        slots.len() == arity
                    });
                if !skip_subpass2 && (rule.premises_cover_all || !rule.endpoint_triggers.is_empty())
                {
                    let prem_partial = self.join_rule_premises(
                        br,
                        &rule,
                        vec![(vec![None; arity], source_canon)],
                        128,
                    )?;
                    if rule.premises_cover_all {
                        for (s, hc) in prem_partial {
                            candidates.push((s, hc, false));
                        }
                    } else if !prem_partial.is_empty() {
                        for (sub, hc) in prem_partial {
                            if sub.iter().all(Option::is_some) {
                                candidates.push((sub, hc, true));
                                continue;
                            }
                            for (trig_head, trig_pat) in &rule.endpoint_triggers {
                                let cands: Vec<TermId> = self
                                    .apps_by_head
                                    .get(trig_head)
                                    .cloned()
                                    .unwrap_or_default();
                                for tid in cands {
                                    self.charge()?;
                                    let mut trial = sub.clone();
                                    let mut fuel = 256usize;
                                    if ematch_catalogued(
                                        trig_pat,
                                        tid,
                                        arity,
                                        &self.catalogue,
                                        &br.eq,
                                        &mut trial,
                                        &mut fuel,
                                    ) && trial.iter().all(Option::is_some)
                                    {
                                        candidates.push((trial, hc, true));
                                        if candidates.len() >= 128 {
                                            break;
                                        }
                                    }
                                }
                                if candidates.len() >= 128 {
                                    break;
                                }
                            }
                        }
                    }
                }
            } else if rule.premises_cover_all {
                // Sub-pass 2 (`allow_new_terms == true`): bounded forward premise join.
                let prem_partial = self.join_rule_premises(
                    br,
                    &rule,
                    vec![(vec![None; arity], source_canon)],
                    32,
                )?;
                for (s, hc) in prem_partial {
                    candidates.push((s, hc, false));
                }
            }

            for (sub, _, from_endpoint) in candidates {
                self.charge()?;
                let Some(full_ids): Option<Vec<TermId>> = sub.into_iter().collect() else {
                    continue;
                };
                let fired_key = (ri, full_ids.iter().map(|t| t.0).collect::<Vec<u32>>());
                if br.rule_fired.contains(&fired_key) {
                    continue;
                }
                // Type-check each assigned `TermId` matches `rule.binder_types[slot]`.
                if !full_ids.iter().enumerate().all(|(slot, &tid)| {
                    self.catalogue.term(tid).checked.core_type() == &rule.binder_types[slot]
                }) {
                    continue;
                }
                let max_sub_gen = full_ids
                    .iter()
                    .map(|tid| self.term_gens.get(tid.0 as usize).copied().unwrap_or(0))
                    .max()
                    .unwrap_or(0);
                if allow_new_terms && max_sub_gen > 0 {
                    continue;
                }
                let subst_terms: Vec<CanonicalTerm<GlobalId>> = full_ids
                    .iter()
                    .map(|&tid| self.catalogue.term(tid).term.clone())
                    .collect();
                let res_term = instantiate_slots(&rule.result_template, &subst_terms);
                if !allow_new_terms
                    && !from_endpoint
                    && !self.formula_args_in_catalogue(br, &mut sig_index, &res_term)
                {
                    continue;
                }
                if from_endpoint
                    && max_sub_gen > 1
                    && !self.formula_args_in_catalogue(br, &mut sig_index, &res_term)
                {
                    continue;
                }
                if let Some(existing_tid) = self.catalogue.lookup_term(&res_term) {
                    if let Some(existing_fid) = self.catalogue.lookup_formula_by_term(existing_tid)
                    {
                        if let Some((_, canon_opt)) =
                            br.signed.get(&SignedFormula::pos(existing_fid))
                        {
                            if !self.limits.require_canonical || canon_opt.is_some() {
                                continue;
                            }
                        }
                    }
                }
                // Avoid redundant unit equality emissions when endpoints are already equal in CC.
                if !self.limits.require_canonical {
                    if let CanonicalTerm::Eq(_, ref el, ref er) = res_term {
                        if let (Some(tl), Some(tr)) = (
                            self.catalogue.lookup_term(el),
                            self.catalogue.lookup_term(er),
                        ) {
                            if br.eq.are_equal(tl, tr) {
                                continue;
                            }
                        }
                    }
                }
                // Build exact kernel-replayable `ReasonId` for each unsplit raw premise!
                let mut prem_reasons = Vec::with_capacity(rule.raw_premises.len());
                let mut total_canon = source_canon;
                let mut all_ok = true;
                for raw_p in &rule.raw_premises {
                    let inst_p = instantiate_slots(raw_p, &subst_terms);
                    if let Some(pr) = self.justify_branch_formula(ctx, br, &inst_p, true)? {
                        total_canon |= self.is_canon(pr);
                        prem_reasons.push(pr);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    continue;
                }
                let Ok(res_sc) = ctx.scoped_term(&res_term) else {
                    continue;
                };
                let mut work = self.work_remaining;
                let res_fid_res = self.catalogue.intern_formula(
                    ctx,
                    &res_sc,
                    &mut work,
                    ObviousLimit::RefutationWorkLimit,
                );
                self.commit_work(work);
                let res_fid = res_fid_res?;
                self.sync_app_index(max_sub_gen.saturating_add(1));
                br.eq.ensure_capacity(self.catalogue.term_count());
                if !self.limits.require_canonical || total_canon {
                    br.rule_fired.insert(fired_key);
                }
                let rr = self.add_reason(
                    ProofReason::RuleApp {
                        source,
                        eliminations: rule.eliminations.clone(),
                        subst: full_ids,
                        premises: prem_reasons,
                    },
                    total_canon,
                );
                self.stats.rule_instances_admitted += 1;
                br.alpha_queue.push_back((SignedFormula::pos(res_fid), rr));
                fired_any = true;
                if self.stats.rule_instances_admitted >= self.limits.rule_instance_limit {
                    break;
                }
            }
            if fired_any {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn join_rule_premises(
        &mut self,
        br: &BranchState,
        rule: &CompiledRule,
        mut partial: JoinedSubstList,
        cap: usize,
    ) -> Result<JoinedSubstList, ObviousError> {
        let arity = rule.binder_types.len();
        if rule.premise_leaves.is_empty() || partial.is_empty() {
            return Ok(partial);
        }
        // True MRV ordering: gather candidate counts per leaf first; fail in O(1) if any
        // non-equality leaf has zero matching signed atoms on this branch!
        let mut leaf_cands: Vec<(usize, usize, bool)> =
            Vec::with_capacity(rule.premise_leaves.len());
        for (li, leaf) in rule.premise_leaves.iter().enumerate() {
            let is_pos_eq = leaf.positive && matches!(leaf.formula, CanonicalTerm::Eq(_, _, _));
            let count = if let Some(rh) = leaf.head {
                br.atoms_by_head
                    .get(&(leaf.positive, rh))
                    .map_or(0, Vec::len)
            } else {
                br.atoms.len()
            };
            if count == 0 && !is_pos_eq {
                return Ok(Vec::new());
            }
            leaf_cands.push((count, li, is_pos_eq));
        }
        leaf_cands.sort_unstable_by_key(|&(c, li, is_eq)| (is_eq, c, li));
        let mut join_budget = 2_048usize;
        for (_, li, _) in leaf_cands {
            let leaf = &rule.premise_leaves[li];
            if partial.is_empty() || join_budget == 0 {
                break;
            }
            let mut next_partial = Vec::new();
            let cands: Vec<(FormulaId, ReasonId, bool)> = if let Some(rh) = leaf.head {
                br.atoms_by_head
                    .get(&(leaf.positive, rh))
                    .cloned()
                    .unwrap_or_default()
            } else {
                br.atoms
                    .iter()
                    .filter(|(sf, _, _)| sf.positive == leaf.positive)
                    .map(|(sf, r, c)| (sf.formula, *r, *c))
                    .collect()
            };
            for (sub, hc) in partial {
                if join_budget == 0 {
                    break;
                }
                // Skip E-matching if all slots in `leaf` are already assigned and the positive
                // equality holds in `eq`!
                if leaf.positive {
                    if let CanonicalTerm::Eq(_, ref pl, ref pr) = leaf.formula {
                        if let (Some(tl), Some(tr)) = (
                            self.resolve_bound_if_assigned(pl, arity, &sub),
                            self.resolve_bound_if_assigned(pr, arity, &sub),
                        ) {
                            if br.eq.are_equal(tl, tr) {
                                next_partial.push((sub, hc));
                                if next_partial.len() >= cap {
                                    break;
                                }
                                continue;
                            }
                        }
                    }
                }
                for &(fid, _, fc) in &cands {
                    if join_budget == 0 {
                        break;
                    }
                    join_budget -= 1;
                    self.charge()?;
                    let mut trial = sub.clone();
                    let mut fuel = 256usize;
                    if ematch_catalogued(
                        &leaf.formula,
                        self.catalogue.formula(fid).term_id,
                        arity,
                        &self.catalogue,
                        &br.eq,
                        &mut trial,
                        &mut fuel,
                    ) {
                        next_partial.push((trial, hc || fc));
                        if next_partial.len() >= cap {
                            break;
                        }
                    }
                }
            }
            partial = next_partial;
        }
        Ok(partial)
    }

    fn resolve_bound_if_assigned(
        &self,
        term: &CanonicalTerm<GlobalId>,
        arity: usize,
        subst: &[Option<TermId>],
    ) -> Option<TermId> {
        if let CanonicalTerm::Bound(ix) = term {
            if *ix < arity {
                return subst[arity - 1 - *ix];
            }
            return self
                .catalogue
                .lookup_term(&CanonicalTerm::Bound(*ix - arity));
        }
        self.catalogue.lookup_term(term)
    }

    /// Construct a `ReasonId` proving `formula` (with sign `positive`) from active assertions
    /// & congruence closure on `br` (handling conjunctive premises, double negation, symmetry,
    /// and equality congruence!). Iterative with `(ptr, positive)` memoization and work
    /// charging so deep/diamond `And` premises never overflow the stack or spin (`R14-G3-F7`).
    fn justify_branch_formula(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
        formula: &CanonicalTerm<GlobalId>,
        positive: bool,
    ) -> Result<Option<ReasonId>, ObviousError> {
        enum JStep<'a> {
            Visit(&'a CanonicalTerm<GlobalId>, bool),
            CombineAnd((usize, bool)),
        }
        let mut stack: Vec<JStep<'_>> = vec![JStep::Visit(formula, positive)];
        let mut results: Vec<ReasonId> = Vec::new();
        let mut memo: Option<HashMap<(usize, bool), ReasonId>> = None;
        let mut visited_count = 0usize;
        while let Some(step) = stack.pop() {
            match step {
                JStep::CombineAnd(key) => {
                    let rr = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let rl = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let hc = self.is_canon(rl) || self.is_canon(rr);
                    let rid = self.add_reason(ProofReason::AndIntro(rl, rr), hc);
                    if let Some(m) = memo.as_mut() {
                        m.insert(key, rid);
                    }
                    results.push(rid);
                }
                JStep::Visit(mut cur, mut pos) => loop {
                    self.charge()?;
                    visited_count += 1;
                    let key = (cur as *const CanonicalTerm<GlobalId> as usize, pos);
                    if let Some(m) = memo.as_ref() {
                        if let Some(&rid) = m.get(&key) {
                            results.push(rid);
                            break;
                        }
                    } else if visited_count > 32 {
                        memo = Some(HashMap::new());
                    }
                    if pos {
                        if let CanonicalTerm::And(l, r) = cur {
                            stack.push(JStep::CombineAnd(key));
                            stack.push(JStep::Visit(r.as_ref(), true));
                            cur = l.as_ref();
                            continue;
                        }
                        if let CanonicalTerm::Not(inner) = cur {
                            cur = inner.as_ref();
                            pos = false;
                            continue;
                        }
                        if *cur == CanonicalTerm::Truth {
                            let rid = self.add_reason(ProofReason::TruthIntro, false);
                            if let Some(m) = memo.as_mut() {
                                m.insert(key, rid);
                            }
                            results.push(rid);
                            break;
                        }
                    }
                    let Some(rid) = self.justify_branch_leaf(ctx, br, cur, pos)? else {
                        return Ok(None);
                    };
                    if let Some(m) = memo.as_mut() {
                        m.insert(key, rid);
                    }
                    results.push(rid);
                    break;
                },
            }
        }
        Ok(results.pop())
    }

    fn justify_branch_leaf(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
        formula: &CanonicalTerm<GlobalId>,
        positive: bool,
    ) -> Result<Option<ReasonId>, ObviousError> {
        let req_c = self.limits.require_canonical;
        if let Some(tid) = self.catalogue.lookup_term(formula) {
            if let Some(fid) = self.catalogue.lookup_formula_by_term(tid) {
                if let Some(r) = br.get_reason(
                    SignedFormula {
                        positive,
                        formula: fid,
                    },
                    req_c,
                ) {
                    return Ok(Some(r));
                }
            }
        }
        // Equality premise `l = r` satisfied by reflexivity or `br.eq` path!
        if positive {
            if let CanonicalTerm::Eq(_, l, r) = formula {
                if let (Some(lt), Some(rt)) = (
                    self.catalogue.lookup_term(l.as_ref()),
                    self.catalogue.lookup_term(r.as_ref()),
                ) {
                    if lt == rt {
                        return Ok(Some(self.add_reason(ProofReason::EqRefl(lt), false)));
                    }
                    if br.eq.are_equal(lt, rt) {
                        if req_c && br.eq.non_canon_pending {
                            let mut w_nc = self.work_remaining;
                            let nc_res = br
                                .eq
                                .refresh_non_canonical_congruence(&self.catalogue, &mut w_nc);
                            self.commit_work(w_nc);
                            nc_res?;
                        }
                        let mut w = self.work_remaining;
                        let path_res = if req_c && !br.eq.are_non_canonically_equal(lt, rt) {
                            match br.eq.equality_supported_path(lt, rt, &mut w) {
                                Ok(Some(p)) => Ok(Some(p)),
                                Ok(None) => br.eq.equality_path(lt, rt, &mut w),
                                Err(e) => Err(e),
                            }
                        } else {
                            br.eq.equality_path(lt, rt, &mut w)
                        };
                        self.commit_work(w);
                        let path = path_res?;
                        if let Some(p) = path {
                            let hc = p.steps.iter().any(|s| s.is_canonical)
                                && (!req_c || !br.eq.are_non_canonically_equal(lt, rt));
                            return Ok(Some(self.add_reason(ProofReason::EqPath(p), hc)));
                        }
                    }
                }
            }
        }
        // Try transporting an equivalent asserted atom `src` via `br.eq` without
        // speculatively polluting `catalogue` before a congruent atom exists (`R15-G7-P1-7`).
        // Fast path: if no equality merges have occurred on this branch, exact `br.get_reason`
        // above is already complete.
        if br.eq.merge_epoch == 0 {
            return Ok(None);
        }
        let CanonicalTerm::App(fn_term, arg_term) = formula else {
            return Ok(None);
        };
        let (Some(fn_id), Some(arg_id)) = (
            self.catalogue.lookup_term(fn_term.as_ref()),
            self.catalogue.lookup_term(arg_term.as_ref()),
        ) else {
            return Ok(None);
        };
        self.charge()?;
        let cur_epoch = br.eq.merge_epoch;
        let cur_len = br.atoms.len();
        let mut index = br
            .atom_cong_index
            .take()
            .unwrap_or_else(|| Box::new(AtomCongruenceIndex::default()));
        let start = if index.merge_epoch != cur_epoch {
            index.by_class.clear();
            index.by_app_sig.clear();
            index.merge_epoch = cur_epoch;
            index.atoms_indexed = 0;
            0
        } else {
            index.atoms_indexed
        };
        for idx in start..cur_len {
            if let Err(e) = self.charge() {
                br.atom_cong_index = Some(index);
                return Err(e);
            }
            let (sf, _, is_c) = br.atoms[idx];
            let stid = self.catalogue.formula(sf.formula).term_id;
            let srep = br.eq.find_const(stid).0;
            index
                .by_class
                .entry((sf.positive, srep))
                .and_modify(|prev| {
                    if req_c && is_c && !br.atoms[*prev].2 {
                        *prev = idx;
                    }
                })
                .or_insert(idx);
            if let Some((sfn, sarg)) = self.catalogue.term(stid).app {
                let sig = (
                    sf.positive,
                    br.eq.find_const(sfn).0,
                    br.eq.find_const(sarg).0,
                );
                index
                    .by_app_sig
                    .entry(sig)
                    .and_modify(|prev| {
                        if req_c && is_c && !br.atoms[*prev].2 {
                            *prev = idx;
                        }
                    })
                    .or_insert(idx);
            }
            index.atoms_indexed = idx + 1;
        }
        let existing_target_tid = self.catalogue.lookup_term(formula);
        let matched_idx: Option<(usize, bool)> = existing_target_tid
            .and_then(|ttid| {
                let trep = br.eq.find_const(ttid).0;
                index.by_class.get(&(positive, trep)).map(|&i| (i, true))
            })
            .or_else(|| {
                let sig = (
                    positive,
                    br.eq.find_const(fn_id).0,
                    br.eq.find_const(arg_id).0,
                );
                index.by_app_sig.get(&sig).map(|&i| (i, false))
            });
        br.atom_cong_index = Some(index);
        let Some((idx, direct_eq)) = matched_idx else {
            return Ok(None);
        };
        let (sf, sr, sc) = br.atoms[idx];
        let stid = self.catalogue.formula(sf.formula).term_id;
        let target_fid = if let Some(fid) =
            existing_target_tid.and_then(|ttid| self.catalogue.lookup_formula_by_term(ttid))
        {
            fid
        } else {
            let Ok(f_sc) = ctx.scoped_term(formula) else {
                return Ok(None);
            };
            let mut w = self.work_remaining;
            let fid_res = self.catalogue.intern_formula(
                ctx,
                &f_sc,
                &mut w,
                ObviousLimit::RefutationWorkLimit,
            );
            self.commit_work(w);
            let fid = fid_res?;
            br.eq.ensure_capacity(self.catalogue.term_count());
            fid
        };
        let target_tid = self.catalogue.formula(target_fid).term_id;
        if req_c && br.eq.non_canon_pending {
            let mut w_nc = self.work_remaining;
            let nc_res = br
                .eq
                .refresh_non_canonical_congruence(&self.catalogue, &mut w_nc);
            self.commit_work(w_nc);
            nc_res?;
        }
        if direct_eq {
            let mut w2 = self.work_remaining;
            let p_res = br.eq.equality_path(stid, target_tid, &mut w2);
            self.commit_work(w2);
            if let Some(p) = p_res? {
                let path_canon = p.steps.iter().any(|s| s.is_canonical)
                    && (!req_c || !br.eq.are_non_canonically_equal(stid, target_tid));
                let hc = sc || path_canon;
                return Ok(Some(self.add_reason(
                    ProofReason::EqTransport {
                        src: sr,
                        path: p,
                        positive,
                        target: target_fid,
                    },
                    hc,
                )));
            }
        } else if let Some((sfn, sarg)) = self.catalogue.term(stid).app {
            let mut w2 = self.work_remaining;
            let pair_res = (|| {
                let fp = br.eq.equality_path(sfn, fn_id, &mut w2)?;
                let ap = br.eq.equality_path(sarg, arg_id, &mut w2)?;
                Ok::<_, ObviousError>((fp, ap))
            })();
            self.commit_work(w2);
            if let (Some(fp), Some(ap)) = pair_res? {
                let raw_chc = fp.steps.iter().any(|s| s.is_canonical)
                    || ap.steps.iter().any(|s| s.is_canonical);
                let chc = raw_chc
                    && !(req_c
                        && br.eq.are_non_canonically_equal(sfn, fn_id)
                        && br.eq.are_non_canonically_equal(sarg, arg_id));
                let ceq = self.add_reason(
                    ProofReason::Congruence {
                        fn_path: fp,
                        arg_path: ap,
                    },
                    chc,
                );
                let p = EqualityPath {
                    source: stid,
                    target: target_tid,
                    steps: vec![super::equality::EqualityStep {
                        reason: ceq,
                        direction: EqualityDirection::Forward,
                        is_canonical: chc,
                    }],
                };
                return Ok(Some(self.add_reason(
                    ProofReason::EqTransport {
                        src: sr,
                        path: p,
                        positive,
                        target: target_fid,
                    },
                    sc || chc,
                )));
            }
        }
        Ok(None)
    }

    /// `HintedUniversals(32, 128)` instantiation with **4:1 hint/fallback fairness**
    /// (`Obvious/Refutation.hs`):
    /// - 4 out of 5 turns try complementary-polarity `UniversalHint` matches first (using
    ///   `univ_hints_remaining` up to 128), immediately finding `a`, `b` amidst 64/128 noise terms!
    /// - Every 5th turn (or when hints yield nothing) tries the next deterministic ground `Set`
    ///   tuple in admission order.
    fn try_instantiate_universal(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
    ) -> Result<bool, ObviousError> {
        if br.universals.is_empty() || self.catalogue.set_terms.is_empty() {
            return Ok(false);
        }
        let want_hint = self.univ_hints_remaining > 0 && br.fair_turn < 4;
        br.fair_turn = (br.fair_turn + 1) % 5;
        if want_hint && self.try_hinted_universal_step(ctx, br)? {
            return Ok(true);
        }
        if self.try_fallback_universal_step(ctx, br)? {
            return Ok(true);
        }
        if !want_hint && self.univ_hints_remaining > 0 {
            return self.try_hinted_universal_step(ctx, br);
        }
        Ok(false)
    }

    fn try_hinted_universal_step(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
    ) -> Result<bool, ObviousError> {
        let cur_epoch = br.eq.merge_epoch;
        let cur_atoms = br.atoms.len();
        let n_univs = br.universals.len();
        for ui in 0..n_univs {
            if self.univ_hints_remaining == 0 || self.univ_attempts_remaining == 0 {
                break;
            }
            if br.universals[ui].hints.is_empty() {
                continue;
            }
            if br.universals[ui].last_epoch == cur_epoch
                && br.universals[ui].last_atom_count == cur_atoms
            {
                continue;
            }
            let source = br.universals[ui].source;
            let source_canon = br.universals[ui].source_canonical;
            let formula = br.universals[ui].formula;
            let arity = br.universals[ui].arity;
            let hints = br.universals[ui].hints.clone();

            // Gather per-slot hinted `TermId`s from complementary-polarity branch atoms!
            let mut slot_hints: Vec<Vec<TermId>> = vec![Vec::new(); arity];
            for hint in hints.iter() {
                if self.univ_hints_remaining == 0 {
                    break;
                }
                let want_pol = !hint.positive;
                let cands: Vec<FormulaId> = if let Some(rh) = hint.head {
                    br.atoms_by_head
                        .get(&(want_pol, rh))
                        .map(|v| v.iter().map(|x| x.0).collect())
                        .unwrap_or_default()
                } else {
                    br.atoms
                        .iter()
                        .filter(|(sf, _, _)| sf.positive == want_pol)
                        .map(|(sf, _, _)| sf.formula)
                        .collect()
                };
                for fid in cands {
                    if self.univ_hints_remaining == 0 {
                        break;
                    }
                    self.univ_hints_remaining -= 1;
                    self.stats.universal_hint_steps += 1;
                    let mut sub = vec![None; arity];
                    let mut fuel = 128usize;
                    if ematch_catalogued(
                        &hint.pattern,
                        self.catalogue.formula(fid).term_id,
                        arity,
                        &self.catalogue,
                        &br.eq,
                        &mut sub,
                        &mut fuel,
                    ) {
                        for (s, val) in sub.into_iter().enumerate() {
                            if let Some(tid) = val {
                                if self.catalogue.term(tid).is_set && !slot_hints[s].contains(&tid)
                                {
                                    slot_hints[s].push(tid);
                                }
                            }
                        }
                    }
                }
            }
            let any_hint = slot_hints.iter().any(|v| !v.is_empty());
            if !any_hint {
                br.universals[ui].last_epoch = cur_epoch;
                br.universals[ui].last_atom_count = cur_atoms;
                continue;
            }
            // Fill any unhinted slot with small prefix of `catalogue.set_terms` (preferring non-noise!).
            for list in &mut slot_hints {
                if list.is_empty() {
                    list.extend(self.catalogue.set_terms.iter().copied().take(8));
                }
            }
            // Enumerate Cartesian combinations starting at `hint_cursor`.
            let total_combos: usize = slot_hints
                .iter()
                .try_fold(1usize, |acc, v| acc.checked_mul(v.len()))
                .unwrap_or(usize::MAX);
            while br.universals[ui].hint_cursor < total_combos.min(128) {
                let mut idx = br.universals[ui].hint_cursor;
                br.universals[ui].hint_cursor += 1;
                let mut tuple = Vec::with_capacity(arity);
                for list in slot_hints.iter().rev() {
                    tuple.push(list[idx % list.len()]);
                    idx /= list.len();
                }
                tuple.reverse();
                let key: Vec<u32> = tuple.iter().map(|t| t.0).collect();
                if br.instantiated.insert((source, key)) {
                    self.emit_universal_instance(ctx, br, source, source_canon, formula, tuple)?;
                    return Ok(true);
                }
            }
            br.universals[ui].last_epoch = cur_epoch;
            br.universals[ui].last_atom_count = cur_atoms;
        }
        Ok(false)
    }

    fn try_fallback_universal_step(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
    ) -> Result<bool, ObviousError> {
        let n_terms = self.catalogue.set_terms.len();
        if n_terms == 0 {
            return Ok(false);
        }
        for ui in 0..br.universals.len() {
            if self.univ_attempts_remaining == 0 {
                break;
            }
            let arity = br.universals[ui].arity;
            let source = br.universals[ui].source;
            let source_canon = br.universals[ui].source_canonical;
            let formula = br.universals[ui].formula;
            // Bounded deterministic base-`n_terms` enumeration (never overflows for small `arity`).
            let total: usize = (0..arity)
                .try_fold(1usize, |acc, _| acc.checked_mul(n_terms))
                .unwrap_or(usize::MAX);
            while br.universals[ui].fallback_cursor < total {
                let mut idx = br.universals[ui].fallback_cursor;
                br.universals[ui].fallback_cursor += 1;
                let mut tuple = Vec::with_capacity(arity);
                for _ in 0..arity {
                    tuple.push(self.catalogue.set_terms[idx % n_terms]);
                    idx /= n_terms;
                }
                tuple.reverse();
                let key: Vec<u32> = tuple.iter().map(|t| t.0).collect();
                if br.instantiated.insert((source, key)) {
                    self.emit_universal_instance(ctx, br, source, source_canon, formula, tuple)?;
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn emit_universal_instance(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        br: &mut BranchState,
        source: ReasonId,
        source_canon: bool,
        formula: FormulaId,
        subst: Vec<TermId>,
    ) -> Result<(), ObviousError> {
        self.univ_attempts_remaining = self.univ_attempts_remaining.saturating_sub(1);
        self.stats.universal_attempts += 1;
        let mut body = self.catalogue.formula_term(formula);
        for _ in 0..subst.len() {
            if let CanonicalTerm::Forall(_, b) = body {
                body = b.as_ref();
            } else {
                return Err(ObviousError::IntegrityFailure);
            }
        }
        let terms: Vec<CanonicalTerm<GlobalId>> = subst
            .iter()
            .map(|&tid| self.catalogue.term(tid).term.clone())
            .collect();
        let inst_term = instantiate_slots(body, &terms);
        let inst_sc = ctx
            .scoped_term(&inst_term)
            .map_err(|_| ObviousError::IntegrityFailure)?;
        let mut work = self.work_remaining;
        let inst_fid_res = self.catalogue.intern_formula(
            ctx,
            &inst_sc,
            &mut work,
            ObviousLimit::RefutationWorkLimit,
        );
        self.commit_work(work);
        let inst_fid = inst_fid_res?;
        br.eq.ensure_capacity(self.catalogue.term_count());
        let r = self.add_reason(ProofReason::ForallInst { source, subst }, source_canon);
        br.alpha_queue.push_back((SignedFormula::pos(inst_fid), r));
        Ok(())
    }

    fn clash_is_canonical(
        &mut self,
        br: &mut BranchState,
        clash: &EqualityClash<ReasonId>,
    ) -> Result<bool, ObviousError> {
        match clash {
            EqualityClash::Disequality { path, diseq_reason } => {
                if !self.is_canon(*diseq_reason) && !path.steps.iter().any(|s| s.is_canonical) {
                    return Ok(false);
                }
                let orig_diseq = self.peel_prop_transport_origin(*diseq_reason);
                if self.is_canon(orig_diseq) {
                    return Ok(true);
                }
                if self.limits.require_canonical && br.eq.non_canon_pending {
                    let mut w_nc = self.work_remaining;
                    let nc_res = br
                        .eq
                        .refresh_non_canonical_congruence(&self.catalogue, &mut w_nc);
                    self.commit_work(w_nc);
                    nc_res?;
                }
                Ok(!br.eq.has_non_canonical_path(path.source, path.target))
            }
            EqualityClash::Proposition {
                true_reason,
                false_reason,
                path,
            } => self.pair_closure_is_canonical(br, *true_reason, *false_reason, Some(path)),
        }
    }

    // -----------------------------------------------------------------------
    // Delayed certified kernel materialization (memoized per branch!)
    // -----------------------------------------------------------------------

    fn materialize_root(
        &self,
        base_ctx: &ProofContext<GlobalId>,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        tree: &ClosedTree,
    ) -> Result<BuiltProof<GlobalId>, ObviousError> {
        if self.goal_is_falsum {
            let mut memo = HashMap::new();
            return self.materialize_tree(base_ctx, 0, pool, conv_spent, tree, &mut memo);
        }
        let neg_goal =
            felix_core::negate_scoped_core(&self.goal).ok_or(ObviousError::IntegrityFailure)?;
        let root_ctx = base_ctx.extend_hypothesis(neg_goal.clone());
        let mut memo = HashMap::new();
        let bot = self.materialize_tree(&root_ctx, 1, pool, conv_spent, tree, &mut memo)?;
        let not_not_goal = negation_introduction_proof(base_ctx, neg_goal, bot)
            .map_err(|_| ObviousError::IntegrityFailure)?;
        double_negation_elimination_proof(base_ctx, self.goal.clone(), not_not_goal)
            .map_err(|_| ObviousError::IntegrityFailure)
    }

    /// Iteratively materialize a closed refutation tree in `O(1)` call-stack frames
    /// so deep right-skewed beta-split chains never overflow small thread stacks (`R14-G3-F9`).
    fn materialize_tree(
        &self,
        root_ctx: &ProofContext<GlobalId>,
        root_extra_hyps: usize,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        root_tree: &ClosedTree,
        root_memo: &mut HashMap<ReasonId, BuiltProof<GlobalId>>,
    ) -> Result<BuiltProof<GlobalId>, ObviousError> {
        enum MatFrame<'a> {
            Visit {
                ctx: ProofContext<GlobalId>,
                extra_hyps: usize,
                tree: &'a ClosedTree,
                use_root_memo: bool,
            },
            FinishOr {
                ctx: ProofContext<GlobalId>,
                p_or: BuiltProof<GlobalId>,
                l_sc: ScopedCheckedCore<GlobalId>,
                r_sc: ScopedCheckedCore<GlobalId>,
            },
            FinishNegAnd {
                ctx: ProofContext<GlobalId>,
                p_na: BuiltProof<GlobalId>,
                l_sc: ScopedCheckedCore<GlobalId>,
                r_sc: ScopedCheckedCore<GlobalId>,
                nl_sc: ScopedCheckedCore<GlobalId>,
                nr_sc: ScopedCheckedCore<GlobalId>,
            },
            FinishImp {
                ctx: ProofContext<GlobalId>,
                p_imp: BuiltProof<GlobalId>,
                l_sc: ScopedCheckedCore<GlobalId>,
                r_sc: ScopedCheckedCore<GlobalId>,
                nl_sc: ScopedCheckedCore<GlobalId>,
            },
            FinishLem {
                ctx: ProofContext<GlobalId>,
                p_sc: ScopedCheckedCore<GlobalId>,
                np_sc: ScopedCheckedCore<GlobalId>,
            },
        }
        let mut stack = vec![MatFrame::Visit {
            ctx: root_ctx.clone(),
            extra_hyps: root_extra_hyps,
            tree: root_tree,
            use_root_memo: true,
        }];
        let mut results: Vec<BuiltProof<GlobalId>> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                MatFrame::Visit {
                    ctx,
                    extra_hyps,
                    tree,
                    use_root_memo,
                } => {
                    let mut local_memo = HashMap::new();
                    let memo: &mut HashMap<ReasonId, BuiltProof<GlobalId>> = if use_root_memo {
                        root_memo
                    } else {
                        &mut local_memo
                    };
                    match tree {
                        ClosedTree::Leaf { closure, .. } => {
                            let leaf_pf = match closure {
                                BranchClosure::DirectFalsum(r) => {
                                    self.mat_reason(&ctx, extra_hyps, pool, conv_spent, *r, memo)?
                                }
                                BranchClosure::NegTruth(r) => {
                                    let nt = self
                                        .mat_reason(&ctx, extra_hyps, pool, conv_spent, *r, memo)?;
                                    let t = truth_introduction_proof(&ctx)
                                        .map_err(|_| ObviousError::IntegrityFailure)?;
                                    negation_elimination_proof(&ctx, t, nt)
                                        .map_err(|_| ObviousError::IntegrityFailure)?
                                }
                                BranchClosure::Complementary { pos, neg } => {
                                    let pp = self.mat_reason(
                                        &ctx, extra_hyps, pool, conv_spent, *pos, memo,
                                    )?;
                                    let pn = self.mat_reason(
                                        &ctx, extra_hyps, pool, conv_spent, *neg, memo,
                                    )?;
                                    negation_elimination_proof(&ctx, pp, pn)
                                        .map_err(|_| ObviousError::IntegrityFailure)?
                                }
                                BranchClosure::EqClash(clash) => match clash {
                                    EqualityClash::Disequality { path, diseq_reason } => {
                                        let peq = self.mat_path(
                                            &ctx, extra_hyps, pool, conv_spent, path, memo,
                                        )?;
                                        let pd = self.mat_reason(
                                            &ctx,
                                            extra_hyps,
                                            pool,
                                            conv_spent,
                                            *diseq_reason,
                                            memo,
                                        )?;
                                        negation_elimination_proof(&ctx, peq, pd)
                                            .map_err(|_| ObviousError::IntegrityFailure)?
                                    }
                                    EqualityClash::Proposition {
                                        true_reason,
                                        false_reason,
                                        path,
                                    } => {
                                        let pt = self.mat_reason(
                                            &ctx,
                                            extra_hyps,
                                            pool,
                                            conv_spent,
                                            *true_reason,
                                            memo,
                                        )?;
                                        let pf = self.mat_reason(
                                            &ctx,
                                            extra_hyps,
                                            pool,
                                            conv_spent,
                                            *false_reason,
                                            memo,
                                        )?;
                                        let pt_eq = if path.steps.is_empty() {
                                            pt
                                        } else {
                                            let peq = self.mat_path(
                                                &ctx, extra_hyps, pool, conv_spent, path, memo,
                                            )?;
                                            equality_modus_ponens_proof(peq, pt)
                                                .map_err(|_| ObviousError::IntegrityFailure)?
                                        };
                                        negation_elimination_proof(&ctx, pt_eq, pf)
                                            .map_err(|_| ObviousError::IntegrityFailure)?
                                    }
                                },
                            };
                            results.push(leaf_pf);
                        }
                        ClosedTree::SplitOr {
                            or_reason,
                            left_formula,
                            right_formula,
                            left,
                            right,
                            ..
                        } => {
                            let p_or = self
                                .mat_reason(&ctx, extra_hyps, pool, conv_spent, *or_reason, memo)?;
                            let l_sc = self.catalogue.formula_checked(*left_formula).clone();
                            let r_sc = self.catalogue.formula_checked(*right_formula).clone();
                            let l_ctx = ctx.extend_hypothesis(l_sc.clone());
                            let r_ctx = ctx.extend_hypothesis(r_sc.clone());
                            stack.push(MatFrame::FinishOr {
                                ctx,
                                p_or,
                                l_sc,
                                r_sc,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: r_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: right,
                                use_root_memo: false,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: l_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: left,
                                use_root_memo: false,
                            });
                        }
                        ClosedTree::SplitNegAnd {
                            neg_and_reason,
                            left_formula,
                            right_formula,
                            left,
                            right,
                            ..
                        } => {
                            let p_na = self.mat_reason(
                                &ctx,
                                extra_hyps,
                                pool,
                                conv_spent,
                                *neg_and_reason,
                                memo,
                            )?;
                            let l_sc = self.catalogue.formula_checked(*left_formula).clone();
                            let r_sc = self.catalogue.formula_checked(*right_formula).clone();
                            let nl_sc = felix_core::negate_scoped_core(&l_sc)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let nr_sc = felix_core::negate_scoped_core(&r_sc)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let l_ctx = ctx.extend_hypothesis(nl_sc.clone());
                            let r_ctx = ctx.extend_hypothesis(nr_sc.clone());
                            stack.push(MatFrame::FinishNegAnd {
                                ctx,
                                p_na,
                                l_sc,
                                r_sc,
                                nl_sc,
                                nr_sc,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: r_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: right,
                                use_root_memo: false,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: l_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: left,
                                use_root_memo: false,
                            });
                        }
                        ClosedTree::SplitImp {
                            imp_reason,
                            left_formula,
                            right_formula,
                            left,
                            right,
                            ..
                        } => {
                            let p_imp = self.mat_reason(
                                &ctx,
                                extra_hyps,
                                pool,
                                conv_spent,
                                *imp_reason,
                                memo,
                            )?;
                            let l_sc = self.catalogue.formula_checked(*left_formula).clone();
                            let r_sc = self.catalogue.formula_checked(*right_formula).clone();
                            let nl_sc = felix_core::negate_scoped_core(&l_sc)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let l_ctx = ctx.extend_hypothesis(nl_sc.clone());
                            let r_ctx = ctx.extend_hypothesis(r_sc.clone());
                            stack.push(MatFrame::FinishImp {
                                ctx,
                                p_imp,
                                l_sc,
                                r_sc,
                                nl_sc,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: r_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: right,
                                use_root_memo: false,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: l_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: left,
                                use_root_memo: false,
                            });
                        }
                        ClosedTree::SplitLem {
                            pivot,
                            pos_branch,
                            neg_branch,
                            ..
                        } => {
                            let p_sc = self.catalogue.formula_checked(*pivot).clone();
                            let np_sc = felix_core::negate_scoped_core(&p_sc)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let p_ctx = ctx.extend_hypothesis(p_sc.clone());
                            let n_ctx = ctx.extend_hypothesis(np_sc.clone());
                            stack.push(MatFrame::FinishLem { ctx, p_sc, np_sc });
                            stack.push(MatFrame::Visit {
                                ctx: n_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: neg_branch,
                                use_root_memo: false,
                            });
                            stack.push(MatFrame::Visit {
                                ctx: p_ctx,
                                extra_hyps: extra_hyps + 1,
                                tree: pos_branch,
                                use_root_memo: false,
                            });
                        }
                    }
                }
                MatFrame::FinishOr {
                    ctx,
                    p_or,
                    l_sc,
                    r_sc,
                } => {
                    let r_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let l_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let l_imp = implication_introduction_proof(l_sc, l_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let r_imp = implication_introduction_proof(r_sc, r_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pf = disjunction_elimination_proof(&ctx, p_or, l_imp, r_imp)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    results.push(pf);
                }
                MatFrame::FinishNegAnd {
                    ctx,
                    p_na,
                    l_sc,
                    r_sc,
                    nl_sc,
                    nr_sc,
                } => {
                    let r_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let l_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let nnl = negation_introduction_proof(&ctx, nl_sc, l_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pl = double_negation_elimination_proof(&ctx, l_sc, nnl)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let nnr = negation_introduction_proof(&ctx, nr_sc, r_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pr = double_negation_elimination_proof(&ctx, r_sc, nnr)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pand = conjunction_introduction_proof(pl, pr)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pf = negation_elimination_proof(&ctx, pand, p_na)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    results.push(pf);
                }
                MatFrame::FinishImp {
                    ctx,
                    p_imp,
                    l_sc,
                    r_sc,
                    nl_sc,
                } => {
                    let r_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let l_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let nnl = negation_introduction_proof(&ctx, nl_sc, l_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pl = double_negation_elimination_proof(&ctx, l_sc, nnl)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pb = implication_elimination_proof(p_imp, pl)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let r_imp = implication_introduction_proof(r_sc, r_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pf = implication_elimination_proof(r_imp, pb)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    results.push(pf);
                }
                MatFrame::FinishLem { ctx, p_sc, np_sc } => {
                    let n_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let p_bot = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let p_not = negation_introduction_proof(&ctx, p_sc, p_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let n_imp = implication_introduction_proof(np_sc, n_bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pf = implication_elimination_proof(n_imp, p_not)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    results.push(pf);
                }
            }
        }
        results.pop().ok_or(ObviousError::IntegrityFailure)
    }

    /// Materialize `root_rid` iteratively (post-order topological walk over the `ProofReason`
    /// DAG) so deep congruence chains (`s^2048(a) = s^2048(b)`) never overflow small thread stacks.
    fn mat_reason(
        &self,
        ctx: &ProofContext<GlobalId>,
        extra_hyps: usize,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        root_rid: ReasonId,
        memo: &mut HashMap<ReasonId, BuiltProof<GlobalId>>,
    ) -> Result<BuiltProof<GlobalId>, ObviousError> {
        if let Some(hit) = memo.get(&root_rid) {
            return Ok(hit.clone());
        }
        let mut stack: Vec<(ReasonId, bool)> = vec![(root_rid, false)];
        let mut queued: HashSet<ReasonId> = HashSet::new();
        let mut order: Vec<ReasonId> = Vec::new();
        while let Some((cur, expanded)) = stack.pop() {
            if memo.contains_key(&cur) {
                continue;
            }
            if expanded {
                order.push(cur);
                continue;
            }
            if !queued.insert(cur) {
                continue;
            }
            stack.push((cur, true));
            let push_child = |c: ReasonId, st: &mut Vec<(ReasonId, bool)>| {
                if !memo.contains_key(&c) {
                    st.push((c, false));
                }
            };
            match &self.reasons[cur.0 as usize] {
                ProofReason::Input(_)
                | ProofReason::NegGoal
                | ProofReason::BranchAssumption { .. }
                | ProofReason::TruthIntro
                | ProofReason::EqRefl(_) => {}
                ProofReason::AndLeft(a)
                | ProofReason::AndRight(a)
                | ProofReason::NotElim(a)
                | ProofReason::Dne(a)
                | ProofReason::NegOrElim { neg_or: a, .. }
                | ProofReason::NegImpElim { neg_imp: a, .. }
                | ProofReason::ForallInst { source: a, .. } => push_child(*a, &mut stack),
                ProofReason::AndIntro(a, b)
                | ProofReason::ImpMp(a, b)
                | ProofReason::OrUnitRight {
                    or_r: a, neg_l: b, ..
                }
                | ProofReason::OrUnitLeft {
                    or_r: a, neg_r: b, ..
                }
                | ProofReason::ImpMt {
                    imp_r: a,
                    neg_rhs: b,
                    ..
                }
                | ProofReason::NegAndUnitRight {
                    neg_and: a,
                    pos_l: b,
                    ..
                }
                | ProofReason::NegAndUnitLeft {
                    neg_and: a,
                    pos_r: b,
                    ..
                }
                | ProofReason::PropEqMp {
                    eq_r: a, arg_r: b, ..
                }
                | ProofReason::PropEqMt {
                    eq_r: a, neg_r: b, ..
                }
                | ProofReason::NegPropEqUnit {
                    neg_eq: a,
                    known_r: b,
                    ..
                } => {
                    push_child(*a, &mut stack);
                    push_child(*b, &mut stack);
                }
                ProofReason::Congruence { fn_path, arg_path } => {
                    for s in &fn_path.steps {
                        push_child(s.reason, &mut stack);
                    }
                    for s in &arg_path.steps {
                        push_child(s.reason, &mut stack);
                    }
                }
                ProofReason::EqTransport { src, path, .. } => {
                    push_child(*src, &mut stack);
                    for s in &path.steps {
                        push_child(s.reason, &mut stack);
                    }
                }
                ProofReason::EqPath(path) => {
                    for s in &path.steps {
                        push_child(s.reason, &mut stack);
                    }
                }
                ProofReason::RuleApp {
                    source, premises, ..
                } => {
                    push_child(*source, &mut stack);
                    for &p in premises {
                        push_child(p, &mut stack);
                    }
                }
            }
        }
        for rid in order {
            if !memo.contains_key(&rid) {
                let pf = self.mat_reason_leaf(ctx, extra_hyps, pool, conv_spent, rid, memo)?;
                memo.insert(rid, pf);
            }
        }
        memo.get(&root_rid)
            .cloned()
            .ok_or(ObviousError::IntegrityFailure)
    }

    /// Construct a single `ProofReason` whose child `ReasonId`s are already populated in `memo`.
    #[inline(never)]
    fn mat_reason_leaf(
        &self,
        ctx: &ProofContext<GlobalId>,
        extra_hyps: usize,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        rid: ReasonId,
        memo: &mut HashMap<ReasonId, BuiltProof<GlobalId>>,
    ) -> Result<BuiltProof<GlobalId>, ObviousError> {
        if let Some(hit) = memo.get(&rid) {
            return Ok(hit.clone());
        }
        let proof = match &self.reasons[rid.0 as usize] {
            ProofReason::Input(idx) => {
                let p = &self.inputs[*idx].proof;
                shift_built_proof_hyps(ctx, p, extra_hyps)?
            }
            ProofReason::NegGoal => {
                // `NegGoal` was pushed at `depth_from_root == 0`, so its nearest-first index is `extra_hyps - 1`.
                let h_ix = HypothesisIx(extra_hyps - 1);
                hypothesis_proof(ctx, h_ix).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::BranchAssumption { depth_from_root } => {
                let h_ix = HypothesisIx(extra_hyps - 1 - *depth_from_root);
                hypothesis_proof(ctx, h_ix).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::TruthIntro => {
                truth_introduction_proof(ctx).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::AndLeft(a) => {
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?;
                conjunction_left_proof(pa).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::AndRight(a) => {
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?;
                conjunction_right_proof(pa).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::AndIntro(a, b) => {
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?;
                let pb = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *b, memo)?;
                conjunction_introduction_proof(pa, pb)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NotElim(a) => {
                self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?
            }
            ProofReason::Dne(a) => {
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?;
                let inner_neg = felix_core::split_scoped_negation(pa.statement())
                    .ok_or(ObviousError::IntegrityFailure)?;
                let inner = felix_core::split_scoped_negation(&inner_neg)
                    .ok_or(ObviousError::IntegrityFailure)?;
                double_negation_elimination_proof(ctx, inner, pa)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NegOrElim {
                neg_or,
                formula_or,
                left,
            } => {
                let p_no = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_or, memo)?;
                let FormulaShape::Or(lf, rf) = self.catalogue.formula(*formula_or).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let r_sc = self.catalogue.formula_checked(rf).clone();
                let assume_sc = if *left { l_sc.clone() } else { r_sc.clone() };
                let c2 = ctx.extend_hypothesis(assume_sc.clone());
                let ha = hypothesis_proof(&c2, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let disj = if *left {
                    disjunction_left_proof(&c2, ha, r_sc)
                } else {
                    disjunction_right_proof(&c2, l_sc, ha)
                }
                .map_err(|_| ObviousError::IntegrityFailure)?;
                let p_no_w = shift_built_proof_hyps(&c2, &p_no, 1)?;
                let bot = negation_elimination_proof(&c2, disj, p_no_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                negation_introduction_proof(ctx, assume_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NegImpElim {
                neg_imp,
                formula_imp,
                left,
            } => {
                let p_ni = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_imp, memo)?;
                let FormulaShape::Imp(lf, rf) = self.catalogue.formula(*formula_imp).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let r_sc = self.catalogue.formula_checked(rf).clone();
                if *left {
                    // Assume `¬A`, build `A → B` via `falsum_elim`, contradict `¬(A → B)`, then DNE!
                    let nl_sc = felix_core::negate_scoped_core(&l_sc)
                        .ok_or(ObviousError::IntegrityFailure)?;
                    let c1 = ctx.extend_hypothesis(nl_sc.clone());
                    let c2 = c1.extend_hypothesis(l_sc.clone());
                    let h_a = hypothesis_proof(&c2, HypothesisIx(0))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let h_na = hypothesis_proof(&c2, HypothesisIx(1))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let bot2 = negation_elimination_proof(&c2, h_a, h_na)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let b_pf = falsum_elimination_proof(bot2, r_sc)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let imp_pf = implication_introduction_proof(l_sc.clone(), b_pf)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let p_ni_w = shift_built_proof_hyps(&c1, &p_ni, 1)?;
                    let bot1 = negation_elimination_proof(&c1, imp_pf, p_ni_w)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let nna = negation_introduction_proof(ctx, nl_sc, bot1)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    double_negation_elimination_proof(ctx, l_sc, nna)
                        .map_err(|_| ObviousError::IntegrityFailure)?
                } else {
                    // Assume `B`, build `A → B`, contradict `¬(A → B)` -> `¬B`!
                    let c1 = ctx.extend_hypothesis(r_sc.clone());
                    let c2 = c1.extend_hypothesis(l_sc.clone());
                    let h_b = hypothesis_proof(&c2, HypothesisIx(1))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let imp_pf = implication_introduction_proof(l_sc, h_b)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let p_ni_w = shift_built_proof_hyps(&c1, &p_ni, 1)?;
                    let bot1 = negation_elimination_proof(&c1, imp_pf, p_ni_w)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    negation_introduction_proof(ctx, r_sc, bot1)
                        .map_err(|_| ObviousError::IntegrityFailure)?
                }
            }
            ProofReason::OrUnitRight {
                or_r,
                neg_l,
                formula_or,
            } => {
                let p_or = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *or_r, memo)?;
                let p_nl = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_l, memo)?;
                let FormulaShape::Or(lf, rf) = self.catalogue.formula(*formula_or).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let r_sc = self.catalogue.formula_checked(rf).clone();
                let cl = ctx.extend_hypothesis(l_sc.clone());
                let hl = hypothesis_proof(&cl, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pnl_w = shift_built_proof_hyps(&cl, &p_nl, 1)?;
                let bot = negation_elimination_proof(&cl, hl, pnl_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let b_from_l = falsum_elimination_proof(bot, r_sc.clone())
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let imp_l = implication_introduction_proof(l_sc, b_from_l)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let cr = ctx.extend_hypothesis(r_sc.clone());
                let hr = hypothesis_proof(&cr, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let imp_r = implication_introduction_proof(r_sc, hr)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                disjunction_elimination_proof(ctx, p_or, imp_l, imp_r)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::OrUnitLeft {
                or_r,
                neg_r,
                formula_or,
            } => {
                let p_or = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *or_r, memo)?;
                let p_nr = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_r, memo)?;
                let FormulaShape::Or(lf, rf) = self.catalogue.formula(*formula_or).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let r_sc = self.catalogue.formula_checked(rf).clone();
                let cl = ctx.extend_hypothesis(l_sc.clone());
                let hl = hypothesis_proof(&cl, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let imp_l = implication_introduction_proof(l_sc.clone(), hl)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let cr = ctx.extend_hypothesis(r_sc.clone());
                let hr = hypothesis_proof(&cr, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pnr_w = shift_built_proof_hyps(&cr, &p_nr, 1)?;
                let bot = negation_elimination_proof(&cr, hr, pnr_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let a_from_r = falsum_elimination_proof(bot, l_sc)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let imp_r = implication_introduction_proof(r_sc, a_from_r)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                disjunction_elimination_proof(ctx, p_or, imp_l, imp_r)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::ImpMp(f, a) => {
                let pf = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *f, memo)?;
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *a, memo)?;
                implication_elimination_proof(pf, pa).map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::ImpMt {
                imp_r,
                neg_rhs,
                formula_imp,
            } => {
                let pi = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *imp_r, memo)?;
                let pnr = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_rhs, memo)?;
                let FormulaShape::Imp(lf, _) = self.catalogue.formula(*formula_imp).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let c2 = ctx.extend_hypothesis(l_sc.clone());
                let hl = hypothesis_proof(&c2, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pi_w = shift_built_proof_hyps(&c2, &pi, 1)?;
                let pnr_w = shift_built_proof_hyps(&c2, &pnr, 1)?;
                let pb = implication_elimination_proof(pi_w, hl)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let bot = negation_elimination_proof(&c2, pb, pnr_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                negation_introduction_proof(ctx, l_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NegAndUnitRight {
                neg_and,
                pos_l,
                formula_and,
            } => {
                let pna = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_and, memo)?;
                let pl = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *pos_l, memo)?;
                let FormulaShape::And(_, rf) = self.catalogue.formula(*formula_and).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let r_sc = self.catalogue.formula_checked(rf).clone();
                let c2 = ctx.extend_hypothesis(r_sc.clone());
                let hr = hypothesis_proof(&c2, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pl_w = shift_built_proof_hyps(&c2, &pl, 1)?;
                let pna_w = shift_built_proof_hyps(&c2, &pna, 1)?;
                let pand = conjunction_introduction_proof(pl_w, hr)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let bot = negation_elimination_proof(&c2, pand, pna_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                negation_introduction_proof(ctx, r_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NegAndUnitLeft {
                neg_and,
                pos_r,
                formula_and,
            } => {
                let pna = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_and, memo)?;
                let pr = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *pos_r, memo)?;
                let FormulaShape::And(lf, _) = self.catalogue.formula(*formula_and).shape else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let c2 = ctx.extend_hypothesis(l_sc.clone());
                let hl = hypothesis_proof(&c2, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pr_w = shift_built_proof_hyps(&c2, &pr, 1)?;
                let pna_w = shift_built_proof_hyps(&c2, &pna, 1)?;
                let pand = conjunction_introduction_proof(hl, pr_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let bot = negation_elimination_proof(&c2, pand, pna_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                negation_introduction_proof(ctx, l_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::PropEqMp {
                eq_r,
                arg_r,
                forward,
            } => {
                let peq = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *eq_r, memo)?;
                let pa = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *arg_r, memo)?;
                let oriented = if *forward {
                    peq
                } else {
                    super::conversion::eq_sym_metered(ctx, pool, conv_spent, peq)?
                };
                equality_modus_ponens_proof(oriented, pa)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::PropEqMt {
                eq_r,
                neg_r,
                forward,
                target,
            } => {
                let peq = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *eq_r, memo)?;
                let pneg = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_r, memo)?;
                let back_eq = if *forward {
                    super::conversion::eq_sym_metered(ctx, pool, conv_spent, peq)?
                } else {
                    peq
                };
                let t_sc = self.catalogue.formula_checked(*target).clone();
                let c2 = ctx.extend_hypothesis(t_sc.clone());
                let ht = hypothesis_proof(&c2, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let eq_w = shift_built_proof_hyps(&c2, &back_eq, 1)?;
                let neg_w = shift_built_proof_hyps(&c2, &pneg, 1)?;
                let psrc = equality_modus_ponens_proof(eq_w, ht)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let bot = negation_elimination_proof(&c2, psrc, neg_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                negation_introduction_proof(ctx, t_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::NegPropEqUnit {
                neg_eq,
                known_r,
                known_is_left,
                known_is_pos,
                formula_eq,
            } => {
                let pneq = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *neg_eq, memo)?;
                let pk = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *known_r, memo)?;
                let FormulaShape::Eq {
                    prop_pair: Some((lf, rf)),
                    ..
                } = self.catalogue.formula(*formula_eq).shape
                else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let l_sc = self.catalogue.formula_checked(lf).clone();
                let r_sc = self.catalogue.formula_checked(rf).clone();
                let other_sc = if *known_is_left {
                    r_sc.clone()
                } else {
                    l_sc.clone()
                };
                let assume_sc = if *known_is_pos {
                    other_sc.clone()
                } else {
                    felix_core::negate_scoped_core(&other_sc)
                        .ok_or(ObviousError::IntegrityFailure)?
                };
                let c1 = ctx.extend_hypothesis(assume_sc.clone());
                let h_other = hypothesis_proof(&c1, HypothesisIx(0))
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let pk_w = shift_built_proof_hyps(&c1, &pk, 1)?;
                let pneq_w = shift_built_proof_hyps(&c1, &pneq, 1)?;
                let (imp_lr, imp_rl) = if *known_is_pos {
                    let (pl, pr) = if *known_is_left {
                        (pk_w, h_other)
                    } else {
                        (h_other, pk_w)
                    };
                    let cl = c1.extend_hypothesis(l_sc.clone());
                    let ilr = implication_introduction_proof(
                        l_sc.clone(),
                        shift_built_proof_hyps(&cl, &pr, 1)?,
                    )
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                    let cr = c1.extend_hypothesis(r_sc.clone());
                    let irl = implication_introduction_proof(
                        r_sc.clone(),
                        shift_built_proof_hyps(&cr, &pl, 1)?,
                    )
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                    (ilr, irl)
                } else {
                    let (pnl, pnr) = if *known_is_left {
                        (pk_w, h_other)
                    } else {
                        (h_other, pk_w)
                    };
                    let cl = c1.extend_hypothesis(l_sc.clone());
                    let hl = hypothesis_proof(&cl, HypothesisIx(0))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let bot_l =
                        negation_elimination_proof(&cl, hl, shift_built_proof_hyps(&cl, &pnl, 1)?)
                            .map_err(|_| ObviousError::IntegrityFailure)?;
                    let ilr = implication_introduction_proof(
                        l_sc.clone(),
                        falsum_elimination_proof(bot_l, r_sc.clone())
                            .map_err(|_| ObviousError::IntegrityFailure)?,
                    )
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                    let cr = c1.extend_hypothesis(r_sc.clone());
                    let hr = hypothesis_proof(&cr, HypothesisIx(0))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let bot_r =
                        negation_elimination_proof(&cr, hr, shift_built_proof_hyps(&cr, &pnr, 1)?)
                            .map_err(|_| ObviousError::IntegrityFailure)?;
                    let irl = implication_introduction_proof(
                        r_sc.clone(),
                        falsum_elimination_proof(bot_r, l_sc.clone())
                            .map_err(|_| ObviousError::IntegrityFailure)?,
                    )
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                    (ilr, irl)
                };
                let pext = foundation_proof(&c1, FoundationAxiomTag::PropositionalExtensionality);
                let e1 = forall_elimination_proof(pext, l_sc)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let e2 = forall_elimination_proof(e1, r_sc)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let e3 = implication_elimination_proof(e2, imp_lr)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let eq_lr = implication_elimination_proof(e3, imp_rl)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let bot = negation_elimination_proof(&c1, eq_lr, pneq_w)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                let neg_res = negation_introduction_proof(ctx, assume_sc, bot)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                if *known_is_pos {
                    neg_res
                } else {
                    double_negation_elimination_proof(ctx, other_sc, neg_res)
                        .map_err(|_| ObviousError::IntegrityFailure)?
                }
            }
            ProofReason::Congruence { fn_path, arg_path } => {
                let pf = self.mat_path(ctx, extra_hyps, pool, conv_spent, fn_path, memo)?;
                let pa = self.mat_path(ctx, extra_hyps, pool, conv_spent, arg_path, memo)?;
                equality_congruence_application_proof(pf, pa)
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::EqTransport {
                src,
                path,
                positive,
                target,
            } => {
                let psrc = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *src, memo)?;
                let peq = self.mat_path(ctx, extra_hyps, pool, conv_spent, path, memo)?;
                if *positive {
                    equality_modus_ponens_proof(peq, psrc)
                        .map_err(|_| ObviousError::IntegrityFailure)?
                } else {
                    let back = super::conversion::eq_sym_metered(ctx, pool, conv_spent, peq)?;
                    let t_sc = self.catalogue.formula_checked(*target).clone();
                    let c2 = ctx.extend_hypothesis(t_sc.clone());
                    let ht = hypothesis_proof(&c2, HypothesisIx(0))
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                    let pa =
                        equality_modus_ponens_proof(shift_built_proof_hyps(&c2, &back, 1)?, ht)
                            .map_err(|_| ObviousError::IntegrityFailure)?;
                    let bot =
                        negation_elimination_proof(&c2, pa, shift_built_proof_hyps(&c2, &psrc, 1)?)
                            .map_err(|_| ObviousError::IntegrityFailure)?;
                    negation_introduction_proof(ctx, t_sc, bot)
                        .map_err(|_| ObviousError::IntegrityFailure)?
                }
            }
            ProofReason::EqRefl(tid) => {
                equality_reflexivity_proof(self.catalogue.term(*tid).checked.clone())
                    .map_err(|_| ObviousError::IntegrityFailure)?
            }
            ProofReason::EqPath(path) => {
                self.mat_path(ctx, extra_hyps, pool, conv_spent, path, memo)?
            }
            ProofReason::RuleApp {
                source,
                eliminations,
                subst,
                premises,
            } => {
                let mut cur = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *source, memo)?;
                for step in eliminations {
                    cur = match step {
                        EliminationStep::Instantiate(slot) => {
                            let arg = self.catalogue.term(subst[*slot]).checked.clone();
                            forall_elimination_proof(cur, arg)
                                .map_err(|_| ObviousError::IntegrityFailure)?
                        }
                        EliminationStep::ApplyPremise(pidx) => {
                            let pp = self.mat_reason(
                                ctx,
                                extra_hyps,
                                pool,
                                conv_spent,
                                premises[*pidx],
                                memo,
                            )?;
                            implication_elimination_proof(cur, pp)
                                .map_err(|_| ObviousError::IntegrityFailure)?
                        }
                        EliminationStep::ApplyPremiseDisj { premise_idx, left } => {
                            let pp = self.mat_reason(
                                ctx,
                                extra_hyps,
                                pool,
                                conv_spent,
                                premises[*premise_idx],
                                memo,
                            )?;
                            let (prem_sc, _) = felix_core::open_scoped_implication(cur.statement())
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let (dl, dr) = felix_core::split_scoped_disjunction(&prem_sc)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let disj_pf = if *left {
                                disjunction_left_proof(ctx, pp, dr)
                            } else {
                                disjunction_right_proof(ctx, dl, pp)
                            }
                            .map_err(|_| ObviousError::IntegrityFailure)?;
                            implication_elimination_proof(cur, disj_pf)
                                .map_err(|_| ObviousError::IntegrityFailure)?
                        }
                        EliminationStep::ConjLeft => conjunction_left_proof(cur)
                            .map_err(|_| ObviousError::IntegrityFailure)?,
                        EliminationStep::ConjRight => conjunction_right_proof(cur)
                            .map_err(|_| ObviousError::IntegrityFailure)?,
                        EliminationStep::IffApply {
                            forward,
                            premise_idx,
                        } => {
                            let pp = self.mat_reason(
                                ctx,
                                extra_hyps,
                                pool,
                                conv_spent,
                                premises[*premise_idx],
                                memo,
                            )?;
                            let oriented = if *forward {
                                cur
                            } else {
                                super::conversion::eq_sym_metered(ctx, pool, conv_spent, cur)?
                            };
                            equality_modus_ponens_proof(oriented, pp)
                                .map_err(|_| ObviousError::IntegrityFailure)?
                        }
                    };
                }
                cur
            }
            ProofReason::ForallInst { source, subst } => {
                let mut cur = self.mat_reason(ctx, extra_hyps, pool, conv_spent, *source, memo)?;
                for &tid in subst {
                    let arg = self.catalogue.term(tid).checked.clone();
                    cur = forall_elimination_proof(cur, arg)
                        .map_err(|_| ObviousError::IntegrityFailure)?;
                }
                cur
            }
        };
        memo.insert(rid, proof.clone());
        Ok(proof)
    }

    fn mat_path(
        &self,
        ctx: &ProofContext<GlobalId>,
        extra_hyps: usize,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        path: &EqualityPath<ReasonId>,
        memo: &mut HashMap<ReasonId, BuiltProof<GlobalId>>,
    ) -> Result<BuiltProof<GlobalId>, ObviousError> {
        if path.steps.is_empty() {
            return equality_reflexivity_proof(self.catalogue.term(path.source).checked.clone())
                .map_err(|_| ObviousError::IntegrityFailure);
        }
        let mut acc: Option<BuiltProof<GlobalId>> = None;
        for step in &path.steps {
            let pr = self.mat_reason(ctx, extra_hyps, pool, conv_spent, step.reason, memo)?;
            let oriented = match step.direction {
                EqualityDirection::Forward => pr,
                EqualityDirection::Reverse => {
                    super::conversion::eq_sym_metered(ctx, pool, conv_spent, pr)?
                }
            };
            acc = Some(match acc {
                None => oriented,
                Some(prev) => {
                    super::conversion::eq_trans_metered(ctx, pool, conv_spent, prev, oriented)?
                }
            });
        }
        acc.ok_or(ObviousError::IntegrityFailure)
    }
}

enum StepOutcome {
    Closed(BranchClosure, bool),
    Continue,
    Split(Box<BranchState>, Box<BranchState>),
    Saturated,
}

/// Weaken a `BuiltProof` built in a context with `k` fewer local hypotheses into `ext_ctx`
/// using only sealed `felix-kernel` combinators (`implication_introduction` / `elimination`
/// over the freshly pushed hypotheses? No — `felix-kernel::BuiltProof` exposes `shift_hypotheses`
/// or `replay`! Check `crate::kernel_helpers` / `BuiltProof::weaken_hypothesis`!).
/// Note: in `felix-kernel`, `hypothesis_proof` uses `HypothesisIx(0)` = **newest** pushed hyp;
/// `implication_introduction_proof(H, p)` drops `HypothesisIx(0)`!
/// Therefore we lift `p` strictly via `felix_kernel::weaken_hypothesis_proof` if available,
/// or re-derive via `p.weaken_under(ext_ctx, extra_hyps)` — helper below!
fn shift_built_proof_hyps(
    ext_ctx: &ProofContext<GlobalId>,
    proof: &BuiltProof<GlobalId>,
    extra_hyps: usize,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    if extra_hyps == 0 {
        return Ok(proof.clone());
    }
    if extra_hyps > ext_ctx.hypotheses().len() {
        return Err(ObviousError::IntegrityFailure);
    }
    Ok(proof.weaken_hypotheses(extra_hyps))
}
