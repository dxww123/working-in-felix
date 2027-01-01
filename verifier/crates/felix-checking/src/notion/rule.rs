//! 7-family notion rule classification, telescope compilation, and parameter-determination
//! validation (`Felix.Checking.Notion.Rule`, `Registration.hs`).

use std::collections::BTreeSet;
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType, FrozenCheckedCore};

use crate::identity::GlobalId;

use super::formula_index::{
    collect_outer_binder_slots, is_atomic_notion_formula, member_parts, notion_head_of,
    ordered_pair_parts, residual_shape_of, rich_head_of, split_conclusion_branches,
    ConjunctionPath, NotionHeadKey, ResidualShape, RichHeadKey,
};

/// The 7 normalized notion registration families (`registrationFamily` 0..=6).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum NotionRegistrationFamily {
    NotionView = 0,
    NullaryProvider = 1,
    ProviderResult = 2,
    BackwardNotion = 3,
    FiniteEvidence = 4,
    GraphDomain = 5,
    WholeConclusion = 6,
}

/// Provenance of a registered notion rule (`Notion/Registration.hs:80-83, 110-113`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum RuleOrigin {
    /// Forward view generated from `CheckedDefinitionProjection` or `StructurePredicateComponent`.
    Definition,
    /// User `classification` theorem, constructor intro law, or realization rule.
    Classification,
}

/// One elimination step along a rule's interleaved `∀` / `→` telescope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TelescopeStep {
    Forall {
        slot: usize,
        ty: CoreType,
    },
    /// Implication premise indexed under the FULL `binder_types` scope (shifted up by
    /// the number of `Forall` binders occurring *after* this premise in the telescope!).
    Imp {
        premise_idx: usize,
        /// Number of `Forall` binders already opened when this `Imp` appears in the theorem.
        depth_at_step: usize,
        /// Premise term shifted into the final `forall_count`-binder scope.
        premise_in_full_scope: CanonicalTerm<GlobalId>,
    },
}

/// One flattened premise leaf (splitting conjunctive `Imp` antecedents) for backward matching.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledPremise {
    pub formula: CanonicalTerm<GlobalId>,
    pub head: Option<RichHeadKey>,
    pub shape: ResidualShape,
    pub free_slots: BTreeSet<usize>,
}

/// One projected conclusion branch of a compiled rule.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledBranch {
    pub conj_path: ConjunctionPath,
    pub conclusion: CanonicalTerm<GlobalId>,
    pub head: Option<RichHeadKey>,
    pub shape: ResidualShape,
    pub free_slots: BTreeSet<usize>,
    /// True when the branch matches a provider term `f(t1..tk)` directly (higher priority).
    pub has_provider_term: bool,
    /// True iff every `Forall` slot `0..forall_count` appears in `conclusion` itself.
    pub head_determines_all: bool,
}

/// Pre-compiled telescope and branch metadata shared behind `Arc` (cheap rule cloning).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledRuleData {
    pub binder_types: Vec<CoreType>,
    pub steps: Vec<TelescopeStep>,
    /// Full-scope unsplit `Imp` antecedents in theorem order (used when assembling proof steps).
    pub raw_premises: Vec<CanonicalTerm<GlobalId>>,
    /// Flattened conjunctive premise leaves for determining unbound variables.
    pub premise_leaves: Vec<CompiledPremise>,
    /// Union of binder slots occurring free in any premise.
    pub premise_slots: BTreeSet<usize>,
    /// Conclusion branches after preserving exact structure shapes & splitting `And`.
    pub branches: Vec<CompiledBranch>,
    /// True if this is a `GraphDomain` rule `(l, r) ∈ g → l ∈ prov(g)`.
    pub is_graph_domain: bool,
    /// True if this is a 1-premise forward rule whose premise determines all binder slots.
    pub is_single_premise_forward: bool,
}

/// A registered formation rule in `NotionRegistry`.
#[derive(Clone, Debug)]
pub struct FormationRule {
    pub owner: u32,
    pub family: NotionRegistrationFamily,
    pub conclusion_head: Option<NotionHeadKey>,
    pub theorem_name: String,
    pub statement: FrozenCheckedCore<GlobalId>,
    pub forall_count: usize,
    pub premise_count: usize,
    pub(crate) origin: RuleOrigin,
    pub(crate) compiled: Option<Arc<CompiledRuleData>>,
    /// Cached hash of `(owner, theorem_name, statement.term())` so `NotionRegistry::merge_from`
    /// never re-hashes full `CanonicalTerm` ASTs across importing modules (`R16-G7-P1-4`).
    pub(crate) key_hash: Option<u64>,
}

impl PartialEq for FormationRule {
    fn eq(&self, other: &Self) -> bool {
        self.owner == other.owner
            && self.family == other.family
            && self.conclusion_head == other.conclusion_head
            && self.theorem_name == other.theorem_name
            && self.statement == other.statement
            && self.forall_count == other.forall_count
            && self.premise_count == other.premise_count
            && self.origin == other.origin
    }
}

impl Eq for FormationRule {}

impl FormationRule {
    /// Ensure compiled telescope metadata is populated.
    pub(crate) fn ensure_compiled(&mut self) -> &Arc<CompiledRuleData> {
        if self.compiled.is_none() {
            self.compiled = Some(Arc::new(compile_rule_data(self.statement.term())));
        }
        self.compiled.as_ref().expect("just compiled")
    }

    /// Borrow compiled telescope metadata (computing lazily only if constructed directly).
    pub(crate) fn compiled_data(&self) -> Arc<CompiledRuleData> {
        if let Some(ref c) = self.compiled {
            Arc::clone(c)
        } else {
            Arc::new(compile_rule_data(self.statement.term()))
        }
    }
}

/// Validation failure when checking a `classification` block (`Notion/Join.hs`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClassificationValidationError {
    UndeterminedAtomicVariable(usize),
    WholeConclusionUndetermined,
    EmptyConclusion,
}

impl std::fmt::Display for ClassificationValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UndeterminedAtomicVariable(slot) => {
                write!(
                    f,
                    "classification parameter #{slot} is not determined by premises or conclusion branch"
                )
            }
            Self::WholeConclusionUndetermined => {
                write!(
                    f,
                    "classification whole conclusion leaves a theorem parameter undetermined"
                )
            }
            Self::EmptyConclusion => write!(f, "classification has no conclusion branches"),
        }
    }
}

/// Peel interleaved `∀` / `→` telescope from `term` and compile all branch & premise indices.
pub fn compile_rule_data(term: &CanonicalTerm<GlobalId>) -> CompiledRuleData {
    let mut binder_types: Vec<CoreType> = Vec::new();
    let mut raw_steps: Vec<Result<CoreType, (usize, CanonicalTerm<GlobalId>)>> = Vec::new();
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(ty @ CoreType::Set, body) => {
                binder_types.push(ty.clone());
                raw_steps.push(Ok(ty.clone()));
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(prem, rhs) => {
                raw_steps.push(Err((binder_types.len(), prem.as_ref().clone())));
                cur = rhs.as_ref();
            }
            _ => break,
        }
    }
    let total_foralls = binder_types.len();
    let mut steps = Vec::with_capacity(raw_steps.len());
    let mut raw_premises = Vec::new();
    let mut premise_leaves = Vec::new();
    let mut premise_slots = BTreeSet::new();
    let mut slot_counter = 0usize;
    for step in raw_steps {
        match step {
            Ok(ty) => {
                steps.push(TelescopeStep::Forall {
                    slot: slot_counter,
                    ty,
                });
                slot_counter += 1;
            }
            Err((depth_at_step, prem)) => {
                let trailing = total_foralls - depth_at_step;
                let shifted = if trailing == 0 {
                    prem
                } else {
                    felix_core::shift_canonical(trailing, 0, &prem)
                };
                let p_idx = raw_premises.len();
                raw_premises.push(shifted.clone());
                for (_, leaf) in split_conclusion_branches(&shifted) {
                    let mut slots = BTreeSet::new();
                    collect_outer_binder_slots(&leaf, total_foralls, &mut slots);
                    premise_slots.extend(slots.iter().copied());
                    premise_leaves.push(CompiledPremise {
                        head: rich_head_of(&leaf),
                        shape: residual_shape_of(&leaf),
                        formula: leaf,
                        free_slots: slots,
                    });
                }
                steps.push(TelescopeStep::Imp {
                    premise_idx: p_idx,
                    depth_at_step,
                    premise_in_full_scope: shifted,
                });
            }
        }
    }

    let raw_branches = split_conclusion_branches(cur);
    let mut branches = Vec::with_capacity(raw_branches.len());
    for (conj_path, conclusion) in raw_branches {
        let mut free_slots = BTreeSet::new();
        collect_outer_binder_slots(&conclusion, total_foralls, &mut free_slots);
        let head = rich_head_of(&conclusion);
        let shape = residual_shape_of(&conclusion);
        let has_provider_term = conclusion_has_provider_arg(&conclusion);
        let head_determines_all = free_slots.len() == total_foralls;
        branches.push(CompiledBranch {
            conj_path,
            conclusion,
            head,
            shape,
            free_slots,
            has_provider_term,
            head_determines_all,
        });
    }

    let is_graph_domain = total_foralls == 3
        && raw_premises.len() == 1
        && branches.len() == 1
        && matches_graph_domain_shape(&raw_premises[0], &branches[0].conclusion);

    let is_single_premise_forward = raw_premises.len() == 1
        && total_foralls > 0
        && premise_leaves.len() == 1
        && premise_leaves[0].free_slots.len() == total_foralls
        && premise_leaves[0].head.is_some();

    CompiledRuleData {
        binder_types,
        steps,
        raw_premises,
        premise_leaves,
        premise_slots,
        branches,
        is_graph_domain,
        is_single_premise_forward,
    }
}

fn conclusion_has_provider_arg(conclusion: &CanonicalTerm<GlobalId>) -> bool {
    let target = match conclusion {
        CanonicalTerm::Not(inner) => inner.as_ref(),
        other => other,
    };
    if let Some((elem, set_t)) = member_parts(target) {
        return is_compound_provider(elem) || is_compound_provider(set_t);
    }
    let (_, args) = target.application_spine();
    args.iter().any(|a| is_compound_provider(a))
}

fn is_compound_provider(term: &CanonicalTerm<GlobalId>) -> bool {
    match term {
        CanonicalTerm::Global(_) => true,
        CanonicalTerm::App(_, _) => matches!(
            term.application_spine().0,
            CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(
                    CoreIntrinsicTag::Empty
                        | CoreIntrinsicTag::PairSet
                        | CoreIntrinsicTag::FamilyUnion
                        | CoreIntrinsicTag::PowerSet
                        | CoreIntrinsicTag::OrderedPair
                        | CoreIntrinsicTag::FirstProjection
                        | CoreIntrinsicTag::SecondProjection
                        | CoreIntrinsicTag::UnivOf
                )
        ),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty) => true,
        _ => false,
    }
}

fn matches_graph_domain_shape(
    premise: &CanonicalTerm<GlobalId>,
    conclusion: &CanonicalTerm<GlobalId>,
) -> bool {
    let Some((pair_t, g_prem)) = member_parts(premise) else {
        return false;
    };
    let Some((l_prem, r_prem)) = ordered_pair_parts(pair_t) else {
        return false;
    };
    let (CanonicalTerm::Bound(li), CanonicalTerm::Bound(ri), CanonicalTerm::Bound(gi)) =
        (l_prem, r_prem, g_prem)
    else {
        return false;
    };
    if li == ri || li == gi || ri == gi {
        return false;
    }
    let Some((l_concl, dom_g)) = member_parts(conclusion) else {
        return false;
    };
    if l_concl != l_prem {
        return false;
    }
    matches!(
        dom_g,
        CanonicalTerm::App(prov, arg)
            if matches!(prov.as_ref(), CanonicalTerm::Global(_)) && arg.as_ref() == g_prem
    )
}

fn is_finite_evidence_shape(data: &CompiledRuleData) -> bool {
    data.branches.len() == 1
        && data.branches[0].head.is_some()
        && data.branches[0]
            .conclusion
            .application_spine()
            .1
            .iter()
            .any(|a| {
                matches!(
                    a.application_spine().0,
                    CanonicalTerm::Intrinsic(
                        CoreIntrinsicTag::Empty
                            | CoreIntrinsicTag::PairSet
                            | CoreIntrinsicTag::FamilyUnion
                    )
                )
            })
}

/// Classify a rule into one of the 7 Haskell `NotionRegistrationFamily` variants.
pub fn classify_family(
    data: &CompiledRuleData,
    origin: RuleOrigin,
) -> (NotionRegistrationFamily, Option<NotionHeadKey>) {
    let conclusion_head = if data.branches.len() == 1 {
        notion_head_of(&data.branches[0].conclusion)
    } else {
        None
    };
    let all_atomic = !data.branches.is_empty() && data.branches.iter().all(|b| b.head.is_some());
    let family = if data.is_graph_domain {
        NotionRegistrationFamily::GraphDomain
    } else if !all_atomic {
        if origin == RuleOrigin::Definition && data.is_single_premise_forward {
            NotionRegistrationFamily::NotionView
        } else {
            NotionRegistrationFamily::WholeConclusion
        }
    } else if data.binder_types.is_empty() && data.raw_premises.is_empty() {
        NotionRegistrationFamily::NullaryProvider
    } else if origin == RuleOrigin::Definition && data.raw_premises.len() == 1 {
        NotionRegistrationFamily::NotionView
    } else if is_finite_evidence_shape(data) {
        NotionRegistrationFamily::FiniteEvidence
    } else if data.branches.len() == 1 && data.branches[0].has_provider_term {
        NotionRegistrationFamily::ProviderResult
    } else if data.raw_premises.len() == 1 {
        NotionRegistrationFamily::NotionView
    } else {
        NotionRegistrationFamily::BackwardNotion
    };
    (family, conclusion_head)
}

/// Validate a `ClaimKind::Classification` declaration per Haskell `Notion/Rule.hs:446-452`
/// (`JoinWholeConclusionUndetermined` / `JoinUndeterminedVariable`):
/// - Accepts both atomic notion conclusions AND whole conclusions (such as `∅ = ∅`,
///   `∀x. x = x`, `x ∈ A → x = x`, `∅ = ∅ → (∅ = ∅ ∨ ∅ ≠ ∅)` in `notion-whole-classification.tex`).
/// - Rejects any theorem whose branch leaves an outer `Set` (or leading) universal parameter
///   undetermined by the union of premises and that branch's conclusion (such as
///   `notion-classification-bundle-undetermined.tex`: `Let X, Y. f(X) is base ∧ f(Y) is base`).
pub fn validate_classification_rule(
    term: &CanonicalTerm<GlobalId>,
) -> Result<(), ClassificationValidationError> {
    validate_classification_rule_with_header(term, None)
}

/// Header-aware classification validator (`Proof.hs:3143-3178`, `Rule.hs:430-452`,
/// `Semantic.hs:1335-1340`, `R15-G6-P2-2`):
/// - When `header_limits = Some((max_foralls, max_guards))`, stops peeling at the
///   declaration header boundary instead of peeling conclusion quantifiers/implications.
/// - Collects premise-determined parameter slots only from atomic & `goalPositive`
///   premise leaves (ignoring non-positive residuals).
/// - Filters out tautological conclusion branches identical to a premise leaf.
pub fn validate_classification_rule_with_header(
    term: &CanonicalTerm<GlobalId>,
    header_limits: Option<(usize, usize)>,
) -> Result<(), ClassificationValidationError> {
    let (max_foralls, max_guards) = header_limits.unwrap_or((usize::MAX, usize::MAX));
    // Only peel leading `Forall(Set)` / `Imp` steps — a non-`Set` `Forall` stays as a
    // `WholeLeaf` (matching Haskell `Notion/Registration.hs:90-96`).
    let mut set_arity = 0usize;
    let mut raw_prems: Vec<(usize, &CanonicalTerm<GlobalId>)> = Vec::new();
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, body) if set_arity < max_foralls => {
                set_arity += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(prem, rhs) if raw_prems.len() < max_guards => {
                raw_prems.push((set_arity, prem.as_ref()));
                cur = rhs.as_ref();
            }
            _ => break,
        }
    }
    let mut prem_slots = BTreeSet::new();
    let mut prem_leaves: Vec<(usize, CanonicalTerm<GlobalId>)> = Vec::new();
    for (depth_at_step, prem) in raw_prems {
        for (_, leaf) in split_conclusion_branches(prem) {
            if is_atomic_notion_formula(&leaf) || super::formula_index::is_goal_positive(&leaf) {
                let mut local_slots = BTreeSet::new();
                collect_outer_binder_slots(&leaf, depth_at_step, &mut local_slots);
                // `collect_outer_binder_slots` produces outer-first slot numbers `0..depth_at_step`,
                // which remain invariant when additional trailing `Forall` binders follow.
                prem_slots.extend(local_slots);
            }
            prem_leaves.push((depth_at_step, leaf));
        }
    }
    let branches = split_conclusion_branches(cur);
    if branches.is_empty() {
        return Err(ClassificationValidationError::EmptyConclusion);
    }
    for (_, branch) in &branches {
        // Filter tautological conclusion branches that duplicate a premise leaf.
        let is_tautology = prem_leaves.iter().any(|(d, pleaf)| {
            let mut w = usize::MAX;
            crate::obvious::template::terms_equal_shifted_charged(
                pleaf,
                set_arity.saturating_sub(*d),
                branch,
                &mut w,
                crate::obvious::ObviousLimit::FocusedWorkLimit,
            )
            .unwrap_or(false)
        });
        if is_tautology {
            continue;
        }
        let mut determined = prem_slots.clone();
        collect_outer_binder_slots(branch, set_arity, &mut determined);
        if determined.len() != set_arity {
            if is_atomic_notion_formula(branch) {
                let missing = (0..set_arity)
                    .find(|s| !determined.contains(s))
                    .unwrap_or(0);
                return Err(ClassificationValidationError::UndeterminedAtomicVariable(
                    missing,
                ));
            }
            return Err(ClassificationValidationError::WholeConclusionUndetermined);
        }
    }
    Ok(())
}

/// Returns `true` iff every conclusion conjunct is an atomic notion formula
/// (global predicate, set membership, exact structure shape, or negation thereof).
/// Used for result-phrase declarations and callers checking strict atomic notion shape.
pub fn is_supported_notion_conclusion(term: &CanonicalTerm<GlobalId>) -> bool {
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(_, body) => cur = body.as_ref(),
            CanonicalTerm::Imp(_, rhs) => cur = rhs.as_ref(),
            _ => break,
        }
    }
    let branches = split_conclusion_branches(cur);
    !branches.is_empty() && branches.iter().all(|(_, b)| is_atomic_notion_formula(b))
}

/// Returns `true` iff a `ClaimKind::Classification` declaration passes Haskell's
/// `compileRuleFromPrefixWithInputs` parameter-determination check (`Notion/Rule.hs:446-452`).
pub fn is_supported_classification_conclusion(term: &CanonicalTerm<GlobalId>) -> bool {
    validate_classification_rule(term).is_ok()
}
