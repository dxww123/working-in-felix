//! Discriminator-indexed `NotionRegistry` catalog, priority tiers, and definition-edge
//! acyclicity detection (`Felix.Checking.Notion.Catalog`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use felix_core::{CanonicalTerm, FrozenCheckedCore};

use crate::identity::{is_owner_visible, GlobalId, ModuleMask};

use super::formula_index::{NotionHeadKey, ResidualShape, RichHeadKey};
use super::rule::{
    classify_family, compile_rule_data, FormationRule, NotionRegistrationFamily, RuleOrigin,
};

/// A reference to a specific compiled conclusion branch `(rule_idx, branch_idx)` inside `NotionRegistry`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct BranchRef {
    pub rule_idx: usize,
    pub branch_idx: usize,
    pub priority: u8,
}

/// Ordered candidate priority tiers (lower = attempted first).
pub fn branch_priority(
    family: NotionRegistrationFamily,
    has_provider: bool,
    head_determines_all: bool,
    prem_count: usize,
) -> u8 {
    match family {
        NotionRegistrationFamily::NullaryProvider => 0,
        NotionRegistrationFamily::NotionView if head_determines_all => 1,
        NotionRegistrationFamily::ProviderResult if prem_count == 0 => 1,
        NotionRegistrationFamily::ProviderResult if head_determines_all => 2,
        NotionRegistrationFamily::FiniteEvidence if head_determines_all => 2,
        NotionRegistrationFamily::GraphDomain => 3,
        NotionRegistrationFamily::ProviderResult => 3,
        NotionRegistrationFamily::BackwardNotion if has_provider && head_determines_all => 3,
        NotionRegistrationFamily::BackwardNotion if head_determines_all => 4,
        NotionRegistrationFamily::NotionView => 4,
        NotionRegistrationFamily::FiniteEvidence => 4,
        NotionRegistrationFamily::BackwardNotion => 5,
        NotionRegistrationFamily::WholeConclusion => 6,
    }
}

/// O(1)-append priority-tiered branch bucket (`R16-G7-P1-4`): `branch_priority`
/// produces strictly `0..=6`, eliminating O(B²) `Vec::insert` shifts during `merge_from`.
#[derive(Clone, Debug, Default)]
pub(crate) struct PriorityBuckets {
    tiers: [Vec<BranchRef>; 7],
}

impl PriorityBuckets {
    #[inline]
    pub(crate) fn push(&mut self, bref: BranchRef) {
        self.tiers[(bref.priority as usize).min(6)].push(bref);
    }

    #[inline]
    pub(crate) fn iter(&self) -> impl Iterator<Item = BranchRef> + '_ {
        self.tiers.iter().flat_map(|v| v.iter().copied())
    }
}

/// O(1)-append 1-premise forward rule bucket keeping `Definition` projections ahead of
/// `Classification` rules without `Vec::insert` shifts (`R16-G7-P1-4`).
#[derive(Clone, Debug, Default)]
pub(crate) struct ForwardBucket {
    pub(crate) defs: Vec<usize>,
    pub(crate) cls: Vec<usize>,
}

impl ForwardBucket {
    #[inline]
    pub(crate) fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.defs.iter().copied().chain(self.cls.iter().copied())
    }
}

#[derive(Clone, Debug, Default)]
pub struct NotionRegistry {
    /// Ordered primary registration log; all search maps are derived compact index tables.
    pub(crate) rules: Vec<FormationRule>,
    /// Zero-clone deduplication hash index `hash(owner, theorem_name, statement.term()) -> [rule_idx]`
    /// so `merge_from` probes without cloning `String` or `CanonicalTerm` (`R14-G7-P1-3`).
    pub(crate) rule_key_buckets: HashMap<u64, Vec<usize>>,
    /// Fast discriminator indices storing compact `BranchRef` handles in O(1)-append priority tiers.
    pub(crate) branches_by_rich_head: BTreeMap<RichHeadKey, PriorityBuckets>,
    pub(crate) whole_branches_by_shape: BTreeMap<ResidualShape, PriorityBuckets>,
    /// 1-premise forward rules indexed by their premise `RichHeadKey` (`Definition` projections first).
    pub(crate) forward_by_prem_head: BTreeMap<RichHeadKey, ForwardBucket>,
    /// `GraphDomain` rule indices (`(l, r) ∈ g → l ∈ prov(g)`).
    pub(crate) graph_domain_rules: Vec<usize>,
    /// Positive atomic branches whose distinguished subject term is headed by a rigid
    /// provider global `p` (mirrors Haskell `Notion.ProviderResult` term-triggered lookup).
    pub(crate) provider_branches_by_head: BTreeMap<GlobalId, PriorityBuckets>,
    /// Directed dependency edges `(prem_global -> concl_global)` for `RuleOrigin::Definition` views.
    pub(crate) definition_edges: BTreeMap<GlobalId, BTreeSet<GlobalId>>,
    /// Dedicated fast-path handle for kernel-replayed `subseteq_elim` (`∀A, B, x. A ⊆ B → x ∈ A → x ∈ B`).
    pub(crate) subseteq_elim: Vec<(u32, GlobalId, FrozenCheckedCore<GlobalId>)>,
    pub(crate) current_module: u32,
    pub(crate) visible_modules: Option<Arc<ModuleMask>>,
}

impl NotionRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_current_module(&mut self, module_id: u32) {
        self.current_module = module_id;
    }

    pub fn set_module_visibility(&mut self, module_id: u32, mask: Option<Arc<ModuleMask>>) {
        self.current_module = module_id;
        self.visible_modules = mask;
    }

    #[inline]
    pub fn is_rule_visible(&self, rule: &FormationRule) -> bool {
        is_owner_visible(self.visible_modules.as_deref(), rule.owner)
    }

    pub(crate) fn visible_subseteq_elim(&self) -> Option<(GlobalId, &FrozenCheckedCore<GlobalId>)> {
        let mask = self.visible_modules.as_deref();
        self.subseteq_elim
            .iter()
            .rev()
            .find(|(owner, _, _)| is_owner_visible(mask, *owner))
            .map(|(_, gid, fact)| (*gid, fact))
    }

    pub(crate) fn clone_owned_by(&self, owner: u32) -> Self {
        let mut selected = Self::new();
        for rule in self.rules.iter().filter(|rule| rule.owner == owner) {
            selected.register_rule(rule.clone());
        }
        selected.subseteq_elim = self
            .subseteq_elim
            .iter()
            .filter(|(o, _, _)| *o == owner)
            .cloned()
            .collect();
        selected.current_module = owner;
        selected.visible_modules = None;
        selected
    }

    fn hash_rule_key(rule: &FormationRule) -> u64 {
        if let Some(h) = rule.key_hash {
            return h;
        }
        let mut h = DefaultHasher::new();
        rule.owner.hash(&mut h);
        rule.theorem_name.hash(&mut h);
        rule.statement.term().hash(&mut h);
        h.finish()
    }

    fn contains_rule_key(&self, hash: u64, rule: &FormationRule) -> bool {
        self.rule_key_buckets.get(&hash).is_some_and(|bucket| {
            bucket.iter().any(|&idx| {
                let existing = &self.rules[idx];
                existing.owner == rule.owner
                    && existing.theorem_name == rule.theorem_name
                    && existing.statement.term() == rule.statement.term()
            })
        })
    }

    pub(crate) fn merge_from(&mut self, other: &Self) {
        for rule in &other.rules {
            let h = Self::hash_rule_key(rule);
            if !self.contains_rule_key(h, rule) {
                self.register_rule_with_hash(rule.clone(), h);
            }
        }
        for entry in &other.subseteq_elim {
            if !self.subseteq_elim.contains(entry) {
                self.subseteq_elim.push(entry.clone());
            }
        }
    }

    pub fn register_subseteq_elim(
        &mut self,
        sub_id: GlobalId,
        elim_fact: FrozenCheckedCore<GlobalId>,
    ) {
        let owner = self.current_module;
        self.subseteq_elim.push((owner, sub_id, elim_fact.clone()));
        self.classify_and_register("subseteq_elim".to_string(), elim_fact);
    }

    pub fn register_rule(&mut self, rule: FormationRule) {
        let h = Self::hash_rule_key(&rule);
        self.register_rule_with_hash(rule, h);
    }

    fn register_rule_with_hash(&mut self, mut rule: FormationRule, key_hash: u64) {
        rule.key_hash = Some(key_hash);
        let compiled = Arc::clone(rule.ensure_compiled());
        let rule_idx = self.rules.len();
        self.rule_key_buckets
            .entry(key_hash)
            .or_default()
            .push(rule_idx);

        // Index 1-premise forward rules by premise `RichHeadKey` (O(1) append, `R16-G7-P1-4`).
        if compiled.is_single_premise_forward {
            if let Some(prem_head) = compiled.premise_leaves[0].head {
                let bucket = self.forward_by_prem_head.entry(prem_head).or_default();
                if rule.origin == RuleOrigin::Definition {
                    bucket.defs.push(rule_idx);
                } else {
                    bucket.cls.push(rule_idx);
                }
                if rule.origin == RuleOrigin::Definition {
                    if let RichHeadKey::PosGlobal(pg) = prem_head {
                        for b in &compiled.branches {
                            if let Some(RichHeadKey::PosGlobal(cg)) = b.head {
                                if cg != pg {
                                    self.definition_edges.entry(pg).or_default().insert(cg);
                                }
                            }
                        }
                    }
                }
            }
        }
        if compiled.is_graph_domain {
            self.graph_domain_rules.push(rule_idx);
        }

        for (branch_idx, branch) in compiled.branches.iter().enumerate() {
            let prio = branch_priority(
                rule.family,
                branch.has_provider_term,
                branch.head_determines_all,
                compiled.raw_premises.len(),
            );
            let bref = BranchRef {
                rule_idx,
                branch_idx,
                priority: prio,
            };
            if let Some(rhead) = branch.head {
                self.branches_by_rich_head
                    .entry(rhead)
                    .or_default()
                    .push(bref);
                if let Some(prov_gid) = provider_subject_head(&branch.conclusion) {
                    self.provider_branches_by_head
                        .entry(prov_gid)
                        .or_default()
                        .push(bref);
                }
            } else {
                self.whole_branches_by_shape
                    .entry(branch.shape)
                    .or_default()
                    .push(bref);
            }
        }
        self.rules.push(rule);
    }

    fn classify_and_register_with_origin(
        &mut self,
        theorem_name: impl Into<String>,
        statement: FrozenCheckedCore<GlobalId>,
        origin: RuleOrigin,
    ) {
        let compiled = Arc::new(compile_rule_data(statement.term()));
        let (family, conclusion_head) = classify_family(&compiled, origin);
        let forall_count = compiled.binder_types.len();
        let premise_count = compiled.raw_premises.len();
        let owner = self.current_module;
        self.register_rule(FormationRule {
            owner,
            family,
            conclusion_head,
            theorem_name: theorem_name.into(),
            statement,
            forall_count,
            premise_count,
            origin,
            compiled: Some(compiled),
            key_hash: None,
        });
    }

    /// Inspect a closed theorem (including interleaved `∀` / `→` spines), classify its
    /// registration family, and register it as a `Classification` rule.
    pub fn classify_and_register(
        &mut self,
        theorem_name: impl Into<String>,
        statement: FrozenCheckedCore<GlobalId>,
    ) {
        self.classify_and_register_with_origin(theorem_name, statement, RuleOrigin::Classification);
    }

    /// Register a forward canonical definition view (`CheckedDefinitionProjection` or
    /// `StructurePredicateComponent`, Haskell `Notion/Registration.hs:110-113`).
    pub fn classify_and_register_definition(
        &mut self,
        theorem_name: impl Into<String>,
        statement: FrozenCheckedCore<GlobalId>,
    ) {
        self.classify_and_register_with_origin(theorem_name, statement, RuleOrigin::Definition);
    }

    /// Iterative 3-color DFS check for cycles in `RuleOrigin::Definition` projection edges.
    pub fn has_cyclic_definition_dependency(&self) -> bool {
        let mut color: BTreeMap<GlobalId, u8> = BTreeMap::new(); // 1=gray, 2=black
        for &start in self.definition_edges.keys() {
            if color.contains_key(&start) {
                continue;
            }
            let mut stack: Vec<(GlobalId, bool)> = vec![(start, false)];
            while let Some((node, exiting)) = stack.pop() {
                if exiting {
                    color.insert(node, 2);
                    continue;
                }
                match color.get(&node).copied() {
                    Some(2) => continue,
                    Some(1) => return true,
                    _ => {}
                }
                color.insert(node, 1);
                stack.push((node, true));
                if let Some(nexts) = self.definition_edges.get(&node) {
                    for &nxt in nexts {
                        match color.get(&nxt).copied() {
                            Some(1) => return true,
                            Some(2) => {}
                            _ => stack.push((nxt, false)),
                        }
                    }
                }
            }
        }
        false
    }

    /// Collect distinct registered rules whose positive global conclusion head is `head`
    /// (computed on demand from `branches_by_rich_head` without storing duplicate rule maps,
    /// `R14-G7-P1-3` / `R14-G7-P3-19`).
    pub fn rules_for(&self, head: &NotionHeadKey) -> Vec<&FormationRule> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for bref in self.branches_for_rich_head(RichHeadKey::PosGlobal(head.0)) {
            if seen.insert(bref.rule_idx) {
                let rule = &self.rules[bref.rule_idx];
                if self.is_rule_visible(rule) {
                    out.push(rule);
                }
            }
        }
        out
    }

    pub fn total_rules(&self) -> usize {
        if self.visible_modules.is_none() {
            self.rules.len()
        } else {
            self.rules
                .iter()
                .filter(|rule| self.is_rule_visible(rule))
                .count()
        }
    }

    pub(crate) fn branches_for_rich_head(
        &self,
        head: RichHeadKey,
    ) -> impl Iterator<Item = BranchRef> + '_ {
        self.branches_by_rich_head
            .get(&head)
            .into_iter()
            .flat_map(PriorityBuckets::iter)
    }

    pub(crate) fn whole_branches_for_shape(
        &self,
        shape: ResidualShape,
    ) -> impl Iterator<Item = BranchRef> + '_ {
        self.whole_branches_by_shape
            .get(&shape)
            .into_iter()
            .flat_map(PriorityBuckets::iter)
    }
}

/// If `conclusion` is a positive atomic notion whose distinguished subject term is
/// headed by a rigid global `p` (`P(p(..), ..)`, `p(..) ∈ S`, or exact-struct on `p(..)`),
/// return `Some(p)`. Used to index `ProviderResult` branches by provider symbol.
pub(crate) fn provider_subject_term(
    conclusion: &CanonicalTerm<GlobalId>,
) -> Option<&CanonicalTerm<GlobalId>> {
    if matches!(conclusion, CanonicalTerm::Not(_)) {
        return None;
    }
    if let Some((elem, _)) = super::formula_index::member_parts(conclusion) {
        return Some(elem);
    }
    let (head, args) = conclusion.application_spine();
    if matches!(head, CanonicalTerm::Global(_)) {
        return args.first().copied();
    }
    None
}

fn provider_subject_head(conclusion: &CanonicalTerm<GlobalId>) -> Option<GlobalId> {
    let subj = provider_subject_term(conclusion)?;
    match subj.application_spine().0 {
        CanonicalTerm::Global(gid) => Some(*gid),
        _ => None,
    }
}
