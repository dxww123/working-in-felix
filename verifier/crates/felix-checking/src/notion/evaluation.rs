//! Tabled forward/backward evaluation for formation proof search
//! (`Felix.Checking.Notion.Evaluation`, `Relational`, `Goal`).
//!
//! Key invariants mirrored from Haskell Felix:
//! - `EqualityIndex` is populated **strictly** from supplied local `Eq(Set, l, r)` hypotheses
//!   and `Let`-aliases — NEVER from derived whole equalities (`notion-whole-derived-equality.tex`).
//! - Supplied-equality transport applies **strictly** to atomic notion formulas (global
//!   predicates, memberships, exact structure shapes, and direct negations thereof) — NEVER
//!   to whole formulas such as `∃x. x ∈ A` (`notion-whole-transport-{abbreviation,expansion}.tex`).
//! - Derived universal projections from `RuleOrigin::Definition` forward views (e.g.
//!   `whole_family(X, A) → ∀y ∈ X. y ∈ A`) become available as `ScopedRule`s for subsequent
//!   queries (`notion-whole-derived-universal.tex`).
//! - Every `by notion` goal is dispatched via the 10 `GoalOperation`s (`Notion/Goal.hs`)
//!   with zero `Obvious` and zero ATP fallback.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::Arc;

use felix_core::{
    instantiate_canonical, CanonicalTerm, CoreIntrinsicTag, CoreType, FrozenCheckedCore,
    GlobalTyping, ScopedCheckedCore,
};
use felix_kernel::{
    convertible_checked, residualize_head_checked, ConversionPool, ConversionRecoveryTyping,
    ProofContext, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};

use crate::identity::GlobalId;

use super::catalog::{BranchRef, NotionRegistry};
use super::equality::EqualityIndex;
use super::formation::{FormationArena, RecipeId, ScopedRecipe};
use super::formula_index::{
    classify_goal_operation, contains_lambda, is_atomic_notion_formula, member_parts,
    ordered_pair_parts, residual_shape_of, rich_head_of, substitute_slots, ConjunctionSide,
    GoalOperation, ResidualShape, RichHeadKey,
};
use super::rule::{compile_rule_data, CompiledRuleData, RuleOrigin, TelescopeStep};
use super::support::ScopeSupport;
use super::FormationSearchLimits;

/// Shared mutable counters across nested binder/hypothesis scopes of one search query.
#[derive(Debug)]
pub struct SearchBudget<'a> {
    pub limits: FormationSearchLimits,
    pub inspections: usize,
    pub views_used: usize,
    pub ground_atoms_used: usize,
    pub pool: &'a mut ConversionPool,
    pub fixed_imports: Option<&'a HashSet<CanonicalTerm<GlobalId>>>,
    /// Outermost hypothesis positions introduced by `Let` local definitions (`R20-G6-P2-3`):
    /// unlike these local definitions, ordinary `Suppose` equalities participate
    /// strictly in top-level `EqualityIndex` transport.
    pub local_def_outer_positions: Option<&'a [usize]>,
}

impl<'a> SearchBudget<'a> {
    #[inline]
    pub fn charge_inspection(&mut self) -> bool {
        if self.inspections == 0 {
            return false;
        }
        self.inspections -= 1;
        true
    }

    #[inline]
    pub fn charge_view(&mut self) -> bool {
        if self.views_used >= self.limits.max_relevant_views {
            return false;
        }
        self.views_used += 1;
        true
    }

    #[inline]
    pub fn charge_atom(&mut self) -> bool {
        if self.ground_atoms_used >= self.limits.max_ground_atoms {
            return false;
        }
        self.ground_atoms_used += 1;
        true
    }

    #[inline]
    pub fn rule_allowed(&self, statement: &FrozenCheckedCore<GlobalId>) -> bool {
        match self.fixed_imports {
            None => true,
            Some(allowed) => allowed.contains(statement.term()),
        }
    }
}

/// A local quantified/implicational/biconditional rule compiled from an active local
/// hypothesis (or a `RuleOrigin::Definition` forward-projected universal view).
#[derive(Clone, Debug)]
struct ScopedRule {
    source_recipe: RecipeId,
    compiled: Arc<CompiledRuleData>,
    /// True if `source_recipe` is `Eq(Prop, l, r)` requiring `EqMp` / `EqMp(EqSym)` instead of `ImpElim`.
    is_iff_dir: Option<bool>, // Some(true) = l->r, Some(false) = r->l
}

#[derive(Clone, Copy, Debug)]
enum MemoState {
    Active,
    Proved(RecipeId),
    /// Failed when searched at depth `max_failed_depth` (so any call with `depth <= max_failed_depth` returns `None`).
    Failed(usize),
}

/// Local search environment for one `ProofContext`.
struct ScopeEnv<'r, 'g> {
    gt: &'g GlobalTyping<GlobalId>,
    registry: &'r NotionRegistry,
    pctx: &'r ProofContext<GlobalId>,
    arena: FormationArena,
    eq: EqualityIndex,
    /// Only definitional equalities (local `Let` or identical provider bodies)
    /// can be transported inside a compound operand.
    definition_eq: EqualityIndex,
    /// Exact formula -> recipe (both supplied and forward-derived facts).
    facts_by_term: HashMap<CanonicalTerm<GlobalId>, RecipeId>,
    /// Ordered list of all facts `(formula, recipe, is_supplied)`.
    facts: Vec<(CanonicalTerm<GlobalId>, RecipeId, bool)>,
    /// Atomic facts indexed by `RichHeadKey`.
    facts_by_head: BTreeMap<RichHeadKey, Vec<usize>>,
    /// All membership facts `x ∈ S` (for wildcard membership & `subseteq_elim` & `GraphDomain`).
    member_facts: Vec<usize>,
    /// `A ⊆ B` facts indexed by `(sub_gid)` and target `B` for fast `subseteq_elim`.
    subset_facts_by_sup: HashMap<CanonicalTerm<GlobalId>, Vec<(CanonicalTerm<GlobalId>, RecipeId)>>,
    /// Non-atomic facts indexed by `ResidualShape`.
    facts_by_shape: BTreeMap<ResidualShape, Vec<usize>>,
    /// Local quantified/implicational/biconditional sources (`SuppliedUniversal`s).
    scoped_rules: Vec<ScopedRule>,
    scoped_seen: HashSet<(RecipeId, Option<bool>)>,
    /// Exact formula terms already promoted into `scoped_rules` so arrival order
    /// between `Classification` and `RuleOrigin::Definition` cannot suppress promotion (`R15-G3-P3-4`).
    scoped_promoted_terms: HashSet<CanonicalTerm<GlobalId>>,
    /// Recursive `ScopeEnv` frame count (separate from collapsed `scope_depth`, `R15-G3-P2-1`).
    scope_frame_depth: usize,
    support: ScopeSupport,
    providers: Option<&'r super::ProviderLookup<'r>>,
    /// Indices into the append-only facts in insertion order. This is only a
    /// syntactic filter. Each surviving candidate still pays its full cost.
    lambda_facts: Vec<usize>,
    /// Memoized backward goal table within this scope.
    memo: HashMap<CanonicalTerm<GlobalId>, MemoState>,
    /// Set whenever a recursive `prove_goal` call returned `None` due to hitting
    /// `MemoState::Active`, preventing stale `MemoState::Failed(depth)` poisoning
    /// (`R14-G3-F14`).
    hit_cycle: bool,
    /// Maximum AST node size allowed for backward-chained subgoals (matching Haskell
    /// `Notion/Evaluation.hs:707` `symbolicSupportMaximumTermSize`), preventing rules
    /// whose premises wrap arguments (`f(f(f(...)))`) from diverging or overflowing stacks.
    max_subgoal_size: usize,
    /// Active recursive `prove_goal` call depth on the Rust stack.
    goal_call_depth: usize,
}

/// Top-level entry point producing a compacted `ScopedRecipe` for `goal` in `pctx`.
pub fn search_notion_recipe(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    max_depth: usize,
    scope_depth: usize,
    budget: &mut SearchBudget<'_>,
) -> Option<ScopedRecipe> {
    search_notion_recipe_framed(
        gt,
        registry,
        pctx,
        goal,
        max_depth,
        scope_depth,
        0,
        None,
        budget,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn search_notion_recipe_framed(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    max_depth: usize,
    scope_depth: usize,
    scope_frame_depth: usize,
    providers: Option<&super::ProviderLookup<'_>>,
    budget: &mut SearchBudget<'_>,
) -> Option<ScopedRecipe> {
    const MAX_RECURSIVE_SCOPE_FRAMES: usize = 24;
    if scope_depth > budget.limits.max_derivation_depth
        || scope_frame_depth > MAX_RECURSIVE_SCOPE_FRAMES
    {
        return None;
    }
    let mut env = Box::new(ScopeEnv::new(
        gt,
        registry,
        pctx,
        budget.limits,
        scope_frame_depth,
        providers,
    ));
    env.seed_from_context(budget)?;
    // Fast-path: if `goal` is already directly present (or directly atomic-transportable
    // from supplied local hypotheses), skip forward saturation completely!
    if let Some(root) = env.find_known_fact(goal, budget) {
        return Some(env.arena.extract(root));
    }
    // The root has no siblings sharing its remaining search budget. Keep the
    // original accounting in nested scopes, where it can affect rule choice.
    let stop_at = (scope_frame_depth == 0).then_some(goal);
    env.saturate_forward_from(0, stop_at, budget);
    // Re-check direct hit after forward saturation before entering recursive search.
    if let Some(root) = env.find_known_fact(goal, budget) {
        return Some(env.arena.extract(root));
    }
    // Only backward search needs ground witnesses and the derived subgoal bound.
    env.support = ScopeSupport::new(pctx, goal, budget);
    if let Some(lookup) = providers {
        env.index_provider_values(lookup, budget)?;
    }
    env.refresh_max_subgoal_size(goal);
    // Iterative deepening over shared `ScopeEnv` at the root frame only (`scope_frame_depth == 0`)
    // so nested scope frames inside an outer stage `d` never multiply stages (`3^k` blowup)
    // and deep unprovable goals never overflow Windows 2 MiB Debug stacks.
    let stages: &[usize] = if scope_frame_depth > 0 {
        &[max_depth]
    } else if max_depth > 6 {
        &[2, 5, max_depth]
    } else if max_depth > 3 {
        &[3, max_depth]
    } else {
        &[max_depth]
    };
    let mut providers_saturated = false;
    for (si, &d) in stages.iter().enumerate() {
        if let Some(root) = env.prove_goal(goal, d, scope_depth, budget) {
            return Some(env.arena.extract(root));
        }
        if budget.inspections == 0 {
            break;
        }
        // After the shallow stage misses, trigger term-indexed `ProviderResult` rules on
        // rigid provider subterms occurring in `goal` and run monotone forward definition
        // views (`Felix.Checking.Notion.ProviderResult`), e.g. deriving `magma(extPow)` ->
        // `mul[extPow] ∈ funs(...)` or `maximal_atlas(MaxAtlas)` -> `atlas(MaxAtlas)`.
        if si == 0 && !providers_saturated && max_depth > 2 {
            providers_saturated = true;
            if env.saturate_goal_providers(goal, scope_depth, budget) {
                env.refresh_max_subgoal_size(goal);
                env.memo.retain(|_, v| matches!(v, MemoState::Proved(_)));
                if let Some(root) = env.find_known_fact(goal, budget) {
                    return Some(env.arena.extract(root));
                }
            }
        }
    }
    None
}

impl<'r, 'g> ScopeEnv<'r, 'g> {
    fn new(
        gt: &'g GlobalTyping<GlobalId>,
        registry: &'r NotionRegistry,
        pctx: &'r ProofContext<GlobalId>,
        limits: FormationSearchLimits,
        scope_frame_depth: usize,
        providers: Option<&'r super::ProviderLookup<'r>>,
    ) -> Self {
        Self {
            gt,
            registry,
            pctx,
            arena: FormationArena::new(limits.max_derivation_nodes, limits.max_derivation_depth),
            eq: EqualityIndex::new(),
            definition_eq: EqualityIndex::new(),
            facts_by_term: HashMap::with_capacity(64),
            facts: Vec::with_capacity(64),
            facts_by_head: BTreeMap::new(),
            member_facts: Vec::new(),
            subset_facts_by_sup: HashMap::new(),
            facts_by_shape: BTreeMap::new(),
            scoped_rules: Vec::new(),
            scoped_seen: HashSet::new(),
            scoped_promoted_terms: HashSet::new(),
            scope_frame_depth,
            support: ScopeSupport::default(),
            providers,
            lambda_facts: Vec::new(),
            memo: HashMap::with_capacity(64),
            hit_cycle: false,
            max_subgoal_size: 64,
            goal_call_depth: 0,
        }
    }

    /// Only complete, supplied provider applications contribute identities.
    /// Replay f(args) = body = g(args) from the two definition equations.
    /// No provider is unfolded to an arbitrary argument and no equality
    /// obtained by searching for a premise enters the supplied-edge index.
    fn index_provider_values(
        &mut self,
        lookup: &super::ProviderLookup<'_>,
        budget: &mut SearchBudget<'_>,
    ) -> Option<()> {
        for value in &self.support.values {
            let (CanonicalTerm::Global(id), args) = value.application_spine() else {
                continue;
            };
            let Some(group) = lookup(*id, args.len()) else {
                continue;
            };
            let instantiate = |arena: &mut FormationArena, equation| {
                let mut proof = arena.import_fact(equation)?;
                for arg in &args {
                    proof = arena.forall_elim(proof, (*arg).clone())?;
                }
                Some(proof)
            };
            let source = instantiate(&mut self.arena, group.source)?;
            for (peer, equation) in group.peers {
                if !budget.charge_inspection() {
                    return None;
                }
                let other = args.iter().fold(CanonicalTerm::Global(peer), |f, a| {
                    CanonicalTerm::app(f, (*a).clone())
                });
                let peer = instantiate(&mut self.arena, equation)?;
                let reverse = self.arena.eq_sym(peer)?;
                let equality = self.arena.eq_trans(source, reverse)?;
                self.eq.record_supplied_eq(value, &other, equality);
                self.definition_eq
                    .record_supplied_eq(value, &other, equality);
            }
        }
        Some(())
    }

    fn refresh_max_subgoal_size(&mut self, goal: &CanonicalTerm<GlobalId>) {
        let mut max_sz = term_node_size_capped(goal, 1024);
        for (f, _, _) in &self.facts {
            max_sz = max_sz.max(term_node_size_capped(f, 1024));
        }
        self.max_subgoal_size = self.max_subgoal_size.max(max_sz.saturating_add(32));
    }

    fn record_fact(
        &mut self,
        term: CanonicalTerm<GlobalId>,
        recipe: RecipeId,
        is_supplied: bool,
        allow_scoped_rule: bool,
        budget: &mut SearchBudget<'_>,
    ) -> Option<usize> {
        if let Some(&existing_r) = self.facts_by_term.get(&term) {
            // If an already-derived equality is later seen as a *supplied* equality,
            // make sure `EqualityIndex` receives the supplied edge!
            if is_supplied {
                if let CanonicalTerm::Eq(CoreType::Set, l, r) = &term {
                    self.eq.record_supplied_eq(l.as_ref(), r.as_ref(), recipe);
                }
            }
            // If a fact was previously recorded without scoped-rule promotion (e.g. via
            // a `Classification` rule) and is later derived by `RuleOrigin::Definition`,
            // promote it now so rule order cannot suppress scoped rules (`R15-G3-P3-4`).
            if allow_scoped_rule && self.scoped_promoted_terms.insert(term.clone()) {
                self.maybe_register_scoped_rule(&term, existing_r);
            }
            return None;
        }
        if !budget.charge_atom() {
            return None;
        }
        let idx = self.facts.len();
        self.facts_by_term.insert(term.clone(), recipe);
        if let Some(rhead) = rich_head_of(&term) {
            self.facts_by_head.entry(rhead).or_default().push(idx);
            if matches!(
                rhead,
                RichHeadKey::PosMember(_) | RichHeadKey::PosMemberWildcard
            ) {
                self.member_facts.push(idx);
            }
        } else {
            let shape = residual_shape_of(&term);
            self.facts_by_shape.entry(shape).or_default().push(idx);
        }
        // Track `A ⊆ B` facts for fast `subseteq_elim`.
        if let Some((sub_gid, _)) = self.registry.visible_subseteq_elim() {
            if let CanonicalTerm::App(lhs_app, sup) = &term {
                if let CanonicalTerm::App(head, sub) = lhs_app.as_ref() {
                    if **head == CanonicalTerm::Global(sub_gid) {
                        self.subset_facts_by_sup
                            .entry(sup.as_ref().clone())
                            .or_default()
                            .push((sub.as_ref().clone(), recipe));
                    }
                }
            }
        }
        // CRITICAL HASKELL BOUNDARY (`notion-whole-derived-equality.tex`):
        // ONLY *supplied* local `Eq(Set, l, r)` hypotheses populate `EqualityIndex`!
        if is_supplied {
            if let CanonicalTerm::Eq(CoreType::Set, l, r) = &term {
                self.eq.record_supplied_eq(l.as_ref(), r.as_ref(), recipe);
            }
        }
        if allow_scoped_rule {
            self.scoped_promoted_terms.insert(term.clone());
            self.maybe_register_scoped_rule(&term, recipe);
        }
        if contains_lambda(&term) {
            self.lambda_facts.push(idx);
        }
        self.facts.push((term, recipe, is_supplied));
        Some(idx)
    }

    fn maybe_register_scoped_rule(&mut self, term: &CanonicalTerm<GlobalId>, recipe: RecipeId) {
        match term {
            CanonicalTerm::Forall(CoreType::Set, _) | CanonicalTerm::Imp(_, _) => {
                if self.scoped_seen.insert((recipe, None)) {
                    let compiled = Arc::new(compile_rule_data(term));
                    if !compiled.branches.is_empty() {
                        self.scoped_rules.push(ScopedRule {
                            source_recipe: recipe,
                            compiled,
                            is_iff_dir: None,
                        });
                    }
                }
            }
            CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                if self.scoped_seen.insert((recipe, Some(true))) {
                    let fwd = CanonicalTerm::imp(l.as_ref().clone(), r.as_ref().clone());
                    self.scoped_rules.push(ScopedRule {
                        source_recipe: recipe,
                        compiled: Arc::new(compile_rule_data(&fwd)),
                        is_iff_dir: Some(true),
                    });
                }
                if self.scoped_seen.insert((recipe, Some(false))) {
                    let bwd = CanonicalTerm::imp(r.as_ref().clone(), l.as_ref().clone());
                    self.scoped_rules.push(ScopedRule {
                        source_recipe: recipe,
                        compiled: Arc::new(compile_rule_data(&bwd)),
                        is_iff_dir: Some(false),
                    });
                }
            }
            _ => {}
        }
    }

    /// Seed all supplied hypotheses and iteratively split all supplied conjunctions.
    fn seed_from_context(&mut self, budget: &mut SearchBudget<'_>) -> Option<()> {
        let mut queue: VecDeque<(CanonicalTerm<GlobalId>, RecipeId)> = VecDeque::new();
        let total_hyps = self.pctx.hypotheses().len();
        for (h_ix, hyp) in self.pctx.hypotheses().iter().enumerate() {
            if !budget.charge_inspection() {
                return None;
            }
            let r = self.arena.hyp(h_ix)?;
            let outer_pos = total_hyps - 1 - h_ix;
            if budget
                .local_def_outer_positions
                .is_some_and(|ps| ps.contains(&outer_pos))
            {
                if let CanonicalTerm::Eq(CoreType::Set, l, r_term) = hyp.term() {
                    self.definition_eq
                        .record_supplied_eq(l.as_ref(), r_term.as_ref(), r);
                }
            }
            queue.push_back((hyp.term().clone(), r));
        }
        while let Some((term, recipe)) = queue.pop_front() {
            if !budget.charge_inspection() {
                break;
            }
            let added = self.record_fact(term.clone(), recipe, true, true, budget);
            // Always split supplied conjunctions iteratively (even if exact record shape,
            // recording both the whole exact shape AND its inner open/closure conjuncts!).
            if let CanonicalTerm::And(ref l, ref r) = term {
                if added.is_some()
                    || !self.facts_by_term.contains_key(l.as_ref())
                    || !self.facts_by_term.contains_key(r.as_ref())
                {
                    if let Some(rl) = self.arena.conj_left(recipe) {
                        queue.push_back((l.as_ref().clone(), rl));
                    }
                    if let Some(rr) = self.arena.conj_right(recipe) {
                        queue.push_back((r.as_ref().clone(), rr));
                    }
                }
            }
        }
        Some(())
    }

    /// Bounded monotone forward saturation of:
    /// 1. 1-premise `RuleOrigin::Definition` projection views (all rounds up to budget),
    /// 2. 1-premise `NotionView` classification views (bounded to keep search snappy on large contexts),
    /// 3. `GraphDomain` rules (`(l, r) ∈ g → l ∈ dom(g)`).
    ///
    /// Also tracks derived `And` splitting and promotes derived `Forall(Set, _)` / `Imp` from
    /// `RuleOrigin::Definition` views into `scoped_rules` (`notion-whole-derived-universal.tex`),
    /// while NEVER inserting derived `Eq(Set)` into `EqualityIndex` (`notion-whole-derived-equality.tex`)!
    ///
    /// `record_fact` retains the first recipe for an exact term. Once `stop_at`
    /// is recorded, no later rule can change that winner. Transport and
    /// conversion candidates still need saturation because an exact hit wins.
    fn saturate_forward_from(
        &mut self,
        start_cursor: usize,
        stop_at: Option<&CanonicalTerm<GlobalId>>,
        budget: &mut SearchBudget<'_>,
    ) {
        // Never let speculative forward saturation starve backward chaining on small budgets
        // (e.g. `obvious.rs` leaf calls or `align*` composition guards).
        let fwd_budget = (budget.inspections / 3).min(4_096);
        let stop_at_inspections = budget.inspections.saturating_sub(fwd_budget);
        let max_forward_facts =
            budget
                .limits
                .max_ground_atoms
                .min(if budget.inspections >= 32_768 {
                    2_048
                } else {
                    192
                });
        let max_cls_derived = if budget.inspections >= 32_768 {
            384
        } else {
            64
        };
        let mut cursor = start_cursor;
        let mut cls_round_limit = 0usize;
        while cursor < self.facts.len()
            && self.facts.len() < max_forward_facts
            && budget.inspections > stop_at_inspections
        {
            if !budget.charge_inspection() {
                break;
            }
            let Some(fhead) = rich_head_of(&self.facts[cursor].0) else {
                cursor += 1;
                continue;
            };
            let buckets = &self.registry.forward_by_prem_head;
            let direct = buckets.get(&fhead);
            let wildcard = match fhead {
                RichHeadKey::PosMember(_) => buckets.get(&RichHeadKey::PosMemberWildcard),
                _ => None,
            };
            let is_pair_mem = !self.registry.graph_domain_rules.is_empty()
                && member_parts(&self.facts[cursor].0)
                    .is_some_and(|(pair_t, _)| ordered_pair_parts(pair_t).is_some());
            if direct.is_none() && wildcard.is_none() && !is_pair_mem {
                cursor += 1;
                continue;
            }
            let (fact_term, fact_recipe, _is_supplied) = self.facts[cursor].clone();
            cursor += 1;

            // Visit the exact bucket before wildcard membership, without copying
            // the (potentially large) tail of either bucket on an early hit.
            let candidate_rules = direct.into_iter().chain(wildcard).flat_map(|rs| rs.iter());
            for rule_idx in candidate_rules {
                if self.facts.len() >= max_forward_facts
                    || budget.inspections <= stop_at_inspections
                {
                    break;
                }
                let rule = &self.registry.rules[rule_idx];
                if !self.registry.is_rule_visible(rule) || !budget.rule_allowed(&rule.statement) {
                    continue;
                }
                if rule.origin != RuleOrigin::Definition && cls_round_limit >= max_cls_derived {
                    continue;
                }
                if !budget.charge_inspection() {
                    return;
                }
                let compiled = rule.compiled_data();
                if compiled.premise_leaves.len() != 1 || compiled.raw_premises.len() != 1 {
                    continue;
                }
                let k = compiled.binder_types.len();
                let mut subst = vec![None; k];
                if !match_pattern_exact(
                    &compiled.premise_leaves[0].formula,
                    &fact_term,
                    k,
                    &mut subst,
                ) {
                    continue;
                }
                if subst.iter().any(Option::is_none) {
                    continue;
                }
                let subst_terms: Vec<CanonicalTerm<GlobalId>> =
                    subst.into_iter().map(Option::unwrap).collect();
                let promote_scoped = rule.origin == RuleOrigin::Definition;
                // Skip if every branch conclusion is already known (AND already promoted
                // when this rule grants scoped-rule promotion, `R15-G3-P3-4`).
                let any_new = compiled.branches.iter().any(|b| {
                    let inst = substitute_slots(&b.conclusion, &subst_terms);
                    !self.facts_by_term.contains_key(&inst)
                        || (promote_scoped
                            && matches!(
                                inst,
                                CanonicalTerm::Forall(CoreType::Set, _)
                                    | CanonicalTerm::Imp(_, _)
                                    | CanonicalTerm::Eq(CoreType::Prop, _, _)
                            )
                            && !self.scoped_promoted_terms.contains(&inst))
                });
                if !any_new {
                    continue;
                }
                if !budget.charge_view() {
                    return;
                }
                let Some(base_r) = self.instantiate_rule_recipe(
                    &rule.statement,
                    &compiled,
                    &subst_terms,
                    &[fact_recipe],
                ) else {
                    continue;
                };
                for b in &compiled.branches {
                    let inst = substitute_slots(&b.conclusion, &subst_terms);
                    let already_known = self.facts_by_term.contains_key(&inst);
                    if already_known
                        && (!promote_scoped || self.scoped_promoted_terms.contains(&inst))
                    {
                        continue;
                    }
                    let Some(br) = self.project_conj_path(base_r, &b.conj_path) else {
                        continue;
                    };
                    let Some(idx) = self.record_fact(inst, br, false, promote_scoped, budget)
                    else {
                        continue;
                    };
                    if stop_at == Some(&self.facts[idx].0) {
                        return;
                    }
                    if rule.origin != RuleOrigin::Definition {
                        cls_round_limit += 1;
                    }
                }
            }

            // 2. Apply `GraphDomain` rules when `fact_term` is `(l, r) ∈ g`.
            if !self.registry.graph_domain_rules.is_empty() {
                if let Some((pair_t, _g_t)) = member_parts(&fact_term) {
                    if ordered_pair_parts(pair_t).is_some() {
                        for &rule_idx in &self.registry.graph_domain_rules {
                            if self.facts.len() >= max_forward_facts {
                                break;
                            }
                            let rule = &self.registry.rules[rule_idx];
                            if !self.registry.is_rule_visible(rule)
                                || !budget.rule_allowed(&rule.statement)
                            {
                                continue;
                            }
                            let compiled = rule.compiled_data();
                            let k = compiled.binder_types.len();
                            let mut subst = vec![None; k];
                            if !match_pattern_exact(
                                &compiled.raw_premises[0],
                                &fact_term,
                                k,
                                &mut subst,
                            ) || subst.iter().any(Option::is_none)
                            {
                                continue;
                            }
                            let subst_terms: Vec<CanonicalTerm<GlobalId>> =
                                subst.into_iter().map(Option::unwrap).collect();
                            let inst =
                                substitute_slots(&compiled.branches[0].conclusion, &subst_terms);
                            if self.facts_by_term.contains_key(&inst) {
                                continue;
                            }
                            if !budget.charge_view() {
                                return;
                            }
                            if let Some(r) = self.instantiate_rule_recipe(
                                &rule.statement,
                                &compiled,
                                &subst_terms,
                                &[fact_recipe],
                            ) {
                                if let Some(idx) = self.record_fact(inst, r, false, false, budget) {
                                    if stop_at == Some(&self.facts[idx].0) {
                                        return;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn subst_matches_binder_types(
        &self,
        subst: &[CanonicalTerm<GlobalId>],
        binder_types: &[CoreType],
    ) -> bool {
        if subst.len() != binder_types.len() {
            return false;
        }
        for (arg, exp_ty) in subst.iter().zip(binder_types.iter()) {
            match arg {
                CanonicalTerm::OpaqueInteger(_) if *exp_ty == CoreType::Set => continue,
                CanonicalTerm::Bound(ix) if self.pctx.types().iter().nth(*ix) == Some(exp_ty) => {
                    continue;
                }
                _ => {
                    let Ok(sc) = self.pctx.scoped_term(arg) else {
                        return false;
                    };
                    if sc.core_type() != exp_ty {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn instantiate_rule_recipe(
        &mut self,
        statement: &FrozenCheckedCore<GlobalId>,
        compiled: &CompiledRuleData,
        subst: &[CanonicalTerm<GlobalId>],
        premise_recipes: &[RecipeId],
    ) -> Option<RecipeId> {
        if !self.subst_matches_binder_types(subst, &compiled.binder_types) {
            return None;
        }
        let r = self.arena.import_fact(statement.clone())?;
        self.apply_telescope(r, compiled, subst, premise_recipes, None)
    }

    fn apply_telescope(
        &mut self,
        mut r: RecipeId,
        compiled: &CompiledRuleData,
        subst: &[CanonicalTerm<GlobalId>],
        premise_recipes: &[RecipeId],
        is_iff_dir: Option<bool>,
    ) -> Option<RecipeId> {
        let steps_slice = if let Some(fwd) = is_iff_dir {
            let eq_r = if fwd { r } else { self.arena.eq_sym(r)? };
            let pr = *premise_recipes.first()?;
            r = self.arena.eq_mp(eq_r, pr)?;
            compiled.steps.get(1..)?
        } else {
            compiled.steps.as_slice()
        };
        for step in steps_slice {
            match step {
                TelescopeStep::Forall { slot, .. } => {
                    r = self.arena.forall_elim(r, subst[*slot].clone())?;
                }
                TelescopeStep::Imp { premise_idx, .. } => {
                    r = self.arena.imp_elim(r, premise_recipes[*premise_idx])?;
                }
            }
        }
        Some(r)
    }

    fn project_conj_path(&mut self, mut r: RecipeId, path: &[ConjunctionSide]) -> Option<RecipeId> {
        for &side in path {
            r = match side {
                ConjunctionSide::Left => self.arena.conj_left(r)?,
                ConjunctionSide::Right => self.arena.conj_right(r)?,
            };
        }
        Some(r)
    }

    /// Trigger term-indexed positive atomic `ProviderResult` rules on rigid global
    /// subterms of `goal` (bottom-up, iterative, DAG-safe), immediately saturating
    /// forward 1-premise `Definition` views whenever a new provider fact is derived.
    /// Derived facts always carry `is_supplied = false` so `EqualityIndex` stays strictly
    /// supplied-only (`notion-whole-derived-equality.tex`).
    fn saturate_goal_providers(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> bool {
        if self.registry.provider_branches_by_head.is_empty() || budget.inspections < 64 {
            return false;
        }
        // Iterative post-order collection of global-headed subterms (innermost first),
        // also walking supplied equality aliases (`self.eq.class_terms`) so `Let S = prov(..)`
        // exposes `prov(..)` for provider saturation.
        let mut subterms: Vec<(GlobalId, CanonicalTerm<GlobalId>)> = Vec::new();
        let mut seen_term: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
        let mut seen_eq_term: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
        let mut stack: Vec<(CanonicalTerm<GlobalId>, bool)> = vec![(goal.clone(), false)];
        while let Some((cur, expanded)) = stack.pop() {
            if subterms.len() >= 48 {
                break;
            }
            if expanded {
                if let CanonicalTerm::Global(gid) = cur.application_spine().0 {
                    if self.registry.provider_branches_by_head.contains_key(gid)
                        && seen_term.insert(cur.clone())
                    {
                        subterms.push((*gid, cur));
                    }
                }
                continue;
            }
            if !seen_eq_term.insert(cur.clone()) {
                continue;
            }
            if !self.eq.is_empty() {
                for alt in self.eq.class_terms(&cur) {
                    if *alt != cur && !seen_eq_term.contains(alt) {
                        stack.push((alt.clone(), false));
                    }
                }
            }
            match &cur {
                CanonicalTerm::App(_, _) => {
                    let (head, args) = cur.application_spine();
                    let args_owned: Vec<CanonicalTerm<GlobalId>> =
                        args.into_iter().cloned().collect();
                    let head_non_global = if matches!(head, CanonicalTerm::Global(_)) {
                        None
                    } else {
                        Some(head.clone())
                    };
                    stack.push((cur, true));
                    for a in args_owned.into_iter().rev() {
                        stack.push((a, false));
                    }
                    if let Some(h) = head_non_global {
                        stack.push((h, false));
                    }
                }
                CanonicalTerm::Global(gid) => {
                    if self.registry.provider_branches_by_head.contains_key(gid)
                        && seen_term.insert(cur.clone())
                    {
                        subterms.push((*gid, cur));
                    }
                }
                CanonicalTerm::Not(inner) => stack.push(((**inner).clone(), false)),
                CanonicalTerm::And(l, r)
                | CanonicalTerm::Or(l, r)
                | CanonicalTerm::Imp(l, r)
                | CanonicalTerm::Eq(_, l, r) => {
                    stack.push(((**r).clone(), false));
                    stack.push(((**l).clone(), false));
                }
                _ => {}
            }
        }
        if subterms.is_empty() {
            return false;
        }
        // Two-phase deepening across `subterms`:
        // - Phase 1 (`prem_depth = 0`, up to 4 fixpoint rounds): check direct/forward-known
        //   facts only (microsecond cost; no failing recursive branch can starve an immediate
        //   `ProviderResult` match!).
        // - Phase 2 (`prem_depth = 3`, up to 2 fixpoint rounds, per-rule slice 2,048 inside
        //   total cap 16,384): handle nested provider rules whose premises require shallow
        //   backward derivation (e.g. multi-premise classifications like `smooth_atlas_infinity_is_coordinate_atlas`).
        let total_cap = (budget.inspections / 4).min(32_768);
        let mut saved_outer = budget.inspections.saturating_sub(total_cap);
        budget.inspections = total_cap;
        let mut derived_any = false;
        let run_pass = |this: &mut Self,
                        prem_depth: usize,
                        per_rule_cap: usize,
                        budget: &mut SearchBudget<'_>,
                        saved_outer: &mut usize|
         -> bool {
            let mut derived_this_pass = false;
            let total_terms = subterms.len().max(1);
            for (ti, (gid, term)) in subterms.iter().enumerate() {
                if budget.inspections == 0 {
                    break;
                }
                let Some(brefs) = this.registry.provider_branches_by_head.get(gid) else {
                    continue;
                };
                // Fair per-subterm budget share so failing classification buckets on an inner
                // term (e.g. `metricTopology`) can never starve outer terms (e.g. `MaxAtlas`).
                let terms_left = (total_terms - ti).max(1);
                let term_cap = if prem_depth == 0 {
                    budget.inspections
                } else {
                    (budget.inspections / terms_left)
                        .max(512)
                        .min(budget.inspections)
                };
                let mut term_tail = budget.inspections - term_cap;
                budget.inspections = term_cap;
                let brefs_copy: Vec<BranchRef> = brefs.iter().take(32).collect();
                'term_rules: for bref in brefs_copy {
                    if !budget.charge_inspection() {
                        break 'term_rules;
                    }
                    let rule = &this.registry.rules[bref.rule_idx];
                    if !this.registry.is_rule_visible(rule) || !budget.rule_allowed(&rule.statement)
                    {
                        continue;
                    }
                    let compiled = rule.compiled_data();
                    let branch = &compiled.branches[bref.branch_idx];
                    let Some(subj_pat) = super::catalog::provider_subject_term(&branch.conclusion)
                    else {
                        continue;
                    };
                    let Some(mut candidates) =
                        this.rule_candidates(&compiled, subj_pat, term, 8, budget)
                    else {
                        continue;
                    };
                    while let Some(subst_terms) = candidates.next(this, budget) {
                        let inst_concl = substitute_slots(&branch.conclusion, subst_terms);
                        if this.facts_by_term.contains_key(&inst_concl) {
                            continue;
                        }
                        let mut prem_recipes = Vec::with_capacity(compiled.raw_premises.len());
                        let mut all_ok = true;
                        for raw_prem in &compiled.raw_premises {
                            let inst_prem = substitute_slots(raw_prem, subst_terms);
                            let pr_opt = if prem_depth == 0 {
                                this.find_known_fact(&inst_prem, budget).or_else(|| {
                                    rich_head_of(&inst_prem).and_then(|rh| {
                                        this.try_nullary_for_head(&inst_prem, rh, budget)
                                    })
                                })
                            } else {
                                let slice = budget.inspections.min(per_rule_cap);
                                let tail = budget.inspections - slice;
                                budget.inspections = slice;
                                let r =
                                    this.prove_goal(&inst_prem, prem_depth, scope_depth, budget);
                                budget.inspections = budget.inspections.saturating_add(tail);
                                r
                            };
                            if let Some(pr) = pr_opt {
                                prem_recipes.push(pr);
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        if !all_ok {
                            continue;
                        }
                        let Some(base) = this.instantiate_rule_recipe(
                            &rule.statement,
                            &compiled,
                            subst_terms,
                            &prem_recipes,
                        ) else {
                            continue;
                        };
                        let Some(proj) = this.project_conj_path(base, &branch.conj_path) else {
                            continue;
                        };
                        let before = this.facts.len();
                        if this
                            .record_fact(inst_concl, proj, false, false, budget)
                            .is_some()
                        {
                            derived_this_pass = true;
                            // Restore full remaining budget around `saturate_forward_from` (which
                            // already self-caps at 4,096 inspections) so its `>= 32_768` fact-cap
                            // tier doesn't shrink below `this.facts.len()` and abort early, while
                            // strictly preserving monotonic total inspection accounting.
                            let cur_slice = budget.inspections;
                            let combined = cur_slice
                                .saturating_add(term_tail)
                                .saturating_add(*saved_outer);
                            budget.inspections = combined;
                            this.saturate_forward_from(before, None, budget);
                            let spent = combined.saturating_sub(budget.inspections);
                            let rem_after_cur = spent.saturating_sub(cur_slice);
                            let rem_after_tail = rem_after_cur.saturating_sub(term_tail);
                            budget.inspections = cur_slice.saturating_sub(spent);
                            term_tail = term_tail.saturating_sub(rem_after_cur);
                            *saved_outer = saved_outer.saturating_sub(rem_after_tail);
                            this.memo.retain(|_, v| matches!(v, MemoState::Proved(_)));
                        }
                    }
                }
                budget.inspections = budget.inspections.saturating_add(term_tail);
            }
            derived_this_pass
        };
        for _ in 0..4 {
            if !run_pass(self, 0, 0, budget, &mut saved_outer) {
                break;
            }
            derived_any = true;
            if self.find_known_fact(goal, budget).is_some() {
                budget.inspections = budget.inspections.saturating_add(saved_outer);
                return true;
            }
        }
        for _ in 0..2 {
            if !run_pass(self, 1, 256, budget, &mut saved_outer) {
                break;
            }
            derived_any = true;
            if self.find_known_fact(goal, budget).is_some() {
                budget.inspections = budget.inspections.saturating_add(saved_outer);
                return true;
            }
        }
        for _ in 0..2 {
            if !run_pass(self, 3, 1_536, budget, &mut saved_outer) {
                break;
            }
            derived_any = true;
            if self.find_known_fact(goal, budget).is_some() {
                break;
            }
        }
        budget.inspections = budget.inspections.saturating_add(saved_outer);
        derived_any
    }

    /// Check exact lookup, supplied-equality **atomic** transport, and (when lambdas are present)
    /// bounded beta/eta convertibility against `self.facts`.
    fn find_known_fact(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        if let Some(&r) = self.facts_by_term.get(goal) {
            return Some(r);
        }
        // CRITICAL HASKELL BOUNDARY (`notion-whole-transport-{abbreviation,expansion}.tex`):
        // Transport along supplied local equalities ONLY for *atomic* notion formulas!
        if !self.eq.is_empty() && is_atomic_notion_formula(goal) {
            if let Some(r) = self.try_transport_atomic_fact(goal, budget) {
                return Some(r);
            }
        }
        // Beta/eta conversion check against existing facts only if lambdas appear.
        if contains_lambda(goal) {
            let goal_sc = self.pctx.scoped_term(goal).ok()?;
            for idx in 0..self.facts.len() {
                if !budget.charge_inspection() {
                    return None;
                }
                let (ref ft, fr, _) = self.facts[idx];
                if let Ok(f_sc) = self.pctx.scoped_term(ft) {
                    if self.is_convertible(&f_sc, &goal_sc, budget) {
                        return self.arena.convert(fr, goal.clone());
                    }
                }
            }
        } else {
            for &idx in &self.lambda_facts {
                let (ref ft, fr, _) = self.facts[idx];
                if !budget.charge_inspection() {
                    return None;
                }
                if let (Ok(f_sc), Ok(goal_sc)) =
                    (self.pctx.scoped_term(ft), self.pctx.scoped_term(goal))
                {
                    if self.is_convertible(&f_sc, &goal_sc, budget) {
                        return self.arena.convert(fr, goal.clone());
                    }
                }
            }
        }
        None
    }

    fn is_convertible(
        &self,
        a: &ScopedCheckedCore<GlobalId>,
        b: &ScopedCheckedCore<GlobalId>,
        budget: &mut SearchBudget<'_>,
    ) -> bool {
        let limit = budget.pool.cap_limit(PRODUCTION_CONVERSION_OPERATION_LIMIT);
        if limit.amount() == 0 {
            return false;
        }
        let report = convertible_checked(self.gt, limit, a, b);
        let Some(next_pool) = budget.pool.debit(report.cost()) else {
            return false;
        };
        *budget.pool = next_pool;
        matches!(
            report.into_result(),
            Ok(felix_kernel::ConversionDecision::Convertible)
        )
    }

    /// Transport a known atomic fact `src` into atomic `goal` using supplied `EqualityIndex`
    /// chains & application congruence (`EqCongrApp` + `EqMp` / `NotCongr`).
    fn try_transport_atomic_fact(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        let ghead = rich_head_of(goal)?;
        let (is_neg, g_atom) = match goal {
            CanonicalTerm::Not(inner) => (true, inner.as_ref()),
            other => (false, other),
        };
        // Candidate known facts matching the same outer predicate / membership kind.
        let mut cand_indices: Vec<usize> = Vec::new();
        match ghead {
            RichHeadKey::PosMember(_) | RichHeadKey::PosMemberWildcard => {
                cand_indices.extend(self.member_facts.iter().copied());
            }
            RichHeadKey::NegMember(_) | RichHeadKey::NegMemberWildcard => {
                for (k, v) in &self.facts_by_head {
                    if matches!(
                        k,
                        RichHeadKey::NegMember(_) | RichHeadKey::NegMemberWildcard
                    ) {
                        cand_indices.extend(v.iter().copied());
                    }
                }
            }
            other => {
                if let Some(v) = self.facts_by_head.get(&other) {
                    cand_indices.extend(v.iter().copied());
                }
            }
        }
        let max_chain = budget.limits.max_equality_chain_length;
        for f_idx in cand_indices {
            if !budget.charge_inspection() {
                return None;
            }
            let (src_term, src_r, _) = self.facts[f_idx].clone();
            let src_atom = if is_neg {
                match &src_term {
                    CanonicalTerm::Not(inner) => inner.as_ref(),
                    _ => continue,
                }
            } else {
                &src_term
            };
            // Exact record shape is a conjunction `open(x) ∧ closure(x)` — handled by `And` split
            // unless directly equal via congruence on its args.
            let (sh, sargs) = src_atom.application_spine();
            let (gh, gargs) = g_atom.application_spine();
            if sh != gh || sargs.len() != gargs.len() {
                continue;
            }
            let mut eq_acc = self.arena.eq_refl(sh.clone())?;
            let mut ok = true;
            for (sa, ga) in sargs.iter().zip(gargs.iter()) {
                if let Some(aeq) = self.prove_template_slot_eq(sa, ga, max_chain, 8) {
                    let Some(next) = self.arena.eq_congr_app(eq_acc, aeq) else {
                        ok = false;
                        break;
                    };
                    eq_acc = next;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return if is_neg {
                    self.arena.not_congr(eq_acc, src_r)
                } else {
                    self.arena.eq_mp(eq_acc, src_r)
                };
            }
        }
        None
    }

    /// Generate equivalent atomic goal variants via single/multi-arg supplied `EqualityIndex`
    /// replacement (e.g. `b ∈ B` -> `H((x, p)) ∈ B`, `P is ordered set` -> `ExtendedNonnegativeRealOrder is ordered set`),
    /// returning `(variant_term, eq_from_variant_to_goal_recipe)`.
    fn atomic_goal_eq_variants(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        budget: &mut SearchBudget<'_>,
    ) -> Vec<(CanonicalTerm<GlobalId>, RecipeId)> {
        if self.eq.is_empty() || !is_atomic_notion_formula(goal) {
            return Vec::new();
        }
        let (is_neg, inner) = match goal {
            CanonicalTerm::Not(i) => (true, i.as_ref()),
            o => (false, o),
        };
        let (head, args) = inner.application_spine();
        if args.is_empty() {
            return Vec::new();
        }
        let mut arg_classes: Vec<Vec<CanonicalTerm<GlobalId>>> = Vec::with_capacity(args.len());
        let mut has_alt = false;
        for a in &args {
            let cls: Vec<CanonicalTerm<GlobalId>> = self
                .eq
                .class_terms(a)
                .into_iter()
                .take(6)
                .cloned()
                .collect();
            if cls.len() > 1 {
                has_alt = true;
            }
            arg_classes.push(cls);
        }
        if !has_alt {
            return Vec::new();
        }
        // Build Cartesian combinations capped at 24 variants (skipping the all-0 original).
        let mut combos: Vec<Vec<usize>> = vec![vec![0; args.len()]];
        for (pos, cls) in arg_classes.iter().enumerate() {
            if cls.len() <= 1 {
                continue;
            }
            let base_len = combos.len();
            for alt_i in 1..cls.len() {
                for b_i in 0..base_len {
                    if combos.len() >= 25 {
                        break;
                    }
                    let mut c = combos[b_i].clone();
                    c[pos] = alt_i;
                    combos.push(c);
                }
            }
        }
        let max_chain = budget.limits.max_equality_chain_length;
        let mut out = Vec::new();
        for combo in combos.into_iter().skip(1) {
            let mut variant_inner = head.clone();
            let Some(mut eq_acc) = self.arena.eq_refl(head.clone()) else {
                break;
            };
            let mut ok = true;
            for (pos, &ci) in combo.iter().enumerate() {
                let alt_t = &arg_classes[pos][ci];
                variant_inner = CanonicalTerm::app(variant_inner, alt_t.clone());
                let Some(aeq) =
                    self.eq
                        .prove_direct_eq(alt_t, args[pos], max_chain, &mut self.arena)
                else {
                    ok = false;
                    break;
                };
                let Some(next) = self.arena.eq_congr_app(eq_acc, aeq) else {
                    ok = false;
                    break;
                };
                eq_acc = next;
            }
            if ok {
                let variant = if is_neg {
                    CanonicalTerm::not(variant_inner)
                } else {
                    variant_inner
                };
                out.push((variant, eq_acc));
            }
        }
        out
    }

    fn prove_goal(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        const MAX_GOAL_CALL_DEPTH: usize = 64;
        if self.goal_call_depth >= MAX_GOAL_CALL_DEPTH || !budget.charge_inspection() {
            return None;
        }
        // 1. Direct exact / atomic-equality-transport / convertible match in `facts`.
        if let Some(r) = self.find_known_fact(goal, budget) {
            return Some(r);
        }
        // 2. Memo table lookup (prevents infinite recursion and re-proving failed goals).
        if let Some(&state) = self.memo.get(goal) {
            match state {
                MemoState::Proved(r) => return Some(r),
                MemoState::Active => {
                    self.hit_cycle = true;
                    return None;
                }
                MemoState::Failed(failed_d) if failed_d >= depth => return None,
                MemoState::Failed(_) => {}
            }
        }
        let saved_cycle = self.hit_cycle;
        self.hit_cycle = false;
        self.memo.insert(goal.clone(), MemoState::Active);
        self.goal_call_depth += 1;
        let res = self.prove_goal_inner(goal, depth, scope_depth, budget);
        self.goal_call_depth -= 1;
        let subtree_hit_cycle = self.hit_cycle;
        self.hit_cycle = saved_cycle || (res.is_none() && subtree_hit_cycle);
        match res {
            Some(r) => {
                self.memo.insert(goal.clone(), MemoState::Proved(r));
                Some(r)
            }
            None => {
                // Only cache failure when neither the global budget nor an active cycle
                // cut short the search (`R14-G3-F14`).
                if budget.inspections > 0 && !subtree_hit_cycle {
                    self.memo.insert(goal.clone(), MemoState::Failed(depth));
                } else {
                    self.memo.remove(goal);
                }
                None
            }
        }
    }

    fn prove_goal_inner(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        // Head beta-residualization if the goal starts with a beta redex.
        if matches!(goal, CanonicalTerm::App(_, _)) && contains_lambda(goal) {
            if let Ok(goal_sc) = self.pctx.scoped_term(goal) {
                let limit = budget.pool.cap_limit(PRODUCTION_CONVERSION_OPERATION_LIMIT);
                if limit.amount() > 0 {
                    let typing = ConversionRecoveryTyping {
                        operation_typing: self.gt.clone(),
                        destination_typing: self.gt.clone(),
                    };
                    let report = residualize_head_checked(&typing, limit, &goal_sc);
                    if let Some(next_pool) = budget.pool.debit(report.cost()) {
                        *budget.pool = next_pool;
                        if let Ok(reduced) = report.into_result() {
                            if reduced.term() != goal {
                                if let Some(inner_r) =
                                    self.prove_goal(reduced.term(), depth, scope_depth, budget)
                                {
                                    return self.arena.convert(inner_r, goal.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        // Dispatch across all 10 Haskell `GoalOperation`s (`Notion/Goal.hs:24-35`).
        match classify_goal_operation(goal) {
            GoalOperation::Truth => self.arena.truth_intro(),
            GoalOperation::Equality(l, r) => {
                if l == r {
                    return self.arena.eq_refl(l.clone());
                }
                if !self.eq.is_empty() {
                    let max_chain = budget.limits.max_equality_chain_length;
                    // Pure supplied-edge BFS without application congruence (`R14-G6-P2-5`).
                    if let Some(er) = self.eq.prove_direct_eq(l, r, max_chain, &mut self.arena) {
                        return Some(er);
                    }
                }
                if depth > 0 {
                    return self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget);
                }
                None
            }
            GoalOperation::Conjunction(_, _) => {
                // Iteratively decompose arbitrary-depth conjunction trees in O(1) stack frames
                // (`R14-G3-F13`), trying whole/scoped rules on each conjunction node first.
                enum CStep<'a> {
                    Visit(&'a CanonicalTerm<GlobalId>),
                    Join(&'a CanonicalTerm<GlobalId>),
                }
                let mut cstack = vec![CStep::Visit(goal)];
                let mut cresults: Vec<RecipeId> = Vec::new();
                while let Some(step) = cstack.pop() {
                    match step {
                        CStep::Join(node) => {
                            let rr = cresults.pop()?;
                            let rl = cresults.pop()?;
                            let joined = self.arena.conj_intro(rl, rr)?;
                            self.memo.insert(node.clone(), MemoState::Proved(joined));
                            cresults.push(joined);
                        }
                        CStep::Visit(node) => {
                            if !std::ptr::eq(node, goal) {
                                if !budget.charge_inspection() {
                                    return None;
                                }
                                if let Some(r) = self.find_known_fact(node, budget) {
                                    cresults.push(r);
                                    continue;
                                }
                                if let Some(&MemoState::Proved(r)) = self.memo.get(node) {
                                    cresults.push(r);
                                    continue;
                                }
                            }
                            if let GoalOperation::Conjunction(l, r) = classify_goal_operation(node)
                            {
                                if depth > 0 {
                                    if let Some(wr) = self.try_backward_whole_and_scoped(
                                        node,
                                        depth,
                                        scope_depth,
                                        budget,
                                    ) {
                                        cresults.push(wr);
                                        continue;
                                    }
                                }
                                cstack.push(CStep::Join(node));
                                cstack.push(CStep::Visit(r));
                                cstack.push(CStep::Visit(l));
                            } else {
                                let pr = self.prove_goal(node, depth, scope_depth, budget)?;
                                cresults.push(pr);
                            }
                        }
                    }
                }
                cresults.pop()
            }
            GoalOperation::Disjunction(_, _) => {
                // Iteratively walk arbitrary-depth disjunction trees in O(1) stack frames
                // (`R14-G3-F13`), tracking the left/right wrap chain for the first provable leaf.
                enum WrapSide<'a> {
                    Left(&'a CanonicalTerm<GlobalId>),
                    Right(&'a CanonicalTerm<GlobalId>),
                }
                let mut dstack: Vec<(&CanonicalTerm<GlobalId>, Vec<WrapSide<'_>>)> =
                    vec![(goal, Vec::new())];
                let mut dseen: HashSet<usize> = HashSet::new();
                while let Some((node, path)) = dstack.pop() {
                    if !dseen.insert(node as *const CanonicalTerm<GlobalId> as usize) {
                        continue;
                    }
                    let mut hit = None;
                    if !std::ptr::eq(node, goal) {
                        if !budget.charge_inspection() {
                            return None;
                        }
                        hit = self.find_known_fact(node, budget);
                    }
                    if hit.is_none() {
                        if let GoalOperation::Disjunction(l, r) = classify_goal_operation(node) {
                            if depth > 0 {
                                hit = self.try_backward_whole_and_scoped(
                                    node,
                                    depth,
                                    scope_depth,
                                    budget,
                                );
                            }
                            if hit.is_none() {
                                let mut rpath = Vec::with_capacity(path.len() + 1);
                                for w in &path {
                                    rpath.push(match w {
                                        WrapSide::Left(t) => WrapSide::Left(t),
                                        WrapSide::Right(t) => WrapSide::Right(t),
                                    });
                                }
                                rpath.push(WrapSide::Right(l));
                                let mut lpath = path;
                                lpath.push(WrapSide::Left(r));
                                dstack.push((r, rpath));
                                dstack.push((l, lpath));
                                continue;
                            }
                        } else {
                            hit = self.prove_goal(node, depth, scope_depth, budget);
                        }
                    }
                    if let Some(mut r_acc) = hit {
                        for step in path.into_iter().rev() {
                            r_acc = match step {
                                WrapSide::Left(rhs) => self.arena.disj_left(r_acc, rhs.clone())?,
                                WrapSide::Right(lhs) => {
                                    self.arena.disj_right(lhs.clone(), r_acc)?
                                }
                            };
                        }
                        return Some(r_acc);
                    }
                }
                None
            }
            GoalOperation::Implication(_, _) => {
                if depth > 0 {
                    if let Some(wr) =
                        self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget)
                    {
                        return Some(wr);
                    }
                }
                self.prove_scoped_telescope(goal, depth, scope_depth, budget)
            }
            GoalOperation::Biconditional(l, r) => {
                if depth > 0 {
                    if let Some(wr) =
                        self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget)
                    {
                        return Some(wr);
                    }
                }
                // Guard stack depth on nested recursive `ScopeEnv` frames using the
                // separate `scope_frame_depth` counter (`R15-G3-P2-1`), so collapsed
                // binder telescopes of depth >= 48 do not falsely reject biconditionals.
                const MAX_RECURSIVE_SCOPE_FRAMES: usize = 24;
                if scope_depth >= budget.limits.max_derivation_depth
                    || self.scope_frame_depth >= MAX_RECURSIVE_SCOPE_FRAMES
                {
                    return None;
                }
                let l_sc = self.pctx.scoped_term(l).ok()?;
                let r_sc = self.pctx.scoped_term(r).ok()?;
                let child_depth = depth.saturating_sub(1);
                let ctx_l = self.pctx.extend_hypothesis(l_sc);
                let lr_child = search_notion_recipe_framed(
                    self.gt,
                    self.registry,
                    &ctx_l,
                    r,
                    child_depth,
                    scope_depth + 1,
                    self.scope_frame_depth + 1,
                    self.providers,
                    budget,
                )?;
                let lr = self.arena.scoped_imp_intro(l.clone(), lr_child)?;
                let ctx_r = self.pctx.extend_hypothesis(r_sc);
                let rl_child = search_notion_recipe_framed(
                    self.gt,
                    self.registry,
                    &ctx_r,
                    l,
                    child_depth,
                    scope_depth + 1,
                    self.scope_frame_depth + 1,
                    self.providers,
                    budget,
                )?;
                let rl = self.arena.scoped_imp_intro(r.clone(), rl_child)?;
                self.arena.iff_intro(lr, rl)
            }
            GoalOperation::Universal(_, _) => {
                if depth > 0 {
                    if let Some(wr) =
                        self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget)
                    {
                        return Some(wr);
                    }
                }
                self.prove_scoped_telescope(goal, depth, scope_depth, budget)
            }
            GoalOperation::Existential(ty, body) => {
                if depth > 0 {
                    if let Some(wr) =
                        self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget)
                    {
                        return Some(wr);
                    }
                }
                // ScopeSupport contains only checked set operands. Haskell
                // Notion/Introduction.hs restricts introduction to positive bodies.
                if *ty == CoreType::Set && depth > 0 && super::formula_index::is_goal_positive(body)
                {
                    for i in 0..self.support.values.len().min(64) {
                        if !budget.charge_inspection() {
                            return None;
                        }
                        let w = self.support.values[i].clone();
                        let inst = instantiate_canonical(&w, body);
                        if let Some(body_r) = self.prove_goal(&inst, depth - 1, scope_depth, budget)
                        {
                            return self.arena.exists_intro(goal.clone(), w, body_r);
                        }
                    }
                }
                None
            }
            GoalOperation::Atomic(rhead) => {
                if depth == 0 {
                    // At depth 0, still allow 0-premise nullary rules.
                    return self.try_nullary_for_head(goal, rhead, budget);
                }
                // Try direct goal first.
                if let Some(r) = self.prove_atomic(goal, rhead, depth, scope_depth, budget) {
                    return Some(r);
                }
                // Try `EqualityIndex` argument variants (e.g. `Let b = H((x, p))`, `Let P = ...`).
                let variants = self.atomic_goal_eq_variants(goal, budget);
                let is_neg = matches!(goal, CanonicalTerm::Not(_));
                for (variant, eq_v_to_g) in variants {
                    if let Some(vhead) = rich_head_of(&variant) {
                        if let Some(vr) =
                            self.prove_atomic(&variant, vhead, depth, scope_depth, budget)
                        {
                            return if is_neg {
                                self.arena.not_congr(eq_v_to_g, vr)
                            } else {
                                self.arena.eq_mp(eq_v_to_g, vr)
                            };
                        }
                    }
                }
                // Exact record shapes `open(x) ∧ closure(x)` can also be proved by conjunction if needed.
                if let CanonicalTerm::And(l, r) = goal {
                    if let Some(rl) = self.prove_goal(l, depth - 1, scope_depth, budget) {
                        if let Some(rr) = self.prove_goal(r, depth - 1, scope_depth, budget) {
                            return self.arena.conj_intro(rl, rr);
                        }
                    }
                }
                None
            }
            GoalOperation::Exact => {
                if depth > 0 {
                    self.try_backward_whole_and_scoped(goal, depth, scope_depth, budget)
                } else {
                    None
                }
            }
        }
    }

    /// Iteratively peel consecutive leading `Imp` and `Forall` binders into one `ProofContext`
    /// before invoking `search_notion_recipe` a single time, keeping deep nested `∀`/`→` goals
    /// (`r2_group3` 1,200-deep `Imp` on a 512 KiB Debug stack) strictly O(1) in call-stack frames.
    fn prove_scoped_telescope(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        enum IntroStep {
            Imp(CanonicalTerm<GlobalId>),
            Forall(CoreType),
        }
        let mut child_ctx = self.pctx.clone();
        let mut steps: Vec<IntroStep> = Vec::new();
        let mut cur = goal;
        let max_d = budget.limits.max_derivation_depth;
        loop {
            match cur {
                CanonicalTerm::Imp(prem, concl) => {
                    if scope_depth + steps.len() >= max_d || !budget.charge_inspection() {
                        return None;
                    }
                    let prem_sc = child_ctx.scoped_term(prem).ok()?;
                    child_ctx = child_ctx.extend_hypothesis(prem_sc);
                    steps.push(IntroStep::Imp((**prem).clone()));
                    cur = concl.as_ref();
                }
                CanonicalTerm::Forall(ty @ CoreType::Set, body) => {
                    if scope_depth + steps.len() >= max_d || !budget.charge_inspection() {
                        return None;
                    }
                    child_ctx = child_ctx.extend_binder(ty.clone());
                    steps.push(IntroStep::Forall(ty.clone()));
                    cur = body.as_ref();
                }
                _ => break,
            }
        }
        const MAX_RECURSIVE_SCOPE_FRAMES: usize = 24;
        if self.scope_frame_depth >= MAX_RECURSIVE_SCOPE_FRAMES {
            return None;
        }
        let next_scope_depth = scope_depth + steps.len();
        let child_depth = if self.scope_frame_depth > 0 {
            depth.saturating_sub(1)
        } else {
            depth
        };
        let mut inner_recipe = search_notion_recipe_framed(
            self.gt,
            self.registry,
            &child_ctx,
            cur,
            child_depth,
            next_scope_depth,
            self.scope_frame_depth + 1,
            self.providers,
            budget,
        )?;
        let mut iter = steps.into_iter().rev();
        let first_outer = if iter.len() > 1 {
            while iter.len() > 1 {
                let step = iter.next()?;
                let mut wrap_arena = FormationArena::new(
                    budget.limits.max_derivation_nodes,
                    budget.limits.max_derivation_depth,
                );
                let rid = match step {
                    IntroStep::Imp(p) => wrap_arena.scoped_imp_intro(p, inner_recipe)?,
                    IntroStep::Forall(t) => wrap_arena.scoped_forall_intro(t, inner_recipe)?,
                };
                inner_recipe = wrap_arena.extract(rid);
            }
            iter.next()?
        } else {
            iter.next()?
        };
        match first_outer {
            IntroStep::Imp(p) => self.arena.scoped_imp_intro(p, inner_recipe),
            IntroStep::Forall(t) => self.arena.scoped_forall_intro(t, inner_recipe),
        }
    }

    fn try_nullary_for_head(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        rhead: RichHeadKey,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        for bref in self.registry.branches_for_rich_head(rhead) {
            let rule = &self.registry.rules[bref.rule_idx];
            if rule.premise_count > 0
                || !self.registry.is_rule_visible(rule)
                || !budget.rule_allowed(&rule.statement)
            {
                continue;
            }
            let compiled = rule.compiled_data();
            let branch = &compiled.branches[bref.branch_idx];
            let k = compiled.binder_types.len();
            let mut subst = vec![None; k];
            if match_pattern_exact(&branch.conclusion, goal, k, &mut subst)
                && subst.iter().all(Option::is_some)
            {
                let subst_terms: Vec<CanonicalTerm<GlobalId>> =
                    subst.into_iter().map(Option::unwrap).collect();
                if let Some(base) =
                    self.instantiate_rule_recipe(&rule.statement, &compiled, &subst_terms, &[])
                {
                    return self.project_conj_path(base, &branch.conj_path);
                }
            }
        }
        None
    }

    fn prove_atomic(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        rhead: RichHeadKey,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        // Tier 1: Local `SuppliedUniversal` / local implication / biconditional rules.
        if let Some(r) = self.try_scoped_rules(goal, Some(rhead), depth, scope_depth, budget) {
            return Some(r);
        }

        // Tier 2: Global rules indexed by `rhead` (already priority-sorted!).
        let mut cands: Vec<BranchRef> = self.registry.branches_for_rich_head(rhead).collect();
        match rhead {
            RichHeadKey::PosMember(_) => {
                cands.extend(
                    self.registry
                        .branches_for_rich_head(RichHeadKey::PosMemberWildcard),
                );
            }
            RichHeadKey::NegMember(_) => {
                cands.extend(
                    self.registry
                        .branches_for_rich_head(RichHeadKey::NegMemberWildcard),
                );
            }
            _ => {}
        }
        // Keep stable priority ordering when merging specific + wildcard membership buckets.
        cands.sort_by_key(|b| b.priority);

        for bref in cands {
            if !budget.charge_inspection() {
                return None;
            }
            let rule = &self.registry.rules[bref.rule_idx];
            if !self.registry.is_rule_visible(rule) || !budget.rule_allowed(&rule.statement) {
                continue;
            }
            let compiled = rule.compiled_data();
            let branch = &compiled.branches[bref.branch_idx];
            if let Some(r) = self.try_apply_branch(
                RuleSource::Global(&rule.statement),
                &compiled,
                bref.branch_idx,
                &branch.conclusion,
                goal,
                depth,
                scope_depth,
                budget,
            ) {
                return Some(r);
            }
        }

        // Tier 3: Fast `subseteq_elim` (`A ⊆ B` + `x ∈ A` -> `x ∈ B`) for membership goals.
        if let Some((elem, sup)) = member_parts(goal) {
            if let Some(r) = self.try_subseteq_elim(elem, sup, depth, scope_depth, budget) {
                return Some(r);
            }
        }

        None
    }

    fn try_subseteq_elim(
        &mut self,
        elem: &CanonicalTerm<GlobalId>,
        sup: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        let (_, elim_fact) = self.registry.visible_subseteq_elim()?;
        if !budget.rule_allowed(elim_fact) {
            return None;
        }
        let elim_fact = elim_fact.clone();
        let sup_classes: Vec<CanonicalTerm<GlobalId>> =
            self.eq.class_terms(sup).into_iter().cloned().collect();
        let mut pairs: Vec<(CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>, RecipeId)> =
            Vec::new();
        for sc in sup_classes {
            if let Some(list) = self.subset_facts_by_sup.get(&sc) {
                for (sub, r) in list {
                    pairs.push((sub.clone(), sc.clone(), *r));
                }
            }
        }
        let max_chain = budget.limits.max_equality_chain_length;
        for (sub, sup_alt, sub_r) in pairs {
            if !budget.charge_inspection() {
                return None;
            }
            let sub_mem = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    elem.clone(),
                ),
                sub.clone(),
            );
            if let Some(mem_r) = self.prove_goal(&sub_mem, depth - 1, scope_depth, budget) {
                let compiled = compile_rule_data(elim_fact.term());
                // `subseteq_elim`: `∀A, B, x. A ⊆ B → x ∈ A → x ∈ B` (match to be order-agnostic).
                let k = compiled.binder_types.len();
                let mut subst = vec![None; k];
                let goal_alt = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        elem.clone(),
                    ),
                    sup_alt.clone(),
                );
                if compiled.branches.len() == 1
                    && compiled.raw_premises.len() == 2
                    && match_pattern_exact(
                        &compiled.branches[0].conclusion,
                        &goal_alt,
                        k,
                        &mut subst,
                    )
                    && match_pattern_exact(&compiled.raw_premises[1], &sub_mem, k, &mut subst)
                    && subst.iter().all(Option::is_some)
                {
                    let subst_terms: Vec<CanonicalTerm<GlobalId>> =
                        subst.into_iter().map(Option::unwrap).collect();
                    if let Some(res_r) = self.instantiate_rule_recipe(
                        &elim_fact,
                        &compiled,
                        &subst_terms,
                        &[sub_r, mem_r],
                    ) {
                        if sup_alt == *sup {
                            return Some(res_r);
                        }
                        if let Some(seq) =
                            self.eq
                                .prove_direct_eq(&sup_alt, sup, max_chain, &mut self.arena)
                        {
                            let mem_e = CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                elem.clone(),
                            );
                            let r_me = self.arena.eq_refl(mem_e)?;
                            let peq = self.arena.eq_congr_app(r_me, seq)?;
                            return self.arena.eq_mp(peq, res_r);
                        }
                    }
                }
            }
        }
        None
    }

    fn try_backward_whole_and_scoped(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        if let Some(r) = self.try_scoped_rules(goal, None, depth, scope_depth, budget) {
            return Some(r);
        }
        let shape = residual_shape_of(goal);
        let brefs: Vec<BranchRef> = self.registry.whole_branches_for_shape(shape).collect();
        for bref in brefs {
            if !budget.charge_inspection() {
                return None;
            }
            let rule = &self.registry.rules[bref.rule_idx];
            if !self.registry.is_rule_visible(rule) || !budget.rule_allowed(&rule.statement) {
                continue;
            }
            let compiled = rule.compiled_data();
            let branch = &compiled.branches[bref.branch_idx];
            if let Some(r) = self.try_apply_branch(
                RuleSource::Global(&rule.statement),
                &compiled,
                bref.branch_idx,
                &branch.conclusion,
                goal,
                depth,
                scope_depth,
                budget,
            ) {
                return Some(r);
            }
        }
        None
    }

    fn try_scoped_rules(
        &mut self,
        goal: &CanonicalTerm<GlobalId>,
        goal_head: Option<RichHeadKey>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        if self.scoped_rules.is_empty() {
            return None;
        }
        let goal_shape = residual_shape_of(goal);
        let rules = self.scoped_rules.clone();
        for sr in rules {
            for (b_idx, branch) in sr.compiled.branches.iter().enumerate() {
                let compatible = match (goal_head, branch.head) {
                    (Some(gh), Some(bh)) => heads_compatible(gh, bh),
                    (None, None) => {
                        branch.shape == goal_shape || branch.shape == ResidualShape::Other
                    }
                    _ => branch.head.is_none() && branch.shape == ResidualShape::Other,
                };
                if !compatible {
                    continue;
                }
                if !budget.charge_inspection() {
                    return None;
                }
                if let Some(r) = self.try_apply_branch(
                    RuleSource::Scoped(sr.source_recipe, sr.is_iff_dir),
                    &sr.compiled,
                    b_idx,
                    &branch.conclusion,
                    goal,
                    depth,
                    scope_depth,
                    budget,
                ) {
                    return Some(r);
                }
            }
        }
        None
    }

    /// Haskell `EqualityIndex.hs:18-80` & `Elaboration.hs:1310-1350` (`R20-G6-P2-3`):
    /// at a direct atomic-argument slot, transport via any supplied local equality (`self.eq`:
    /// both `Suppose` and `Let`); for compound subterm congruence (`EqCongrApp`, including
    /// `OrderedPair`), transport strictly via definitional identities (`self.definition_eq`)
    /// so `Suppose` equalities never perform congruence inside function applications.
    fn prove_template_slot_eq(
        &mut self,
        lhs: &CanonicalTerm<GlobalId>,
        rhs: &CanonicalTerm<GlobalId>,
        max_chain: usize,
        depth_rem: usize,
    ) -> Option<RecipeId> {
        if let Some(direct) = self
            .eq
            .prove_direct_eq(lhs, rhs, max_chain, &mut self.arena)
        {
            return Some(direct);
        }
        if self.definition_eq.is_empty() {
            return None;
        }
        self.prove_definitional_subterm_eq(lhs, rhs, max_chain, depth_rem)
    }

    fn prove_definitional_subterm_eq(
        &mut self,
        lhs: &CanonicalTerm<GlobalId>,
        rhs: &CanonicalTerm<GlobalId>,
        max_chain: usize,
        depth_rem: usize,
    ) -> Option<RecipeId> {
        if let Some(direct) =
            self.definition_eq
                .prove_direct_eq(lhs, rhs, max_chain, &mut self.arena)
        {
            return Some(direct);
        }
        if depth_rem == 0 {
            return None;
        }
        let (lh, largs) = lhs.application_spine();
        let (rh, rargs) = rhs.application_spine();
        if lh != rh || largs.is_empty() || largs.len() != rargs.len() {
            return None;
        }
        let allowed_head = matches!(
            lh,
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
                        | CoreIntrinsicTag::GlobalChoice
                )
        );
        if !allowed_head {
            return None;
        }
        let mut eq_acc = self.arena.eq_refl(lh.clone())?;
        for (la, ra) in largs.iter().zip(rargs.iter()) {
            let aeq = self.prove_definitional_subterm_eq(la, ra, max_chain, depth_rem - 1)?;
            eq_acc = self.arena.eq_congr_app(eq_acc, aeq)?;
        }
        Some(eq_acc)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_apply_branch(
        &mut self,
        source: RuleSource<'_>,
        compiled: &CompiledRuleData,
        branch_idx: usize,
        conclusion_pat: &CanonicalTerm<GlobalId>,
        goal: &CanonicalTerm<GlobalId>,
        depth: usize,
        scope_depth: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RecipeId> {
        let mut candidates = self.rule_candidates(compiled, conclusion_pat, goal, 32, budget)?;
        let branch_path = &compiled.branches[branch_idx].conj_path;
        let max_chain = budget.limits.max_equality_chain_length;
        while let Some(subst_terms) = candidates.next(self, budget) {
            let mut prem_recipes = Vec::with_capacity(compiled.raw_premises.len());
            let mut all_proved = true;
            for raw_prem in &compiled.raw_premises {
                let inst_prem = substitute_slots(raw_prem, subst_terms);
                if inst_prem == *goal
                    || term_node_size_capped(&inst_prem, self.max_subgoal_size + 1)
                        > self.max_subgoal_size
                {
                    all_proved = false;
                    break;
                }
                if let Some(pr) = self.prove_goal(&inst_prem, depth - 1, scope_depth, budget) {
                    prem_recipes.push(pr);
                } else {
                    all_proved = false;
                    break;
                }
            }
            if !all_proved {
                continue;
            }
            let base = match source {
                RuleSource::Global(stmt) => {
                    self.instantiate_rule_recipe(stmt, compiled, subst_terms, &prem_recipes)?
                }
                RuleSource::Scoped(sr, iff_dir) => {
                    self.apply_telescope(sr, compiled, subst_terms, &prem_recipes, iff_dir)?
                }
            };
            let proj = self.project_conj_path(base, branch_path)?;
            let actual_concl = substitute_slots(conclusion_pat, subst_terms);
            if actual_concl == *goal {
                return Some(proj);
            }
            // If `match_pattern_mod_eq` matched via supplied `EqualityIndex` inside a compound
            // provider term (e.g. `f(a)` vs `f(b)` where `a = b` is a supplied alias), close with
            // exact atomic equality transport!
            if is_atomic_notion_formula(goal) {
                let is_neg = matches!(goal, CanonicalTerm::Not(_));
                let (a_in, g_in) = if is_neg {
                    match (&actual_concl, goal) {
                        (CanonicalTerm::Not(a), CanonicalTerm::Not(g)) => (a.as_ref(), g.as_ref()),
                        _ => continue,
                    }
                } else {
                    (&actual_concl, goal)
                };
                let (ah, aargs) = a_in.application_spine();
                let (gh, gargs) = g_in.application_spine();
                if ah == gh && aargs.len() == gargs.len() {
                    if let Some(mut eq_acc) = self.arena.eq_refl(ah.clone()) {
                        let mut ok = true;
                        for (aa, ga) in aargs.iter().zip(gargs.iter()) {
                            if let Some(aeq) = self.prove_template_slot_eq(aa, ga, max_chain, 8) {
                                let Some(next) = self.arena.eq_congr_app(eq_acc, aeq) else {
                                    ok = false;
                                    break;
                                };
                                eq_acc = next;
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            return if is_neg {
                                self.arena.not_congr(eq_acc, proj)
                            } else {
                                self.arena.eq_mp(eq_acc, proj)
                            };
                        }
                    }
                }
            }
        }
        None
    }

    /// Forward provider saturation and backward goal search use the same
    /// parameter discovery. Exact joins precede finite support enumeration.
    fn rule_candidates<'a>(
        &self,
        rule: &'a CompiledRuleData,
        pattern: &CanonicalTerm<GlobalId>,
        target: &CanonicalTerm<GlobalId>,
        cap: usize,
        budget: &mut SearchBudget<'_>,
    ) -> Option<RuleCandidates<'a>> {
        let k = rule.binder_types.len();
        let mut initial = vec![None; k];
        if !match_pattern_mod_eq(pattern, target, k, &self.eq, &mut initial) {
            return None;
        }
        let mut candidates = RuleCandidates {
            rule,
            rows: Vec::new(),
            cap,
            pending: VecDeque::new(),
            cursor: 0,
        };
        if initial.iter().all(Option::is_some) {
            candidates
                .rows
                .push(initial.into_iter().map(Option::unwrap).collect());
        } else {
            self.complete_subst_from_facts(initial, &mut candidates, budget);
        }
        Some(candidates)
    }

    /// Iterative backtracking join resolving undetermined binder slots against `self.facts`
    /// (modulo `EqualityIndex`). Handles non-positional rules such as `∀x, y. P(x) → Q(x, y) → R(y)`
    /// and `∀f, A, B, x. f ∈ funs(A, B) → x ∈ A → apply(f, x) ∈ B`!
    fn complete_subst_from_facts(
        &self,
        init: Vec<Option<CanonicalTerm<GlobalId>>>,
        candidates: &mut RuleCandidates<'_>,
        budget: &mut SearchBudget<'_>,
    ) {
        let compiled = candidates.rule;
        let cap = candidates.cap;
        let k = compiled.binder_types.len();
        let mut work = vec![(init, false)];
        while let Some((subst, mut deferred)) = work.pop() {
            if candidates.rows.len() >= cap || !budget.charge_inspection() {
                break;
            }
            if subst.iter().all(Option::is_some) {
                let full: Vec<CanonicalTerm<GlobalId>> =
                    subst.into_iter().map(Option::unwrap).collect();
                if !candidates.rows.contains(&full) {
                    candidates.rows.push(full);
                }
                continue;
            }
            // Preserve the first partial row on this path whose remaining
            // parameters can come from whole premises. Its exact descendants
            // still run first, with no change to join order or inspection caps.
            if !deferred
                && candidates.pending.len() < cap
                && ScopeSupport::can_complete(compiled, &subst)
            {
                candidates.pending.push_back(subst.clone());
                deferred = true;
            }
            // Pick the premise leaf that introduces at least one unbound slot and has the
            // smallest candidate fact bucket (MRV / most-constrained-variable heuristic).
            let mut best: Option<(usize, Vec<usize>)> = None;
            for (li, leaf) in compiled.premise_leaves.iter().enumerate() {
                let binds_new = leaf.free_slots.iter().any(|&s| subst[s].is_none());
                if !binds_new {
                    continue;
                }
                let cands = self.candidate_fact_indices(leaf.head, leaf.shape);
                if cands.is_empty() {
                    continue;
                }
                if best.as_ref().is_none_or(|(_, bc)| cands.len() < bc.len()) {
                    best = Some((li, cands));
                }
            }
            let Some((leaf_idx, cand_facts)) = best else {
                continue;
            };
            let pat = &compiled.premise_leaves[leaf_idx].formula;
            let mut matched_any = 0usize;
            for f_idx in cand_facts {
                if matched_any >= cap || !budget.charge_inspection() {
                    break;
                }
                let mut next = subst.clone();
                if match_pattern_mod_eq(pat, &self.facts[f_idx].0, k, &self.eq, &mut next) {
                    matched_any += 1;
                    work.push((next, deferred));
                }
            }
        }
    }

    fn candidate_fact_indices(
        &self,
        head: Option<RichHeadKey>,
        shape: ResidualShape,
    ) -> Vec<usize> {
        match head {
            Some(RichHeadKey::PosMemberWildcard) => self.member_facts.clone(),
            Some(RichHeadKey::PosMember(gid)) => {
                // Include matching `PosMember(gid)` AND any membership whose target has a supplied alias!
                if self.eq.is_empty() {
                    self.facts_by_head
                        .get(&RichHeadKey::PosMember(gid))
                        .cloned()
                        .unwrap_or_default()
                } else {
                    self.member_facts.clone()
                }
            }
            Some(RichHeadKey::NegMemberWildcard) | Some(RichHeadKey::NegMember(_)) => {
                let mut out = Vec::new();
                for (k, v) in &self.facts_by_head {
                    if matches!(
                        k,
                        RichHeadKey::NegMember(_) | RichHeadKey::NegMemberWildcard
                    ) {
                        out.extend(v.iter().copied());
                    }
                }
                out
            }
            Some(h) => self.facts_by_head.get(&h).cloned().unwrap_or_default(),
            None => self.facts_by_shape.get(&shape).cloned().unwrap_or_default(),
        }
    }
}

/// No product of the input domain is built when an exact match succeeds.
/// Retain visited rows to avoid retrying them via a second discovery route.
struct RuleCandidates<'a> {
    rule: &'a CompiledRuleData,
    rows: Vec<Vec<CanonicalTerm<GlobalId>>>,
    cap: usize,
    pending: VecDeque<Vec<Option<CanonicalTerm<GlobalId>>>>,
    cursor: usize,
}

impl RuleCandidates<'_> {
    fn next(
        &mut self,
        env: &ScopeEnv<'_, '_>,
        budget: &mut SearchBudget<'_>,
    ) -> Option<&[CanonicalTerm<GlobalId>]> {
        loop {
            while self.cursor == self.rows.len() && self.rows.len() < self.cap {
                let initial = self.pending.pop_front()?;
                env.support.complete(
                    env.pctx,
                    self.rule,
                    &initial,
                    &mut self.rows,
                    self.cap,
                    budget,
                );
            }
            let index = self.cursor;
            let row = self.rows.get(index)?;
            self.cursor += 1;
            if !budget.charge_inspection() {
                return None;
            }
            // Fast path for first-order set operands. The instantiated
            // telescope is checked again before replay.
            if row.iter().zip(&self.rule.binder_types).all(|(t, ty)| {
                (*ty == CoreType::Set && !contains_lambda(t))
                    || env.pctx.scoped_term(t).is_ok_and(|sc| sc.core_type() == ty)
            }) {
                return Some(&self.rows[index]);
            }
        }
    }
}

enum RuleSource<'a> {
    Global(&'a FrozenCheckedCore<GlobalId>),
    Scoped(RecipeId, Option<bool>),
}

fn heads_compatible(goal: RichHeadKey, branch: RichHeadKey) -> bool {
    goal == branch
        || matches!(
            (goal, branch),
            (RichHeadKey::PosMember(_), RichHeadKey::PosMemberWildcard)
                | (RichHeadKey::NegMember(_), RichHeadKey::NegMemberWildcard)
        )
}

/// Iterative first-order exact pattern matching (under `inner_depth` local binders).
pub fn match_pattern_exact(
    pat: &CanonicalTerm<GlobalId>,
    term: &CanonicalTerm<GlobalId>,
    arity: usize,
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
) -> bool {
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> =
        vec![(pat, term, 0)];
    let mut seen: Option<HashSet<(usize, usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((p, t, depth)) = stack.pop() {
        steps += 1;
        if steps > 32
            && !seen.get_or_insert_with(HashSet::new).insert((
                p as *const CanonicalTerm<GlobalId> as usize,
                t as *const CanonicalTerm<GlobalId> as usize,
                depth,
            ))
        {
            continue;
        }
        match p {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    if t != p {
                        return false;
                    }
                } else {
                    let rel = *ix - depth;
                    if rel < arity {
                        let slot = arity - 1 - rel;
                        let candidate = if depth == 0 {
                            t.clone()
                        } else {
                            let Some(unshifted) = unshift_closed(t, depth) else {
                                return false;
                            };
                            unshifted
                        };
                        match &subst[slot] {
                            Some(existing) if *existing != candidate => return false,
                            Some(_) => {}
                            None => subst[slot] = Some(candidate),
                        }
                    } else if let CanonicalTerm::Bound(t_ix) = t {
                        // Free ambient variable inside a `ScopedRule`!
                        if *t_ix != *ix - arity {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
            }
            CanonicalTerm::App(pf, pa) => {
                let CanonicalTerm::App(tf, ta) = t else {
                    return false;
                };
                stack.push((pa.as_ref(), ta.as_ref(), depth));
                stack.push((pf.as_ref(), tf.as_ref(), depth));
            }
            CanonicalTerm::Not(pp) => {
                let CanonicalTerm::Not(tp) = t else {
                    return false;
                };
                stack.push((pp.as_ref(), tp.as_ref(), depth));
            }
            CanonicalTerm::And(pl, pr) => {
                let CanonicalTerm::And(tl, tr) = t else {
                    return false;
                };
                stack.push((pr.as_ref(), tr.as_ref(), depth));
                stack.push((pl.as_ref(), tl.as_ref(), depth));
            }
            CanonicalTerm::Or(pl, pr) => {
                let CanonicalTerm::Or(tl, tr) = t else {
                    return false;
                };
                stack.push((pr.as_ref(), tr.as_ref(), depth));
                stack.push((pl.as_ref(), tl.as_ref(), depth));
            }
            CanonicalTerm::Imp(pl, pr) => {
                let CanonicalTerm::Imp(tl, tr) = t else {
                    return false;
                };
                stack.push((pr.as_ref(), tr.as_ref(), depth));
                stack.push((pl.as_ref(), tl.as_ref(), depth));
            }
            CanonicalTerm::Eq(pty, pl, pr) => {
                let CanonicalTerm::Eq(tty, tl, tr) = t else {
                    return false;
                };
                if pty != tty {
                    return false;
                }
                stack.push((pr.as_ref(), tr.as_ref(), depth));
                stack.push((pl.as_ref(), tl.as_ref(), depth));
            }
            CanonicalTerm::Lam(pty, pb) => {
                let CanonicalTerm::Lam(tty, tb) = t else {
                    return false;
                };
                if pty != tty {
                    return false;
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Forall(pty, pb) => {
                let CanonicalTerm::Forall(tty, tb) = t else {
                    return false;
                };
                if pty != tty {
                    return false;
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Exists(pty, pb) => {
                let CanonicalTerm::Exists(tty, tb) = t else {
                    return false;
                };
                if pty != tty {
                    return false;
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {
                if p != t {
                    return false;
                }
            }
        }
    }
    true
}

/// First-order pattern matching modulo supplied `EqualityIndex` (at `depth == 0`):
/// - Repeated occurrences of the same slot succeed if `eq.directly_equal(existing, candidate)`.
/// - A compound pattern `f(p1..pk)` matches a variable alias `t` when `t`'s equivalence class
///   contains a term `f(t1..tk)` (e.g. `Let p = (x, y)` matching `(a, b)` or `Let T = rtc(X, R)`!).
fn match_pattern_mod_eq(
    pat: &CanonicalTerm<GlobalId>,
    term: &CanonicalTerm<GlobalId>,
    arity: usize,
    eq: &EqualityIndex,
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
) -> bool {
    if eq.is_empty() {
        return match_pattern_exact(pat, term, arity, subst);
    }
    #[allow(clippy::too_many_arguments)]
    fn rec<'a>(
        p: &CanonicalTerm<GlobalId>,
        t: &'a CanonicalTerm<GlobalId>,
        depth: usize,
        arity: usize,
        eq: &'a EqualityIndex,
        subst: &mut [Option<CanonicalTerm<GlobalId>>],
        fuel: &mut usize,
        rec_depth: usize,
    ) -> bool {
        if *fuel == 0 || rec_depth >= 64 {
            *fuel = 0;
            return false;
        }
        *fuel -= 1;
        match p {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    return t == p;
                }
                let rel = *ix - depth;
                if rel < arity {
                    let slot = arity - 1 - rel;
                    let candidate = if depth == 0 {
                        t.clone()
                    } else {
                        let Some(u) = unshift_closed(t, depth) else {
                            return false;
                        };
                        u
                    };
                    match &subst[slot] {
                        Some(existing) => {
                            *existing == candidate
                                || (depth == 0 && eq.directly_equal(existing, &candidate))
                        }
                        None => {
                            subst[slot] = Some(candidate);
                            true
                        }
                    }
                } else if let CanonicalTerm::Bound(t_ix) = t {
                    *t_ix == *ix - arity
                        || (depth == 0 && eq.directly_equal(&CanonicalTerm::Bound(*ix - arity), t))
                } else {
                    depth == 0 && eq.directly_equal(&CanonicalTerm::Bound(*ix - arity), t)
                }
            }
            CanonicalTerm::App(pf, pa) => {
                let saved = subst.to_vec();
                if let CanonicalTerm::App(tf, ta) = t {
                    if rec(pf, tf, depth, arity, eq, subst, fuel, rec_depth + 1)
                        && rec(pa, ta, depth, arity, eq, subst, fuel, rec_depth + 1)
                    {
                        return true;
                    }
                    subst.clone_from_slice(&saved);
                }
                if depth == 0 {
                    for alt in eq.class_terms(t).into_iter().skip(1).take(6) {
                        if let CanonicalTerm::App(tf, ta) = alt {
                            if rec(pf, tf, 0, arity, eq, subst, fuel, rec_depth + 1)
                                && rec(pa, ta, 0, arity, eq, subst, fuel, rec_depth + 1)
                            {
                                return true;
                            }
                            subst.clone_from_slice(&saved);
                        }
                    }
                }
                false
            }
            CanonicalTerm::Not(pp) => {
                matches!(t, CanonicalTerm::Not(tp) if rec(pp, tp, depth, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::And(pl, pr) => {
                matches!(t, CanonicalTerm::And(tl, tr)
                    if rec(pl, tl, depth, arity, eq, subst, fuel, rec_depth + 1)
                    && rec(pr, tr, depth, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Or(pl, pr) => {
                matches!(t, CanonicalTerm::Or(tl, tr)
                    if rec(pl, tl, depth, arity, eq, subst, fuel, rec_depth + 1)
                    && rec(pr, tr, depth, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Imp(pl, pr) => {
                matches!(t, CanonicalTerm::Imp(tl, tr)
                    if rec(pl, tl, depth, arity, eq, subst, fuel, rec_depth + 1)
                    && rec(pr, tr, depth, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Eq(pty, pl, pr) => {
                matches!(t, CanonicalTerm::Eq(tty, tl, tr)
                    if pty == tty
                    && rec(pl, tl, depth, arity, eq, subst, fuel, rec_depth + 1)
                    && rec(pr, tr, depth, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Lam(pty, pb) => {
                matches!(t, CanonicalTerm::Lam(tty, tb) if pty == tty && rec(pb, tb, depth + 1, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Forall(pty, pb) => {
                matches!(t, CanonicalTerm::Forall(tty, tb) if pty == tty && rec(pb, tb, depth + 1, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Exists(pty, pb) => {
                matches!(t, CanonicalTerm::Exists(tty, tb) if pty == tty && rec(pb, tb, depth + 1, arity, eq, subst, fuel, rec_depth + 1))
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_) => p == t || (depth == 0 && eq.directly_equal(p, t)),
            CanonicalTerm::LogicalSelect(_) | CanonicalTerm::Falsum | CanonicalTerm::Truth => {
                p == t
            }
        }
    }
    // Fall back safely to iterative exact match when pattern is very deep.
    let mut fuel = 1_024usize;
    let saved = subst.to_vec();
    if rec(pat, term, 0, arity, eq, subst, &mut fuel, 0) {
        return true;
    }
    subst.clone_from_slice(&saved);
    if fuel == 0 {
        return match_pattern_exact(pat, term, arity, subst);
    }
    false
}

/// Iteratively unshift `term` down by `drop_binders` iff no free `Bound(i)` has `i < drop_binders`.
#[inline]
fn unshift_closed(
    root: &CanonicalTerm<GlobalId>,
    drop_binders: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    crate::elaboration::unshift_canonical_dag(root, drop_binders, 0, None)
}

/// Iterative capped AST node count for bounding backward-chained subgoal growth
/// (matching Haskell `Notion/Evaluation.hs:707` `symbolicSupportMaximumTermSize`).
fn term_node_size_capped(root: &CanonicalTerm<GlobalId>, cap: usize) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(t) = stack.pop() {
        count += 1;
        if count >= cap {
            return cap;
        }
        match t {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => {
                stack.push(a);
            }
            _ => {}
        }
    }
    count
}
