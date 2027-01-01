//! Two-phase cooperative focused natural-deduction + resumable certified `Refutation` driver
//! (`Felix.Checking.Obvious.Driver`).
//!
//! Strictly mirrors Haskell `Obvious`:
//! - **Zero** implicit `SetExtensionality` or `OrderedPairInjective` injection (only
//!   `PropositionalExtensionality` is used as a foundation axiom, per `Driver.hs:3463`!).
//! - `MembershipExtensionality(1)` recognizes ONLY a supplied/cited extensionality theorem
//!   schema `∀A, B:Set. (∀x. x ∈ A → x ∈ B) → (∀x. x ∈ B → x ∈ A) → A = B` (`Driver.hs:10999-11024`).
//! - `ExistingWitnesses(4, 32)` with `WitnessEqualities` hint extraction (`x = t` / `t = x`
//!   inside `∧`/`∨`/`→` bodies) + higher-order witness terms (`Set → Set`, `Prop`, etc.).
//! - `SuppliedExistentials(2)` opening existential hypotheses with nominal origin dedup.
//! - `ExistingPremiseQueries(2)` discharging boolean/equational theorem premises via read-only
//!   ground `RefutationSession` queries.
//! - `EndpointApplications(16)` rewriting equality endpoints and matching modulo equality.
//! - `HintedUniversals(32, 128)` with 4:1 hint/fallback fairness inside `RefutationSession`.
//! - `DefinitionCatalogue` across all 5 `RootObservation` slots (`Predicate`, `Membership`,
//!   `EqualityLeft`, `EqualityRight`, `PredicateArgument`), `Pointwise`/`Exact`/`Membership`
//!   specialization, lazy fact publication into live `RefutationSession` via `resume_with_input`.
//! - Native `MustUseCanonicalDefinition` enforcement (`by definition`).
//! - Iterative conjunction decomposition & DAG-memoized checks safe on 512 KiB Windows stacks.

use std::collections::{HashMap, HashSet};

use felix_core::{
    instantiate_canonical, open_scoped_exists, open_scoped_forall, open_scoped_implication,
    split_scoped_conjunction, split_scoped_disjunction, split_scoped_equality,
    split_scoped_negation, CanonicalTerm, CoreIntrinsicTag, CoreType, FoundationAxiomTag,
    FrozenCheckedCore, ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    disjunction_left_proof, disjunction_right_proof, equality_congruence_lambda_proof,
    equality_modus_ponens_proof, equality_reflexivity_proof, existential_elimination_proof,
    existential_introduction_proof, falsum_elimination_proof, forall_elimination_proof,
    forall_introduction_proof, foundation_proof, hypothesis_proof, implication_elimination_proof,
    implication_introduction_proof, imported_proof, negation_elimination_proof,
    negation_introduction_proof, truth_introduction_proof, BuiltProof, ConversionPool,
    HypothesisIx, ImportIx, ProofContext,
};

use crate::identity::GlobalId;
use crate::notion::{prove_by_notion_auto_import_budgeted_with_pool, NotionRegistry};

use super::conversion::{try_convert_proof, try_residualize_head};
use super::definitions::{
    collect_nested_defined_terms, lift_observation_prop_eq, observe_proposition_roots,
    transport_prop_proof, DefinitionCatalogue, RootObservation,
};
use super::match_term::{compile_projected_rules, EliminationStep};
use super::observations::RuleTrace;
use super::refutation::{RefutationInput, RefutationLimits, RefutationProgress, RefutationSession};
use super::template::{instantiate_slots, match_template_exactly, terms_equal_shifted_charged};
use super::{
    AutoImports, EndpointPolicy, ExistentialPolicy, ExtensionalityPolicy, ObviousBudget,
    ObviousError, ObviousLimit, ObviousRequest, ObviousRunReport, ObviousStatistics,
    PremiseQueryPolicy, ProofRequirement, SearchPolicy, SearchRequest, WitnessPolicy,
};

mod cooperative;
mod equality;
mod evidence;
mod existentials;
mod focused;
mod relevance;
mod rules;
mod unfolding;

use evidence::{try_attach_root_definition_evidence, try_direct_hit, try_direct_hit_unfolded_hyp};
use focused::prove_focused_body;

/// Quantum of tableau steps per cooperative handoff (`Obvious/Driver.hs`).
const REFUTATION_QUANTUM: usize = 512;

/// Maximum focused recursion nesting (iterative conjunction handles arbitrary width!).
const MAX_FOCUSED_DEPTH: usize = 64;

struct DriverState<'a> {
    pool: ConversionPool,
    focused_work: usize,
    refutation_work: usize,
    budget: ObviousBudget,
    policy: SearchPolicy,
    requirement: ProofRequirement,
    cited_imports: &'a [(ImportIx, FrozenCheckedCore<GlobalId>)],
    defs: DefinitionCatalogue,
    notions: Option<&'a NotionRegistry>,
    auto_imports: Option<&'a mut dyn AutoImports>,
    /// Policy remaining allowances (request-wide, monotonic).
    witness_attempts_rem: usize,
    witness_prefix_cap: usize,
    premise_queries_rem: usize,
    existential_openings_rem: usize,
    extensionality_rem: usize,
    endpoint_apps_rem: usize,
    hyp_unfolds_rem: usize,
    notion_calls_rem: usize,
    /// Monotonic stats.
    stats: ObviousStatistics,
    /// Cycle-prevention stack of unfolded `(binder_depth, goal_term)`.
    unfolded_goals: Vec<(usize, CanonicalTerm<GlobalId>)>,
    /// Nominal existential origins already opened `(binder_depth, exists_term)`.
    opened_existentials: Vec<(usize, CanonicalTerm<GlobalId>)>,
    /// True if a valid non-canonical proof was found while `requirement == MustUseCanonicalDefinition`.
    saw_non_canonical_proof: bool,
    /// Best structured failure observed so far (e.g. `AntecedentUnavailable` beats generic `NoMatchingConclusion`).
    best_failure: Option<ObviousError>,
    /// Display-only observations, never consulted by search or replay.
    trace: Option<&'a mut RuleTrace>,
    /// Active backward-chaining guard stack `(binder_depth, hyp_count, goal_term)` preventing
    /// rule loops while still allowing `try_focused_unfold_hypothesis` (which adds hypotheses at
    /// the same `binder_depth`!) to re-enter `prove_focused` cleanly!
    active_goals: Vec<(usize, usize, CanonicalTerm<GlobalId>)>,
    /// Per-request cache of `compile_projected_rules_with_unsplit(term, 48)` avoiding
    /// repeated rule recompilation across recursive `prove_focused` frames (`R15-G7-P1-7`).
    compiled_rule_cache:
        HashMap<CanonicalTerm<GlobalId>, std::sync::Arc<[super::match_term::CompiledRule]>>,
}

#[derive(Clone, Copy, Default)]
struct BudgetSlice {
    focused: Option<usize>,
    refutation: Option<usize>,
    pool: Option<u64>,
    witnesses: Option<usize>,
    premise_queries: Option<usize>,
    existentials: Option<usize>,
    extensionality: Option<usize>,
    hyp_unfolds: Option<usize>,
    endpoints: Option<usize>,
    truncate_guards: bool,
}

impl<'a> DriverState<'a> {
    fn new(req: SearchRequest<'a>) -> Self {
        let (witness_prefix_cap, witness_attempts_rem) = match req.policy.witnesses {
            WitnessPolicy::Disabled => (0, 0),
            WitnessPolicy::Existing {
                per_obligation,
                request_attempts,
            } => (per_obligation, request_attempts),
        };
        let premise_queries_rem = match req.policy.premise_queries {
            PremiseQueryPolicy::Disabled => 0,
            PremiseQueryPolicy::Existing(n) => n,
        };
        let existential_openings_rem = match req.policy.existentials {
            ExistentialPolicy::Disabled => 0,
            ExistentialPolicy::Supplied(n) => n,
        };
        let extensionality_rem = match req.policy.extensionality {
            ExtensionalityPolicy::Disabled => 0,
            ExtensionalityPolicy::Membership(n) => n,
        };
        let endpoint_apps_rem = match req.policy.endpoints {
            EndpointPolicy::Disabled => 0,
            EndpointPolicy::Applications(n) => n,
        };
        let defs = DefinitionCatalogue::from_map_and_locals(
            req.ctx,
            req.definition_map,
            req.definition_views,
            req.local_def_outer_positions,
        );
        Self {
            pool: req.budget.conversion_pool,
            focused_work: req.budget.focused_work_limit,
            refutation_work: req.budget.refutation_work_limit,
            budget: req.budget,
            policy: req.policy,
            requirement: req.requirement,
            cited_imports: req.imports,
            defs,
            notions: req.notions,
            auto_imports: req.auto_imports,
            witness_attempts_rem,
            witness_prefix_cap,
            premise_queries_rem,
            existential_openings_rem,
            extensionality_rem,
            endpoint_apps_rem,
            hyp_unfolds_rem: 4,
            notion_calls_rem: if req.notions.is_some() { 8 } else { 0 },
            stats: ObviousStatistics::default(),
            unfolded_goals: Vec::new(),
            opened_existentials: Vec::new(),
            saw_non_canonical_proof: false,
            best_failure: None,
            trace: None,
            active_goals: Vec::new(),
            compiled_rule_cache: HashMap::new(),
        }
    }

    /// Execute `f` inside a capped monotonic budget slice, debiting exact work spent
    /// and never refunding consumed request-wide counters (`R15-G3-P2-3`, `R15-G7-P2-9`).
    fn with_budget_slice<T>(&mut self, slice: BudgetSlice, f: impl FnOnce(&mut Self) -> T) -> T {
        let full_fw = self.focused_work;
        let full_rw = self.refutation_work;
        let full_cp = self.pool.amount();
        let full_wit = self.witness_attempts_rem;
        let full_pq = self.premise_queries_rem;
        let full_ex = self.existential_openings_rem;
        let full_ext = self.extensionality_rem;
        let full_hu = self.hyp_unfolds_rem;
        let full_ep = self.endpoint_apps_rem;

        let cap_fw = slice.focused.map(|c| full_fw.min(c)).unwrap_or(full_fw);
        let cap_rw = slice.refutation.map(|c| full_rw.min(c)).unwrap_or(full_rw);
        let cap_cp = slice.pool.map(|c| full_cp.min(c)).unwrap_or(full_cp);
        let cap_wit = slice.witnesses.map(|c| full_wit.min(c)).unwrap_or(full_wit);
        let cap_pq = slice
            .premise_queries
            .map(|c| full_pq.min(c))
            .unwrap_or(full_pq);
        let cap_ex = slice
            .existentials
            .map(|c| full_ex.min(c))
            .unwrap_or(full_ex);
        let cap_ext = slice
            .extensionality
            .map(|c| full_ext.min(c))
            .unwrap_or(full_ext);
        let cap_hu = slice.hyp_unfolds.map(|c| full_hu.min(c)).unwrap_or(full_hu);
        let cap_ep = slice.endpoints.map(|c| full_ep.min(c)).unwrap_or(full_ep);

        let saved_ug = self.unfolded_goals.len();
        let saved_oe = self.opened_existentials.len();
        let saved_ag = self.active_goals.len();

        self.focused_work = cap_fw;
        self.refutation_work = cap_rw;
        self.pool = ConversionPool::new(cap_cp);
        self.witness_attempts_rem = cap_wit;
        self.premise_queries_rem = cap_pq;
        self.existential_openings_rem = cap_ex;
        self.extensionality_rem = cap_ext;
        self.hyp_unfolds_rem = cap_hu;
        self.endpoint_apps_rem = cap_ep;

        let out = f(self);

        self.focused_work = full_fw.saturating_sub(cap_fw.saturating_sub(self.focused_work));
        self.refutation_work = full_rw.saturating_sub(cap_rw.saturating_sub(self.refutation_work));
        self.pool =
            ConversionPool::new(full_cp.saturating_sub(cap_cp.saturating_sub(self.pool.amount())));
        self.witness_attempts_rem =
            full_wit.saturating_sub(cap_wit.saturating_sub(self.witness_attempts_rem));
        self.premise_queries_rem =
            full_pq.saturating_sub(cap_pq.saturating_sub(self.premise_queries_rem));
        self.existential_openings_rem =
            full_ex.saturating_sub(cap_ex.saturating_sub(self.existential_openings_rem));
        self.extensionality_rem =
            full_ext.saturating_sub(cap_ext.saturating_sub(self.extensionality_rem));
        self.hyp_unfolds_rem = full_hu.saturating_sub(cap_hu.saturating_sub(self.hyp_unfolds_rem));
        self.endpoint_apps_rem =
            full_ep.saturating_sub(cap_ep.saturating_sub(self.endpoint_apps_rem));
        if slice.truncate_guards {
            self.unfolded_goals.truncate(saved_ug);
            self.opened_existentials.truncate(saved_oe);
            self.active_goals.truncate(saved_ag);
        }
        out
    }

    #[inline]
    fn commit_focused(&mut self, remaining_after: usize) {
        self.stats.focused_work_consumed += self.focused_work.saturating_sub(remaining_after);
        self.focused_work = remaining_after;
    }

    /// Returns `true` iff `err` reflects global exhaustion of `self`'s remaining budget
    /// (rather than merely hitting a local probe slice cap).
    fn is_global_exhaustion(&self, err: &ObviousError) -> bool {
        match err {
            ObviousError::ResourceExhausted(ObviousLimit::FocusedWorkLimit) => {
                self.focused_work == 0
            }
            ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit) => {
                self.refutation_work == 0
            }
            ObviousError::ResourceExhausted(ObviousLimit::ConversionPoolLimit) => {
                self.pool.amount() == 0
            }
            ObviousError::ResourceExhausted(ObviousLimit::ConversionOperationLimit) => true,
            _ => false,
        }
    }

    fn compiled_rules_cached(
        &mut self,
        sterm: &CanonicalTerm<GlobalId>,
    ) -> std::sync::Arc<[super::match_term::CompiledRule]> {
        if let Some(cached) = self.compiled_rule_cache.get(sterm) {
            return std::sync::Arc::clone(cached);
        }
        let compiled: std::sync::Arc<[super::match_term::CompiledRule]> =
            super::match_term::compile_projected_rules_with_unsplit(sterm, 48).into();
        if self.compiled_rule_cache.len() < 1024 {
            self.compiled_rule_cache
                .insert(sterm.clone(), std::sync::Arc::clone(&compiled));
        }
        compiled
    }

    #[inline]
    fn try_eq_sym(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        eq_pf: BuiltProof<GlobalId>,
    ) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
        match super::conversion::eq_sym_metered(
            ctx,
            &mut self.pool,
            &mut self.stats.conversion_work_consumed,
            eq_pf,
        ) {
            Ok(p) => Ok(Some(p)),
            Err(e) if e.is_work_exhausted() => Err(e),
            Err(_) => Ok(None),
        }
    }

    fn try_eq_trans(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        eq_ab: BuiltProof<GlobalId>,
        eq_bc: BuiltProof<GlobalId>,
    ) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
        match super::conversion::eq_trans_metered(
            ctx,
            &mut self.pool,
            &mut self.stats.conversion_work_consumed,
            eq_ab,
            eq_bc,
        ) {
            Ok(p) => Ok(Some(p)),
            Err(e) if e.is_work_exhausted() => Err(e),
            Err(_) => Ok(None),
        }
    }

    fn charge_focused(&mut self) -> Result<(), ObviousError> {
        if self.focused_work == 0 {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::FocusedWorkLimit,
            ));
        }
        self.focused_work -= 1;
        self.stats.focused_work_consumed += 1;
        Ok(())
    }

    #[inline]
    fn note_failure(&mut self, err: ObviousError) {
        match (&self.best_failure, &err) {
            (None, _) => self.best_failure = Some(err),
            (
                Some(ObviousError::NoMatchingConclusion | ObviousError::RefutationSaturated),
                ObviousError::AntecedentUnavailable
                | ObviousError::UndeterminedParameter(_)
                | ObviousError::CanonicalDefinitionEvidenceRequired,
            ) => self.best_failure = Some(err),
            _ => {}
        }
    }

    #[inline]
    fn auto_len(&self) -> usize {
        self.auto_imports.as_deref().map_or(0, |buf| buf.len())
    }

    fn specialize_for_observation(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        obs: &RootObservation,
        work: &mut usize,
    ) -> Result<Vec<(super::DefinitionViewKind, BuiltProof<GlobalId>)>, ObviousError> {
        self.defs.specialize_for_observation_inner(
            ctx,
            obs,
            &mut self.auto_imports,
            self.cited_imports,
            &mut self.pool,
            &mut self.stats.conversion_work_consumed,
            work,
            false,
        )
    }

    #[inline]
    fn truncate_auto(&mut self, len: usize) {
        if let Some(buf) = self.auto_imports.as_deref_mut() {
            buf.truncate(len);
        }
    }

    fn proof_satisfies_requirement(
        &self,
        ctx: &ProofContext<GlobalId>,
        proof: &BuiltProof<GlobalId>,
        require_canon: bool,
    ) -> bool {
        if !require_canon {
            return true;
        }
        self.defs.proof_uses_canonical(
            proof,
            self.cited_imports,
            self.auto_imports.as_deref().map(|buf| &buf[..]),
            ctx.hypotheses().len(),
        )
    }

    fn goal_already_unfolded(
        &mut self,
        depth: usize,
        term: &CanonicalTerm<GlobalId>,
    ) -> Result<bool, ObviousError> {
        for i in 0..self.unfolded_goals.len() {
            let (d, ref prev) = self.unfolded_goals[i];
            if d <= depth {
                let mut w = self.focused_work;
                let eq_res = terms_equal_shifted_charged(
                    prev,
                    depth - d,
                    term,
                    &mut w,
                    ObviousLimit::FocusedWorkLimit,
                );
                self.commit_focused(w);
                let eq = eq_res?;
                if eq {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn goal_is_active(
        &mut self,
        depth: usize,
        hyp_count: usize,
        term: &CanonicalTerm<GlobalId>,
    ) -> Result<bool, ObviousError> {
        for i in 0..self.active_goals.len() {
            let (d, h, ref prev) = self.active_goals[i];
            if d == depth && h == hyp_count && prev == term {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn existential_already_opened(
        &mut self,
        depth: usize,
        term: &CanonicalTerm<GlobalId>,
    ) -> Result<bool, ObviousError> {
        for i in 0..self.opened_existentials.len() {
            let (d, ref prev) = self.opened_existentials[i];
            if d <= depth {
                let mut w = self.focused_work;
                let eq_res = terms_equal_shifted_charged(
                    prev,
                    depth - d,
                    term,
                    &mut w,
                    ObviousLimit::FocusedWorkLimit,
                );
                self.commit_focused(w);
                let eq = eq_res?;
                if eq {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// Run the full two-phase `Obvious` prover and return both result and `ObviousStatistics`.
pub fn run_obvious(req: ObviousRequest<'_>) -> ObviousRunReport {
    run_with_trace(
        ObviousRequest {
            auto_imports: req.auto_imports.map(|buf| buf as &mut dyn AutoImports),
            ctx: req.ctx,
            imports: req.imports,
            definition_map: req.definition_map,
            definition_views: req.definition_views,
            local_def_outer_positions: req.local_def_outer_positions,
            notions: req.notions,
            goal: req.goal,
            requirement: req.requirement,
            budget: req.budget,
            policy: req.policy,
            max_depth: req.max_depth,
        },
        None,
    )
}

pub(crate) fn run_with_trace<'a>(
    req: SearchRequest<'a>,
    trace: Option<&'a mut RuleTrace>,
) -> ObviousRunReport {
    crate::proof_archive::local::note_search();
    let ctx = req.ctx;
    let goal = req.goal;
    let max_depth = req.max_depth.min(MAX_FOCUSED_DEPTH);
    if *goal.core_type() != CoreType::Prop {
        return ObviousRunReport {
            result: Err(ObviousError::MalformedInput(
                "obvious target is not a proposition",
            )),
            statistics: ObviousStatistics::default(),
            remaining_pool: req.budget.conversion_pool,
        };
    }
    if let Some(ai) = req.auto_imports.as_deref() {
        for (ix, fact) in req.imports {
            if ai.get(ix.0) != Some(fact) {
                return ObviousRunReport {
                    result: Err(ObviousError::MalformedInput(
                        "imports must match pre-registered indices in auto_imports",
                    )),
                    statistics: ObviousStatistics::default(),
                    remaining_pool: req.budget.conversion_pool,
                };
            }
        }
    }
    let mut st = DriverState::new(req);
    st.trace = trace;
    let saved_auto = st.auto_len();
    let res = solve_root(&mut st, ctx, goal, max_depth);
    let final_res = match res {
        Ok(Some(pf)) => Ok(pf),
        Ok(None) => {
            st.truncate_auto(saved_auto);
            if st.requirement == ProofRequirement::MustUseCanonicalDefinition
                && st.saw_non_canonical_proof
            {
                Err(ObviousError::CanonicalDefinitionEvidenceRequired)
            } else if let Some(best) = st.best_failure.take() {
                Err(best)
            } else if *goal.term() == CanonicalTerm::Falsum {
                Err(ObviousError::FalsityPairUnavailable)
            } else {
                Err(ObviousError::NoMatchingConclusion)
            }
        }
        Err(e) => {
            st.truncate_auto(saved_auto);
            Err(e)
        }
    };
    ObviousRunReport {
        result: final_res,
        statistics: st.stats,
        remaining_pool: st.pool,
    }
}

fn solve_root(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let need_canon = st.requirement == ProofRequirement::MustUseCanonicalDefinition;
    if let Some(p) = try_direct_hit(st, ctx, goal, need_canon)? {
        return Ok(Some(p));
    }
    // Phase 1: run pure focused ND + local alpha/CC + goal/hyp definition unfolding
    // (`allow_refutation = false`) inside a bounded mini-slice for BOTH `AnyObviousProof`
    // AND `MustUseCanonicalDefinition` (`by definition`, e.g. `commutative_ring_intro`!).
    // Mirrors Haskell `Obvious/Driver.hs` two-phase scheduling so simple goals
    // can close without sending the entire structure to the refutation tableau.
    let saved_auto = st.auto_len();
    // Mirror Haskell `portionPolicy` (`Driver.hs:1247-1316`): grant Phase 1 up to `total / 2`
    // of request-wide `witnesses`/`extensionality`/`endpoints`, and reserve the tight
    // `ExistingPremiseQueries(2)` and `SuppliedExistentials(2)` budgets strictly for Phase 2
    // (`Some(0)` here) so Phase 1's zero-refutation fast pass never burns 1 of 2 openings needed
    // for a nested `∃x. ∃y. ...` elimination while staying strictly monotonic (`R15-G3-P2-6`).
    let p1_slice = BudgetSlice {
        focused: Some(32_768),
        refutation: Some(32_768),
        pool: Some((st.pool.amount() / 10).min(4_000_000)),
        witnesses: Some(st.witness_attempts_rem / 2),
        premise_queries: Some(0),
        existentials: Some(0),
        extensionality: Some(st.extensionality_rem / 2),
        endpoints: Some(st.endpoint_apps_rem / 2),
        ..Default::default()
    };
    let p1_res = st.with_budget_slice(p1_slice, |st| {
        prove_focused(st, ctx, goal, max_depth, 0, false, need_canon)
    });
    match p1_res {
        Ok(Some(p)) => {
            if !need_canon || st.proof_satisfies_requirement(ctx, &p, true) {
                return Ok(Some(p));
            }
            st.saw_non_canonical_proof = true;
        }
        Err(e) if st.is_global_exhaustion(&e) => return Err(e),
        Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {}
        Err(e) => return Err(e),
    }
    let p1_saw_non_canon = st.saw_non_canonical_proof;
    st.truncate_auto(saved_auto);
    st.unfolded_goals.clear();
    st.opened_existentials.clear();
    st.active_goals.clear();
    st.best_failure = None;
    // Keep all 6 request-wide `SearchPolicy` counters strictly monotonic across Phase 1 -> 2
    // (`R15-G3-P2-6`; `premise_queries_rem` was sliced to 0 so `with_budget_slice` preserved it).
    st.saw_non_canonical_proof = p1_saw_non_canon;

    if !need_canon {
        return prove_focused(st, ctx, goal, max_depth, 0, true, false);
    }

    // `MustUseCanonicalDefinition` (`by definition`) Phase 2:
    // Try full focused + refutation search requiring canonical evidence.
    let saved = st.auto_len();
    if let Some(p) = prove_focused(st, ctx, goal, max_depth, 0, true, true)? {
        if st.proof_satisfies_requirement(ctx, &p, true) {
            return Ok(Some(p));
        }
        st.saw_non_canonical_proof = true;
    }
    st.truncate_auto(saved);

    // 3. Haskell `Obvious/Driver.hs:5726-5735, 6944-6965`: if a non-canonical proof exists
    //    (e.g. `Foo(x) ⊢ Foo(x) by definition` in `erdos-dushnik-miller-pair-colouring.tex:22`),
    //    try rewriting a root observation of `goal` (or one of its top-level `And` conjuncts)
    //    with a genuine canonical definition view and proving the rewritten goal!
    if let Some(p_any) = prove_focused(st, ctx, goal, max_depth.min(6), 0, false, false)? {
        if st.proof_satisfies_requirement(ctx, &p_any, true) {
            return Ok(Some(p_any));
        }
        st.saw_non_canonical_proof = true;
        if !st.defs.is_empty() {
            let saved_u = st.auto_len();
            if let Some(p_def) = try_attach_root_definition_evidence(st, ctx, goal, &p_any)? {
                if st.proof_satisfies_requirement(ctx, &p_def, true) {
                    return Ok(Some(p_def));
                }
            }
            st.truncate_auto(saved_u);
        }
    }
    Ok(None)
}

/// Core focused natural-deduction + cooperative refutation solver.
#[allow(clippy::too_many_arguments)]
fn prove_focused(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    st.charge_focused()?;
    if rec_depth > MAX_FOCUSED_DEPTH {
        return Ok(None);
    }
    let bdepth = ctx.types().len();
    let hcount = ctx.hypotheses().len();
    if st.goal_is_active(bdepth, hcount, goal.term())? {
        return Ok(None);
    }

    // 1. Direct hit (exact hyp/import/refl/truth/conversion).
    if let Some(p) = try_direct_hit(st, ctx, goal, require_canon)? {
        return Ok(Some(p));
    }
    // 1b. Zero-recursion 1-step conjunctive hypothesis unfold hit: immediately projects inherited
    //     axioms from parent structure hypotheses (e.g. `ring(R) ⊢ ring_add_associative(R)` in
    //     `commutative_ring_intro` / `field_intro` / `module_intro`) without opening `∀x,y,z` or
    //     unfolding `funs` / `times`.
    if rec_depth <= 4
        && !st.defs.is_empty()
        && ctx.hypotheses().len() <= 24
        && !matches!(goal.term(), CanonicalTerm::Falsum | CanonicalTerm::Truth)
    {
        if let Some(p) = try_direct_hit_unfolded_hyp(st, ctx, goal, require_canon)? {
            return Ok(Some(p));
        }
    }

    // 2. Head beta-residualization on `goal` (and direct endpoints of `Eq(τ, lhs, rhs)` so e.g.
    //    `g(x) = (λB. X \ B)(s(x))` reduces to `g(x) = X \ s(x)` before template matching in
    //    `monotone_class_complement_family`!).
    let reduced_opt = if let Some(red) = try_residualize_head(
        ctx.global_typing(),
        &mut st.pool,
        &mut st.stats.conversion_work_consumed,
        goal,
    )? {
        Some(red)
    } else if let Some((op_ty, lhs, rhs)) = split_scoped_equality(goal) {
        let rl = try_residualize_head(
            ctx.global_typing(),
            &mut st.pool,
            &mut st.stats.conversion_work_consumed,
            &lhs,
        )?;
        let rr = try_residualize_head(
            ctx.global_typing(),
            &mut st.pool,
            &mut st.stats.conversion_work_consumed,
            &rhs,
        )?;
        if rl.is_some() || rr.is_some() {
            let nl = rl.unwrap_or(lhs);
            let nr = rr.unwrap_or(rhs);
            ctx.scoped_term(&CanonicalTerm::eq_term(
                op_ty,
                nl.term().clone(),
                nr.term().clone(),
            ))
            .ok()
        } else {
            None
        }
    } else {
        None
    };
    if let Some(reduced) = reduced_opt {
        if let Some(p_red) = prove_focused(
            st,
            ctx,
            &reduced,
            depth,
            rec_depth + 1,
            allow_refutation,
            require_canon,
        )? {
            if let Some(conv) = try_convert_proof(
                ctx,
                &mut st.pool,
                &mut st.stats.conversion_work_consumed,
                p_red,
                goal,
            )? {
                return Ok(Some(conv));
            }
        }
    }

    st.active_goals.push((bdepth, hcount, goal.term().clone()));
    let result = prove_focused_body(
        st,
        ctx,
        goal,
        depth,
        rec_depth,
        allow_refutation,
        require_canon,
    );
    st.active_goals.pop();
    result
}
