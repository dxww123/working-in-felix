//! Modular kernel-replayed formation proof engine (`Felix.Checking.Notion`).
//!
//! Layout mirrors Haskell `Felix/Checking/Notion/`:
//! - `formula_index`: `RichHeadKey`, `ResidualShape`, `GoalOperation` (all 10 ops), iterative DAG-safe helpers.
//! - `rule`: 7-family rule classification, interleaved `∀`/`→` telescope compiler, `validate_classification_rule`.
//! - `catalog`: discriminator-indexed `NotionRegistry`, priority tiers, definition-edge acyclicity.
//! - `equality`: scope-local union-by-size `EqualityIndex` (strictly supplied equalities only!).
//! - `formation`: compact hash-consed `FormationRecipeNode` DAG arena + topological compaction.
//! - `formation_proof`: metered kernel replay strictly through `felix-kernel` with DAG sharing.
//! - `evaluation`: monotone forward view saturation + tabled backward search across all 10 `GoalOperation`s.

pub mod catalog;
pub mod equality;
pub mod evaluation;
pub mod formation;
pub mod formation_proof;
pub mod formula_index;
pub mod rule;
mod support;

#[cfg(test)]
mod tests;

use std::collections::HashSet;

use felix_core::{CanonicalTerm, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ConversionPool, ProofContext};

use crate::identity::GlobalId;

pub use catalog::NotionRegistry;

/// The selected definition equation and its visible peers, all defining
/// exactly the same set-valued function with the same parameter telescope.
pub(crate) struct ProviderEquations {
    pub source: FrozenCheckedCore<GlobalId>,
    pub peers: Vec<(GlobalId, FrozenCheckedCore<GlobalId>)>,
}

pub(crate) type ProviderLookup<'a> = dyn Fn(GlobalId, usize) -> Option<ProviderEquations> + 'a;
pub(crate) use formula_index::contains_lambda;
pub use formula_index::{notion_head_of, NotionHeadKey};
pub use rule::{
    is_supported_classification_conclusion, is_supported_notion_conclusion,
    validate_classification_rule, validate_classification_rule_with_header,
    ClassificationValidationError, FormationRule, NotionRegistrationFamily, RuleOrigin,
};

/// Default conversion pool for one formation proof interpretation (`20,000,000`).
pub const DEFAULT_FORMATION_PROOF_CONVERSION_POOL: ConversionPool = ConversionPool::new(20_000_000);

/// Exact Haskell `defaultFormationSearchLimits` (`Felix.Checking.Notion`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FormationSearchLimits {
    pub max_relevant_head_edges: usize,
    pub max_relevant_views: usize,
    pub max_ground_atoms: usize,
    pub max_inference_inspections: usize,
    pub max_derivation_nodes: usize,
    pub max_derivation_depth: usize,
    pub max_equality_chain_length: usize,
}

impl Default for FormationSearchLimits {
    fn default() -> Self {
        Self {
            max_relevant_head_edges: 65_536,
            max_relevant_views: 131_072,
            max_ground_atoms: 65_536,
            max_inference_inspections: 524_288,
            max_derivation_nodes: 100_000,
            max_derivation_depth: 1_024,
            max_equality_chain_length: 1_024,
        }
    }
}

/// Bounded kernel-replayed formation search (`by notion`) using caller-provided
/// `FormationSearchLimits` and a fixed slice of imported facts.
pub fn prove_by_notion_with_limits(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    limits: FormationSearchLimits,
) -> Option<BuiltProof<GlobalId>> {
    let mut pool = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
    let allowed: HashSet<CanonicalTerm<GlobalId>> =
        imports.iter().map(|f| f.term().clone()).collect();
    let mut budget = evaluation::SearchBudget {
        limits,
        inspections: limits.max_inference_inspections,
        views_used: 0,
        ground_atoms_used: 0,
        pool: &mut pool,
        fixed_imports: Some(&allowed),
        local_def_outer_positions: None,
    };
    let recipe = evaluation::search_notion_recipe(
        gt,
        registry,
        pctx,
        goal.term(),
        max_depth.min(limits.max_derivation_depth),
        0,
        &mut budget,
    )?;
    let mut nodes_remaining = limits.max_derivation_nodes;
    let mut no_auto: Option<&mut Vec<FrozenCheckedCore<GlobalId>>> = None;
    let built = formation_proof::replay_scoped_recipe(
        gt,
        pctx,
        imports,
        &mut no_auto,
        &recipe,
        &mut pool,
        &mut nodes_remaining,
        0,
        limits.max_derivation_depth,
    )?;
    if built.statement() == goal {
        Some(built)
    } else {
        formation_proof::convert_within_pool(gt, pctx, built, goal, &mut pool)
    }
}

/// Bounded kernel-replayed formation search (`by notion`) under the exact
/// `20_000_000` conversion pool and default Haskell `FormationSearchLimits`.
pub fn prove_by_notion(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    prove_by_notion_with_limits(
        gt,
        registry,
        pctx,
        imports,
        goal,
        max_depth,
        FormationSearchLimits::default(),
    )
}

/// Auto-importing formation search honoring explicit `FormationSearchLimits`.
pub fn prove_by_notion_auto_import_with_limits(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    limits: FormationSearchLimits,
) -> Option<BuiltProof<GlobalId>> {
    prove_by_notion_auto_import_with_local_defs(
        gt,
        registry,
        pctx,
        auto_imports,
        goal,
        max_depth,
        limits,
        &[],
    )
}

/// Auto-importing formation search honoring explicit `FormationSearchLimits` and distinguishing
/// `Let` local-definition alias positions (`local_def_outer_positions`) from `Suppose`
/// hypotheses for subterm equality congruence (`R20-G6-P2-3`).
#[allow(clippy::too_many_arguments)]
pub fn prove_by_notion_auto_import_with_local_defs(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    limits: FormationSearchLimits,
    local_def_outer_positions: &[usize],
) -> Option<BuiltProof<GlobalId>> {
    let mut pool = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
    prove_by_notion_auto_import_full(
        gt,
        registry,
        pctx,
        auto_imports,
        goal,
        max_depth,
        limits,
        &mut pool,
        Some(local_def_outer_positions),
        None,
    )
}

/// Bounded kernel-replayed formation search that lazily interns ONLY the `NotionRegistry`
/// rules referenced by the compacted winning recipe into `auto_imports`.
///
/// Uses a fast 4,096-inspection default for speculative callers (e.g. `selected_proof`);
/// explicit `by notion` calls should invoke `prove_by_notion_auto_import_with_limits` with
/// `FormationSearchLimits::default()` (`524,288` inspections).
///
/// If proof search or replay fails, `auto_imports` is rolled back to its original length.
pub fn prove_by_notion_auto_import(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    prove_by_notion_auto_import_budgeted(gt, registry, pctx, auto_imports, goal, max_depth, 4_096)
}

/// Budgeted variant of `prove_by_notion_auto_import` for fast auxiliary leaf calls.
pub fn prove_by_notion_auto_import_budgeted(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    max_inspections: usize,
) -> Option<BuiltProof<GlobalId>> {
    let mut pool = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
    prove_by_notion_auto_import_budgeted_with_pool(
        gt,
        registry,
        pctx,
        auto_imports,
        goal,
        max_depth,
        max_inspections,
        &mut pool,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_by_notion_auto_import_budgeted_with_pool(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    max_inspections: usize,
    pool: &mut ConversionPool,
) -> Option<BuiltProof<GlobalId>> {
    let limits = FormationSearchLimits {
        max_inference_inspections: max_inspections,
        ..FormationSearchLimits::default()
    };
    prove_by_notion_auto_import_full(
        gt,
        registry,
        pctx,
        auto_imports,
        goal,
        max_depth,
        limits,
        pool,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_by_notion_auto_import_full(
    gt: &GlobalTyping<GlobalId>,
    registry: &NotionRegistry,
    pctx: &ProofContext<GlobalId>,
    auto_imports: &mut (impl crate::obvious::AutoImports + ?Sized),
    goal: &ScopedCheckedCore<GlobalId>,
    max_depth: usize,
    limits: FormationSearchLimits,
    pool: &mut ConversionPool,
    local_def_outer_positions: Option<&[usize]>,
    providers: Option<&ProviderLookup<'_>>,
) -> Option<BuiltProof<GlobalId>> {
    let saved_len = auto_imports.len();
    let mut budget = evaluation::SearchBudget {
        limits,
        inspections: limits.max_inference_inspections,
        views_used: 0,
        ground_atoms_used: 0,
        pool,
        fixed_imports: None,
        local_def_outer_positions,
    };
    let recipe = evaluation::search_notion_recipe_framed(
        gt,
        registry,
        pctx,
        goal.term(),
        max_depth.min(limits.max_derivation_depth),
        0,
        0,
        providers,
        &mut budget,
    )?;
    let mut nodes_remaining = limits.max_derivation_nodes;
    let mut auto_opt = Some(auto_imports);
    let built_opt = formation_proof::replay_scoped_recipe_inner(
        gt,
        pctx,
        &[],
        &mut auto_opt,
        &recipe,
        pool,
        &mut nodes_remaining,
        0,
        limits.max_derivation_depth,
    )
    .and_then(|built| {
        if built.statement() == goal {
            Some(built)
        } else {
            formation_proof::convert_within_pool(gt, pctx, built, goal, pool)
        }
    });
    if built_opt.is_none() {
        if let Some(buf) = auto_opt {
            buf.truncate(saved_len);
        }
    }
    built_opt
}
