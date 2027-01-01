//! Source elaboration into checked Core (`Felix.Checking.Elaboration`).
//!
//! Resolves lexical scopes into nearest-first de Bruijn indices, implements
//! exact left-to-right implicit universal quantification for claims and axioms,
//! lowers built-in set-theory intrinsics and set constructions, and validates
//! every elaborated term through `felix_core::check_scoped_canonical_core`.

use std::collections::{BTreeMap, HashMap};

use felix_core::{
    check_scoped_canonical_core, CanonicalTerm, CoreCheckError, CoreContext, CoreIntrinsicTag,
    CoreType, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore,
};
use felix_syntax::{
    AdjR, AdjectiveLexicalIdentity, Asm, Associativity, Bound, Chain, Connective, Expr, Formula,
    Marker, MixfixItem, NounPhrase, Pattern, PropositionalConstant, Quantifier, Relation,
    RelationSymbol, Sign, Stmt, StructAggregateEntry, StructNounPhrase, Term, Token,
    TypedExpression, VarSymbol, VerbPhrase,
};

use crate::identity::{
    is_owner_visible, GlobalId, ModuleMask, ObjectClosure, ScopedSet, ScopedTable,
};
use crate::record_proofs::{record_exact_shape, record_reduct};
use crate::set_construction::{
    fixed_semantic_mixfix_item, fixed_semantic_relation, functional_replacement_term,
    is_builtin_eq_adj_identity, is_builtin_eq_verb, natural_numeral_term, FixedSemanticMeaning,
    NaturalNumeralBasis,
};
use crate::structure::{FieldKey, StructureRegistry};

mod obligations;
use obligations::record_recursive_preconditions;
pub use obligations::{
    ContextualRequirements, PendingRecursionPrecondition, RecursivePrecondition,
    RelationalObligation,
};
mod transforms;
pub use transforms::{inline_abbreviations, unshift_unused_binder};
pub(crate) use transforms::{inline_abbreviations_pub, unshift_canonical_dag, unshift_with_budget};
mod scope;
pub use scope::{ElaborationScope, StructVarEvidence};
mod claims;
use claims::{check_guarded_body_struct_soundness_if_compound, finalize_and_check_elaborated_term};
pub use claims::{
    elaborate_bound_guard_checked_with_env, elaborate_claim_envelope,
    elaborate_claim_envelope_with_meta, elaborate_claim_envelope_with_vars, elaborate_expr_checked,
    elaborate_expr_checked_with_env, elaborate_stmt_checked, elaborate_stmt_checked_with_abbrs,
    elaborate_stmt_checked_with_env, elaborate_term_as_set_checked_with_env, ClaimEnvelopeMeta,
    HeaderAssumptionMode,
};
mod structures;
pub(crate) use structures::{
    asserted_struct_marker_for_core, membership_domain, recognize_canonical_record_exact_shape,
    recognize_canonical_record_reduct,
};
use structures::{
    check_global_struct_soundness, check_relation_struct_soundness, expr_family_contains_struct,
    is_set_identity_lambda_expr, peel_id_lam_core, term_struct_marker, unwrap_typed_expr,
};
pub use structures::{
    collect_supposed_struct_vars, collect_supposed_struct_vars_from_term, expr_struct_marker,
    register_asserted_structs_from_guard,
};
mod providers;
use providers::{collect_guard_record_schemas, established_record_schemas, push_split_conjuncts};
mod mentions;
pub use mentions::{expr_mentions_any_var, relation_mentions_any_var, term_mentions_any_var};
mod headers;
use headers::{collect_referenced_inline_abbrs, elaborate_assumptions_and_body_prenex};
pub use headers::{
    elaborate_header_assumption_guards, elaborate_predicate_defn_checked_with_env,
    validate_header_assumptions_with_mode, validate_set_term_defn_headers, StructOwnerEntry,
};
mod terms;
use terms::{
    apply_global_with_contracts, elaborate_term_as_set_raw, elaborate_term_expr,
    elaborate_term_in_prop, elaborate_terms_in_prop, term_has_quantifier_iter,
};
mod phrases;
pub use phrases::elaborate_stmt_closing_free_vars_in_scope;
use phrases::{
    core_type_arity, elaborate_noun_bound_applied, elaborate_noun_phrase_applied,
    elaborate_residual, elaborate_struct_noun_phrase_applied, elaborate_verb_phrase_applied,
    structure_head, subject_template, AdjectiveContext, PhraseHead, PhraseSubject,
};
mod statements;
use statements::{elaborate_stmt_raw, elaborate_stmt_raw_ref};
mod quantifiers;
pub(crate) use quantifiers::{
    apply_prepared_bound_checked, prepare_outer_bound, PreparedOuterBound,
};
use quantifiers::{
    elaborate_noun_quantified, elaborate_noun_subject_components, elaborate_quantified_stmt,
    PreparedRelation,
};
mod formulas;
use formulas::{
    apply_relation_raw, connect_terms, elaborate_formula_raw, elaborate_formula_raw_ref,
    infer_term_type,
};
pub(crate) use formulas::{elaborate_calculation_link, elaborate_chain_operand};
mod expressions;
use expressions::elaborate_expr_raw;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ElaborationError {
    UnboundVariable(String),
    UnknownSymbol(String),
    CoreCheck(CoreCheckError),
    UnsupportedSyntax(String),
    StructureSoundness(String),
    SelfReferentialBound(String),
    DuplicateParameter(String),
}

/// Reject duplicate formal parameters before building any elaboration scope.
pub fn ensure_distinct_parameters(params: &[String]) -> Result<(), ElaborationError> {
    let mut seen = std::collections::BTreeSet::new();
    for p in params {
        if !seen.insert(p.as_str()) {
            return Err(ElaborationError::DuplicateParameter(format!(
                "duplicate formal parameter `{p}`"
            )));
        }
    }
    Ok(())
}

/// Reject duplicate formal parameters while recording both the duplicate and prior
/// binder source locations on `env`.
pub(crate) fn ensure_distinct_var_symbols_iter<'a>(
    vars: impl IntoIterator<Item = &'a VarSymbol>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let mut seen: BTreeMap<String, &felix_syntax::Location> = BTreeMap::new();
    for v in vars {
        let name = v.name_key();
        if let Some(&prior_loc) = seen.get(&name) {
            env.record_duplicate_binder_locations(Some(v.location()), Some(prior_loc));
            return Err(ElaborationError::DuplicateParameter(format!(
                "duplicate formal parameter `{name}`"
            )));
        }
        seen.insert(name, v.location());
    }
    Ok(())
}

/// Stored classification / provider-result entry shared with `ModuleDriver`.
pub type ClassificationRuleEntry = (
    u32,
    String,
    std::collections::BTreeSet<GlobalId>,
    std::collections::BTreeSet<GlobalId>,
    FrozenCheckedCore<GlobalId>,
);

/// Read-only view of visible proved provider/classification rules used for checked
/// record reconstruction discovery (matching Haskell `providerRecordAssertions`).
#[derive(Clone, Copy, Debug)]
pub struct ProviderEvidenceEnv<'a> {
    pub classifications: &'a [ClassificationRuleEntry],
    pub classifications_by_concl: &'a std::collections::BTreeMap<GlobalId, Vec<usize>>,
    pub published_facts: &'a ScopedTable<String, felix_core::FrozenCheckedCore<GlobalId>>,
    pub visible_modules: Option<&'a ModuleMask>,
}

/// Optional extra semantic context available during elaboration (numeral basis + structures + abbreviations).
#[derive(Clone, Copy, Debug, Default)]
pub struct ElaborationEnv<'a> {
    pub numeral_basis: Option<&'a NaturalNumeralBasis>,
    pub structures: Option<&'a StructureRegistry>,
    pub abbreviations:
        Option<&'a std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
    /// Contextual abbreviations (`GlobalId -> required field_sym -> field_owner`).
    pub contextual_abbreviations:
        Option<&'a std::collections::BTreeMap<GlobalId, ContextualRequirements>>,
    /// Globals whose result is known to be a structure record (`GlobalId -> struct_marker`).
    pub struct_globals: Option<&'a std::collections::BTreeMap<GlobalId, String>>,
    /// Proved structure realization globals (`Block::Construction` / `Block::Instance` whose
    /// proof has already been committed). Only proved closed instances carry active
    /// reconstruction evidence without an explicit local structure assertion.
    pub verified_instances:
        Option<&'a ScopedTable<GlobalId, (String, FrozenCheckedCore<GlobalId>)>>,
    /// Visible proved provider/classification rules for bounded checked record
    /// reconstruction discovery (`providerRecordAssertions`).
    pub provider_evidence: Option<ProviderEvidenceEnv<'a>>,
    /// Noun lookup keys that are defined for structure subjects.
    pub struct_nouns: Option<&'a ScopedSet<String>>,
    /// Enclosing structure schema marker for untagged `\structure{...}` aggregates
    /// (e.g., inside `Block::Instance` or `Block::Construction`).
    pub expected_struct_schema: Option<&'a str>,
    /// Collected relational-replacement functionality obligations `(scope_binder_tys, func_prop)`
    /// emitted whenever `Expr::ReplacePred` (`{ y | ∃x ∈ A. P(x, y) }`) is elaborated.
    pub relational_obligations: Option<&'a std::cell::RefCell<Vec<RelationalObligation>>>,
    /// True ONLY at the outermost body of a named definition (`Defn::Op` / `Defn::Fun`, not
    /// `Block::Abbreviation`) or a local `Proof::Define` (`Let $B = ...`), matching Haskell
    /// `Elaboration.hs:7166-7168, 7253`. Cleared immediately on entry to `elaborate_expr_raw`
    /// so nested `Expr::ReplacePred` is always rejected.
    pub allow_outer_replace_pred: bool,
    /// Registered formation contracts for `Block::RecursiveDefinition` heads.
    pub recursive_preconditions:
        Option<&'a std::collections::BTreeMap<GlobalId, RecursivePrecondition>>,
    /// Registered call-site formation contracts for non-recursive hosted `Defn` heads
    /// (`G6-B24`, Haskell `Elaboration.hs:5555, 5706, 10062`).
    pub formation_contracts:
        Option<&'a std::collections::BTreeMap<GlobalId, RecursivePrecondition>>,
    /// Collected formation requirements from calls to `Block::RecursiveDefinition` and
    /// contracted non-recursive hosted `Defn` heads.
    pub pending_recursion_preconditions:
        Option<&'a std::cell::RefCell<Vec<PendingRecursionPrecondition>>>,
    /// Current AST nesting depth during elaboration (bounded by `MAX_ELAB_AST_DEPTH`
    /// to guarantee stack safety on default 2 MiB Windows Debug stacks).
    pub(crate) ast_depth: usize,
    /// Shared per-driver cache for `check_canonical_structure_soundness`.
    pub(crate) soundness_cache:
        Option<&'a std::cell::RefCell<crate::structure_soundness::StructureSoundnessCache>>,
    /// Display-only innermost source location recorded on elaboration error unwind.
    /// Never affects checking results, caching, or happy-path allocations.
    pub(crate) error_location: Option<&'a std::cell::RefCell<Option<felix_syntax::Location>>>,
    /// Display-only source location of the prior conflicting binder on duplicate-binder errors.
    pub(crate) prior_binder_location:
        Option<&'a std::cell::RefCell<Option<felix_syntax::Location>>>,
}

const MAX_ELAB_AST_DEPTH: usize = 128;

impl<'a> ElaborationEnv<'a> {
    #[inline]
    fn with_ast_depth(&self, ast_depth: usize) -> Self {
        let mut copy = *self;
        copy.ast_depth = ast_depth;
        copy
    }

    #[inline]
    pub(crate) fn record_error_location(&self, loc: &felix_syntax::Location) {
        if let Some(cell) = self.error_location {
            let mut slot = cell.borrow_mut();
            if slot.is_none() {
                *slot = Some(loc.clone());
            }
        }
    }

    #[inline]
    pub(crate) fn record_duplicate_binder_locations(
        &self,
        duplicate_loc: Option<&felix_syntax::Location>,
        prior_loc: Option<&felix_syntax::Location>,
    ) {
        if let Some(loc) = duplicate_loc {
            if let Some(cell) = self.error_location {
                *cell.borrow_mut() = Some(loc.clone());
            }
        }
        if let Some(prior) = prior_loc {
            if let Some(cell) = self.prior_binder_location {
                *cell.borrow_mut() = Some(prior.clone());
            }
        }
    }

    #[inline]
    pub(crate) fn take_error_location(&self) -> Option<felix_syntax::Location> {
        self.error_location
            .and_then(|cell| cell.borrow_mut().take())
    }

    #[inline]
    pub(crate) fn clear_error_location(&self) {
        if let Some(cell) = self.error_location {
            *cell.borrow_mut() = None;
        }
        if let Some(cell) = self.prior_binder_location {
            *cell.borrow_mut() = None;
        }
    }
}

/// True iff `item` is the built-in trivial `"set"` noun (distinguishing it from
/// user-defined nouns whose `\label` happens to be `set`, e.g. `exact-set-marker.tex`).
pub fn is_builtin_set_noun(item: &felix_syntax::LexicalItemSgPl) -> bool {
    item.marker.0 == "set"
        && matches!(
            item.pattern.sg.0.as_slice(),
            [Some(felix_syntax::Token::Word(w))] if w == "set"
        )
        && matches!(
            item.pattern.pl.0.as_slice(),
            [Some(felix_syntax::Token::Word(w))] if w == "sets"
        )
}

/// True iff `item` is the built-in `"element of _"` noun (`"elem"`).
pub fn is_builtin_elem_noun(item: &felix_syntax::LexicalItemSgPl) -> bool {
    item.marker.0 == "elem"
        && matches!(
            item.pattern.sg.0.as_slice(),
            [Some(felix_syntax::Token::Word(w1)), Some(felix_syntax::Token::Word(w2)), None]
                if w1 == "element" && w2 == "of"
        )
        && matches!(
            item.pattern.pl.0.as_slice(),
            [Some(felix_syntax::Token::Word(w1)), Some(felix_syntax::Token::Word(w2)), None]
                if w1 == "elements" && w2 == "of"
        )
}

pub fn adj_lookup_key(identity: &AdjectiveLexicalIdentity) -> String {
    match identity {
        AdjectiveLexicalIdentity::Intrinsic { marker, .. } => marker.0.clone(),
        AdjectiveLexicalIdentity::User(pat) => {
            let parts: Vec<String> = pat
                .0
                .iter()
                .map(|p| match p {
                    Some(t) => t.to_display_text(),
                    None => "_".to_string(),
                })
                .collect();
            format!("adj:{}", parts.join(" "))
        }
    }
}

pub fn noun_lookup_key(marker: &str) -> String {
    format!("noun:{marker}")
}

pub fn verb_lookup_key(marker: &str) -> String {
    format!("verb:{marker}")
}
