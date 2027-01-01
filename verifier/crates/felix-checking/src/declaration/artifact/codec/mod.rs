//! Bounded wire primitives for the local verified-export format (`FLXEXP01`).
//! Verified exports never replace proof checking.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
pub use verified::{DeclarationEnd, DeclarationJournal};

use felix_core::{
    counted_check_scoped_canonical_core, CanonicalTerm, CoreContext, CoreIntrinsicTag, CoreType,
    DecoderBudget, DecoderLimitFailure, DecoderLimits, FrozenCheckedCore, GlobalTyping, OpaqueInt,
    ScopedCheckedCore,
};
use felix_syntax::{Location, Marker, SourceDescriptor};

use super::{ExportedModuleState, ModuleArtifact};
use crate::authority::{
    AuthoritySafety, DirectAuthorization, EscapeKind, EscapeKinds, FactAuthority,
    KernelConstructionDescriptor, PreparedRequestId, PreparedRequestSet,
};
use crate::datatype_proofs::{
    DatatypeBasisResources, DatatypeClause, DatatypeDescriptor, DatatypePremise,
};
#[cfg(test)]
use crate::declaration::ModuleDriver;
use crate::elaboration::RecursivePrecondition;
use crate::final_prelude::{SealedFinalPrelude, PRELUDE_PUBLIC_ROLES};
use crate::identity::{
    GlobalId, GlobalObjectInfo, ModuleMask, ObjectClosure, ScopedSet, ScopedTable,
    BUILTIN_MODULE_ID,
};
use crate::notion::{
    FormationRule, NotionHeadKey, NotionRegistrationFamily, NotionRegistry, RuleOrigin,
};
use crate::set_construction::NaturalNumeralBasis;
use crate::structure::{FieldKey, FieldResources, StructureRegistry, StructureSchema};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModuleArtifactCodecError {
    Limit(DecoderLimitFailure),
    Invalid(String),
}

impl From<DecoderLimitFailure> for ModuleArtifactCodecError {
    fn from(value: DecoderLimitFailure) -> Self {
        Self::Limit(value)
    }
}

type Result<T> = std::result::Result<T, ModuleArtifactCodecError>;

fn invalid(message: impl Into<String>) -> ModuleArtifactCodecError {
    ModuleArtifactCodecError::Invalid(message.into())
}

#[cfg(test)]
mod tests;
mod verified;
mod wire;

use wire::*;

fn seal_local_scope(mut state: ExportedModuleState, expected_owner: u32) -> Result<ModuleArtifact> {
    // An artifact stores only its own exports. Its future consumer supplies
    // a new exact import mask; no broad snapshot is smuggled through here.
    let local_mask = Arc::new(ModuleMask::from_ids(&[expected_owner]));
    if state.facts.first_conflict_in(&local_mask).is_some()
        || state.authorities.first_conflict_in(&local_mask).is_some()
        || state.closure.first_name_conflict_in(&local_mask).is_some()
    {
        return Err(invalid("invalid local artifact scope: name conflict"));
    }
    state
        .closure
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .structures
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .notions
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .facts
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .authorities
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .struct_adjectives
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .struct_nouns
        .set_module_visibility(expected_owner, Some(Arc::clone(&local_mask)));
    state
        .struct_construction_laws
        .set_module_visibility(expected_owner, Some(local_mask));
    Ok(ModuleArtifact {
        owner: expected_owner,
        state: Arc::new(state),
    })
}

fn validate_raw_scopes(state: &ExportedModuleState, input: &mut Decoder<'_>) -> Result<()> {
    let mut check = |count: usize, requirements: &[CanonicalTerm<GlobalId>]| -> Result<()> {
        input.budget.admit_list_width(count as u128)?;
        input.budget.charge_elements(count as u128)?;
        let mut context = CoreContext::empty();
        for _ in 0..count {
            context = context.push(CoreType::Set);
        }
        for requirement in requirements {
            input.checked(&context, &CoreType::Prop, requirement)?;
        }
        Ok(())
    };
    for entries in state.structures.schemas.entries.values() {
        for (_, schema) in entries {
            let count = schema
                .param_count
                .checked_add(1)
                .ok_or_else(|| invalid("structure parameter overflow"))?;
            check(count, &schema.requirements)?;
        }
    }
    for precondition in state.recursive_preconditions.values() {
        if precondition.requirements.is_empty() {
            return Err(invalid(
                "recursive precondition must have at least one requirement",
            ));
        }
        check(precondition.arity, &precondition.requirements)?;
    }
    for contract in state.formation_contracts.values() {
        if contract.requirements.is_empty() {
            return Err(invalid(
                "formation contract must have at least one requirement",
            ));
        }
        check(contract.arity, &contract.requirements)?;
    }
    Ok(())
}
