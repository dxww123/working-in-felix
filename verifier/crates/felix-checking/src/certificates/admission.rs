//! Shared authorization policy. The solver selects from a checker-owned
//! table. Only inspected DAG leaves can establish actual dependencies.
use super::{logical_foundation, PremiseSource, MAX_SLOTS};
use felix_kernel::certificate::ProofDependencies;
use std::collections::BTreeSet;

pub(crate) fn validate_slots(
    base: usize,
    premises: usize,
    slots: &[usize],
    source: impl Fn(usize) -> PremiseSource,
) -> Result<(), &'static str> {
    if base
        .checked_add(slots.len())
        .is_none_or(|count| count > MAX_SLOTS)
        || slots.len() > premises
    {
        return Err("premise table limit");
    }
    let mut seen = BTreeSet::new();
    for &slot in slots {
        if slot >= premises || source(slot) != PremiseSource::Imported || !seen.insert(slot) {
            return Err("invalid or duplicate premise slot");
        }
    }
    Ok(())
}

pub(crate) fn validate_dependencies(
    usage: &ProofDependencies,
    base: usize,
    end: usize,
    sources: impl Iterator<Item = PremiseSource> + Clone,
) -> Result<(), &'static str> {
    if usage.imports.iter().any(|ix| !(base..end).contains(&ix.0)) {
        return Err("import outside the current obligation");
    }
    for &tag in &usage.foundations {
        if !logical_foundation(tag) && !sources.clone().any(|s| s == PremiseSource::Foundation(tag))
        {
            return Err("unauthorized foundation fact");
        }
    }
    Ok(())
}
