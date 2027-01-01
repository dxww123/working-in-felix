//! Sealed checked Core wrappers (`FrozenCheckedCore`, `ScopedCheckedCore`,
//! `ScopedCoreReplacement`, `CheckedOccurrence`) and all checked/counted
//! preserving operations matching `Felix.Checking.Core`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::convert::Infallible;
use std::fmt;
use std::sync::{Arc, OnceLock};

use crate::global_typing::GlobalTyping;
use crate::term::{
    abstract_canonical_occurrence, beta_normalize_canonical, compare_canonical_with,
    compute_max_free_index_dag, counted_instantiate_canonical, counted_shift_canonical,
    eliminate_void_term, instantiate_canonical, shift_canonical, traverse_canonical_scope,
    CanonicalTerm, TermNodeRef,
};
use crate::types::{
    consume_core_structural_work, CoreCheckError, CoreContext, CoreIntrinsicTag, CoreType,
    CountedCoreFailure, OpaqueInt,
};

type GlobalTypeEvidence<G> = Option<Arc<[(G, CoreType)]>>;

fn seal_global_types<G>(map: BTreeMap<G, CoreType>) -> GlobalTypeEvidence<G> {
    if map.is_empty() {
        None
    } else {
        let entries: Vec<(G, CoreType)> = map.into_iter().collect();
        Some(Arc::from(entries))
    }
}

fn single_global_type<G: Clone>(g: &G, ty: &CoreType) -> GlobalTypeEvidence<G> {
    Some(Arc::from(vec![(g.clone(), ty.clone())]))
}

fn counted_record_seen_global<G: Clone + Ord>(
    rem: &mut u64,
    seen: &mut BTreeMap<G, CoreType>,
    g: &G,
    ty: &CoreType,
) -> Result<(), CountedCoreFailure<CoreCheckError>> {
    if let Some(prev) = seen.get(g) {
        counted_require_type(
            rem,
            prev,
            ty,
            CoreCheckError::InconsistentGlobalTyping {
                expected: prev.clone(),
                actual: ty.clone(),
            },
        )?;
    } else {
        seen.insert(g.clone(), ty.clone());
    }
    Ok(())
}

fn merge_global_types<G: Clone + Ord>(
    left: &GlobalTypeEvidence<G>,
    right: &GlobalTypeEvidence<G>,
) -> Result<GlobalTypeEvidence<G>, (CoreType, CoreType)> {
    match (left, right) {
        (None, None) => Ok(None),
        (Some(l), None) => Ok(Some(Arc::clone(l))),
        (None, Some(r)) => Ok(Some(Arc::clone(r))),
        (Some(l), Some(r)) => {
            if Arc::ptr_eq(l, r) {
                return Ok(Some(Arc::clone(l)));
            }
            let mut out = Vec::with_capacity(l.len().max(r.len()));
            let mut i = 0;
            let mut j = 0;
            while i < l.len() && j < r.len() {
                match l[i].0.cmp(&r[j].0) {
                    Ordering::Less => {
                        out.push(l[i].clone());
                        i += 1;
                    }
                    Ordering::Greater => {
                        out.push(r[j].clone());
                        j += 1;
                    }
                    Ordering::Equal => {
                        if l[i].1 != r[j].1 {
                            return Err((l[i].1.clone(), r[j].1.clone()));
                        }
                        out.push(l[i].clone());
                        i += 1;
                        j += 1;
                    }
                }
            }
            out.extend_from_slice(&l[i..]);
            out.extend_from_slice(&r[j..]);
            Ok(Some(Arc::from(out)))
        }
    }
}

type GlobalTypeMergeResult<G> = Result<GlobalTypeEvidence<G>, (CoreType, CoreType)>;

fn counted_merge_global_types<G: Clone + Ord>(
    rem: &mut u64,
    left: &GlobalTypeEvidence<G>,
    right: &GlobalTypeEvidence<G>,
) -> Result<GlobalTypeMergeResult<G>, CountedCoreFailure<Infallible>> {
    match (left, right) {
        (None, None) => Ok(Ok(None)),
        (Some(l), None) => Ok(Ok(Some(Arc::clone(l)))),
        (None, Some(r)) => Ok(Ok(Some(Arc::clone(r)))),
        (Some(l), Some(r)) => {
            if Arc::ptr_eq(l, r) {
                return Ok(Ok(Some(Arc::clone(l))));
            }
            let cap = l
                .len()
                .max(r.len())
                .min(usize::try_from(*rem).unwrap_or(usize::MAX));
            let mut out = Vec::with_capacity(cap);
            let mut i = 0;
            let mut j = 0;
            while i < l.len() && j < r.len() {
                *rem = consume_core_structural_work(*rem)?;
                match l[i].0.cmp(&r[j].0) {
                    Ordering::Less => {
                        out.push(l[i].clone());
                        i += 1;
                    }
                    Ordering::Greater => {
                        out.push(r[j].clone());
                        j += 1;
                    }
                    Ordering::Equal => {
                        let (same, after) = counted_core_type_identity(*rem, &l[i].1, &r[j].1);
                        *rem = after;
                        if !same? {
                            return Ok(Err((l[i].1.clone(), r[j].1.clone())));
                        }
                        out.push(l[i].clone());
                        i += 1;
                        j += 1;
                    }
                }
            }
            for item in &l[i..] {
                *rem = consume_core_structural_work(*rem)?;
                out.push(item.clone());
            }
            for item in &r[j..] {
                *rem = consume_core_structural_work(*rem)?;
                out.push(item.clone());
            }
            Ok(Ok(Some(Arc::from(out))))
        }
    }
}

/// Verify that two `FrozenCheckedCore` values do not disagree on the type of
/// any shared global symbol across distinct typing snapshots.
pub fn frozen_global_types_compatible<G: Ord>(
    left: &FrozenCheckedCore<G>,
    right: &FrozenCheckedCore<G>,
) -> Result<(), CoreCheckError> {
    global_type_entries_compatible(left.global_type_entries(), right.global_type_entries())
}

/// Counted, DAG-memoized variant of `frozen_global_types_compatible`.
pub fn counted_frozen_global_types_compatible<G: Ord>(
    remaining: u64,
    left: &FrozenCheckedCore<G>,
    right: &FrozenCheckedCore<G>,
) -> (Result<(), CountedCoreFailure<CoreCheckError>>, u64) {
    let mut rem = remaining;
    let l = left.global_type_entries();
    let r = right.global_type_entries();
    let (mut i, mut j) = (0usize, 0usize);
    while i < l.len() && j < r.len() {
        rem = match consume_core_structural_work(rem) {
            Ok(after) => after,
            Err(e) => return (Err(e.widen()), rem),
        };
        match l[i].0.cmp(&r[j].0) {
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
                    rem = consume_core_structural_work(rem)?;
                    Ok(())
                };
                match l[i].1.counted_eq_with(&r[j].1, &mut charge) {
                    Ok(true) => {}
                    Ok(false) => {
                        return (
                            Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::InconsistentGlobalTyping {
                                    expected: l[i].1.clone(),
                                    actual: r[j].1.clone(),
                                },
                            )),
                            rem,
                        );
                    }
                    Err(e) => return (Err(e), rem),
                }
                i += 1;
                j += 1;
            }
        }
    }
    (Ok(()), rem)
}

fn global_type_entries_compatible<G: Ord>(
    l: &[(G, CoreType)],
    r: &[(G, CoreType)],
) -> Result<(), CoreCheckError> {
    let (mut i, mut j) = (0usize, 0usize);
    while i < l.len() && j < r.len() {
        match l[i].0.cmp(&r[j].0) {
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                if l[i].1 != r[j].1 {
                    return Err(CoreCheckError::InconsistentGlobalTyping {
                        expected: l[i].1.clone(),
                        actual: r[j].1.clone(),
                    });
                }
                i += 1;
                j += 1;
            }
        }
    }
    Ok(())
}

/// Verify that two `ScopedCheckedCore` values do not disagree on the type of
/// any shared global symbol across distinct typing snapshots.
pub fn scoped_global_types_compatible<G: Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<(), CoreCheckError> {
    global_type_entries_compatible(left.global_type_entries(), right.global_type_entries())
}

fn check_global_entries_against_typing<G: Ord>(
    gt: &GlobalTyping<G>,
    entries: &[(G, CoreType)],
) -> Result<(), CoreCheckError> {
    for (g, ty) in entries {
        let Some(actual) = gt.lookup(g) else {
            return Err(CoreCheckError::UnknownCoreGlobal);
        };
        if actual != *ty {
            return Err(CoreCheckError::InconsistentGlobalTyping {
                expected: actual,
                actual: ty.clone(),
            });
        }
    }
    Ok(())
}

fn counted_check_global_entries_against_typing<G: Ord>(
    remaining: u64,
    gt: &GlobalTyping<G>,
    entries: &[(G, CoreType)],
) -> (Result<(), CountedCoreFailure<CoreCheckError>>, u64) {
    let mut rem = remaining;
    for (g, ty) in entries {
        rem = match consume_core_structural_work(rem) {
            Ok(after) => after,
            Err(e) => return (Err(e.widen()), rem),
        };
        let Some(actual) = gt.lookup(g) else {
            return (
                Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::UnknownCoreGlobal,
                )),
                rem,
            );
        };
        let (same, after) = counted_core_type_identity(rem, &actual, ty);
        rem = after;
        match same {
            Ok(true) => {}
            Ok(false) => {
                return (
                    Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::InconsistentGlobalTyping {
                            expected: actual,
                            actual: ty.clone(),
                        },
                    )),
                    rem,
                );
            }
            Err(e) => return (Err(e.widen()), rem),
        }
    }
    (Ok(()), rem)
}

/// Verify that every global symbol recorded on `frozen` agrees with `gt`.
pub fn frozen_compatible_with_global_typing<G: Ord>(
    gt: &GlobalTyping<G>,
    frozen: &FrozenCheckedCore<G>,
) -> Result<(), CoreCheckError> {
    check_global_entries_against_typing(gt, frozen.global_type_entries())
}

/// Counted variant of `frozen_compatible_with_global_typing` (using DAG-memoized
/// metered type equality so shared `CoreType` DAGs stay bounded).
pub fn counted_frozen_compatible_with_global_typing<G: Ord>(
    remaining: u64,
    gt: &GlobalTyping<G>,
    frozen: &FrozenCheckedCore<G>,
) -> (Result<(), CountedCoreFailure<CoreCheckError>>, u64) {
    let mut rem = remaining;
    for (g, ty) in frozen.global_type_entries() {
        rem = match consume_core_structural_work(rem) {
            Ok(after) => after,
            Err(e) => return (Err(e.widen()), rem),
        };
        let Some(actual) = gt.lookup(g) else {
            return (
                Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::UnknownCoreGlobal,
                )),
                rem,
            );
        };
        let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
            rem = consume_core_structural_work(rem)?;
            Ok(())
        };
        match actual.counted_eq_with(ty, &mut charge) {
            Ok(true) => {}
            Ok(false) => {
                return (
                    Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::InconsistentGlobalTyping {
                            expected: actual,
                            actual: ty.clone(),
                        },
                    )),
                    rem,
                );
            }
            Err(e) => return (Err(e), rem),
        }
    }
    (Ok(()), rem)
}

/// Verify that every global symbol recorded on `scoped` agrees with `gt`.
pub fn scoped_compatible_with_global_typing<G: Ord>(
    gt: &GlobalTyping<G>,
    scoped: &ScopedCheckedCore<G>,
) -> Result<(), CoreCheckError> {
    check_global_entries_against_typing(gt, scoped.global_type_entries())
}

/// Counted variant of `scoped_compatible_with_global_typing`.
pub fn counted_scoped_compatible_with_global_typing<G: Ord>(
    remaining: u64,
    gt: &GlobalTyping<G>,
    scoped: &ScopedCheckedCore<G>,
) -> (Result<(), CountedCoreFailure<CoreCheckError>>, u64) {
    counted_check_global_entries_against_typing(remaining, gt, scoped.global_type_entries())
}

fn verify_and_merge_sealed_globals<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    sealed: &GlobalTypeEvidence<G>,
    inferred: GlobalTypeEvidence<G>,
) -> Result<GlobalTypeEvidence<G>, CoreCheckError> {
    let Some(sealed_slice) = sealed.as_deref() else {
        return Ok(inferred);
    };
    check_global_entries_against_typing(gt, sealed_slice)?;
    merge_global_types(&inferred, sealed)
        .map_err(|(expected, actual)| CoreCheckError::InconsistentGlobalTyping { expected, actual })
}

fn counted_verify_and_merge_sealed_globals<G: Clone + Ord>(
    rem: &mut u64,
    gt: &GlobalTyping<G>,
    sealed: &GlobalTypeEvidence<G>,
    inferred: GlobalTypeEvidence<G>,
    use_dag_eq: bool,
) -> Result<GlobalTypeEvidence<G>, CountedCoreFailure<CoreCheckError>> {
    let Some(sealed_slice) = sealed.as_deref() else {
        return Ok(inferred);
    };
    let inferred_slice = inferred.as_deref().unwrap_or(&[]);
    let mut has_extras = false;
    for (g, sealed_ty) in sealed_slice {
        if let Ok(idx) = inferred_slice.binary_search_by(|(ig, _)| ig.cmp(g)) {
            let inf_ty = &inferred_slice[idx].1;
            let eq = if use_dag_eq {
                let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
                    *rem = consume_core_structural_work(*rem)?;
                    Ok(())
                };
                inf_ty.counted_eq_with(sealed_ty, &mut charge)?
            } else {
                // `g` appeared syntactically in `term`, so its type was already
                // checked and charged during `infer_canonical_core_counted`.
                *inf_ty == *sealed_ty
            };
            if !eq {
                return Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::InconsistentGlobalTyping {
                        expected: inf_ty.clone(),
                        actual: sealed_ty.clone(),
                    },
                ));
            }
        } else {
            has_extras = true;
            *rem = consume_core_structural_work(*rem)?;
            let Some(actual) = gt.lookup(g) else {
                return Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::UnknownCoreGlobal,
                ));
            };
            if use_dag_eq {
                let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
                    *rem = consume_core_structural_work(*rem)?;
                    Ok(())
                };
                if !actual.counted_eq_with(sealed_ty, &mut charge)? {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::InconsistentGlobalTyping {
                            expected: actual,
                            actual: sealed_ty.clone(),
                        },
                    ));
                }
            } else {
                counted_require_type(
                    rem,
                    &actual,
                    sealed_ty,
                    CoreCheckError::InconsistentGlobalTyping {
                        expected: actual.clone(),
                        actual: sealed_ty.clone(),
                    },
                )?;
            }
        }
    }
    if !has_extras {
        return Ok(inferred);
    }
    merge_global_types(&inferred, sealed).map_err(|(expected, actual)| {
        CountedCoreFailure::OperationFailed(CoreCheckError::InconsistentGlobalTyping {
            expected,
            actual,
        })
    })
}

/// Verify pairwise global-typing compatibility between `target` and every
/// checked term in `extra`, returning `target` with the merged global type
/// evidence sealed onto it.
pub fn scoped_with_merged_globals<G: Clone + Ord>(
    target: &ScopedCheckedCore<G>,
    extra: &[&ScopedCheckedCore<G>],
) -> Result<ScopedCheckedCore<G>, CoreCheckError> {
    let mut merged = target.global_types.clone();
    for item in extra {
        merged =
            merge_global_types(&merged, &item.global_types).map_err(|(expected, actual)| {
                CoreCheckError::InconsistentGlobalTyping { expected, actual }
            })?;
    }
    Ok(ScopedCheckedCore::seal_with_globals(
        target.context.clone(),
        target.core_type.clone(),
        target.term.clone(),
        merged,
    ))
}

/// Counted variant of `scoped_with_merged_globals`.
pub fn counted_scoped_with_merged_globals<G: Clone + Ord>(
    remaining: u64,
    target: &ScopedCheckedCore<G>,
    extra: &[&ScopedCheckedCore<G>],
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let mut rem = remaining;
    let mut merged = target.global_types.clone();
    for item in extra {
        match counted_merge_global_types(&mut rem, &merged, &item.global_types) {
            Ok(Ok(next)) => merged = next,
            Ok(Err((expected, actual))) => {
                return (
                    Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::InconsistentGlobalTyping { expected, actual },
                    )),
                    rem,
                );
            }
            Err(e) => return (Err(e.widen()), rem),
        }
    }
    (
        Ok(ScopedCheckedCore::seal_with_globals(
            target.context.clone(),
            target.core_type.clone(),
            target.term.clone(),
            merged,
        )),
        rem,
    )
}

/// A closed, type-checked canonical term. Fields are strictly private so no
/// caller outside `felix-core` can forge checked evidence.
#[derive(Clone)]
pub struct FrozenCheckedCore<G> {
    core_type: CoreType,
    term: CanonicalTerm<G>,
    global_types: GlobalTypeEvidence<G>,
}

impl<G: fmt::Debug> FrozenCheckedCore<G> {
    /// Iterative, budget-sharing debug formatter (`R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        if *remaining == 0 {
            return f.write_str("<...>");
        }
        *remaining -= 1;
        f.write_str("FrozenCheckedCore { core_type: ")?;
        self.core_type.fmt_debug_bounded(f, remaining)?;
        f.write_str(", term: ")?;
        self.term.fmt_debug_bounded(f, remaining)?;
        f.write_str(" }")
    }
}

impl<G: fmt::Debug> fmt::Debug for FrozenCheckedCore<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = crate::types::MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

impl<G: PartialEq> PartialEq for FrozenCheckedCore<G> {
    fn eq(&self, other: &Self) -> bool {
        self.core_type == other.core_type && self.term == other.term
    }
}

impl<G: Eq> Eq for FrozenCheckedCore<G> {}

impl<G: Ord> PartialOrd for FrozenCheckedCore<G> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<G: Ord> Ord for FrozenCheckedCore<G> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.core_type
            .cmp(&other.core_type)
            .then_with(|| self.term.cmp(&other.term))
    }
}

impl<G> FrozenCheckedCore<G> {
    #[inline]
    pub(crate) fn seal(core_type: CoreType, term: CanonicalTerm<G>) -> Self {
        Self {
            core_type,
            term,
            global_types: None,
        }
    }

    #[inline]
    pub(crate) fn seal_with_globals(
        core_type: CoreType,
        term: CanonicalTerm<G>,
        global_types: GlobalTypeEvidence<G>,
    ) -> Self {
        Self {
            core_type,
            term,
            global_types,
        }
    }

    #[inline]
    pub fn core_type(&self) -> &CoreType {
        &self.core_type
    }

    #[inline]
    pub fn term(&self) -> &CanonicalTerm<G> {
        &self.term
    }

    #[inline]
    pub fn global_type_entries(&self) -> &[(G, CoreType)] {
        self.global_types.as_deref().unwrap_or(&[])
    }

    pub fn globals(&self) -> BTreeSet<G>
    where
        G: Clone + Ord,
    {
        self.term.globals()
    }

    /// Admit an already checked closed term into another visible snapshot,
    /// re-checking well-typedness and preserving its checked `CoreType` under
    /// `global_typing` so cross-closure global type confusion is impossible.
    pub fn admit(&self, global_typing: &GlobalTyping<G>) -> Result<Self, CoreCheckError>
    where
        G: Clone + Ord,
    {
        let (actual, inferred_globals) =
            infer_canonical_core(global_typing, &CoreContext::empty(), &self.term)?;
        if actual != self.core_type {
            return Err(CoreCheckError::ExpectedCoreType {
                expected: self.core_type.clone(),
                actual,
            });
        }
        let global_types =
            verify_and_merge_sealed_globals(global_typing, &self.global_types, inferred_globals)?;
        Ok(Self::seal_with_globals(
            self.core_type.clone(),
            self.term.clone(),
            global_types,
        ))
    }

    /// Budgeted DAG-memoized admission of an already checked closed term under
    /// `global_typing`, failing closed with `StructuralWorkExhausted` if
    /// `remaining` work units are exhausted.
    pub fn admit_with_budget(
        &self,
        global_typing: &GlobalTyping<G>,
        remaining: u64,
    ) -> (Result<Self, CountedCoreFailure<CoreCheckError>>, u64)
    where
        G: Clone + Ord,
    {
        let mut rem = remaining;
        let result = (|| {
            let (actual, inferred_globals) = infer_canonical_core_inner(
                global_typing,
                &CoreContext::empty(),
                &self.term,
                Some(&mut rem),
            )?;
            let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
                rem = consume_core_structural_work(rem)?;
                Ok(())
            };
            if !actual.counted_eq_with(&self.core_type, &mut charge)? {
                return Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::ExpectedCoreType {
                        expected: self.core_type.clone(),
                        actual,
                    },
                ));
            }
            let global_types = counted_verify_and_merge_sealed_globals(
                &mut rem,
                global_typing,
                &self.global_types,
                inferred_globals,
                true,
            )?;
            Ok(Self::seal_with_globals(
                self.core_type.clone(),
                self.term.clone(),
                global_types,
            ))
        })();
        (result, rem)
    }

    /// Regard a closed term under a larger lexical context.
    pub fn embed_in_context(&self, context: CoreContext) -> ScopedCheckedCore<G>
    where
        G: Clone,
    {
        ScopedCheckedCore::seal_with_globals(
            context,
            self.core_type.clone(),
            self.term.clone(),
            self.global_types.clone(),
        )
    }
}

impl FrozenCheckedCore<Infallible> {
    /// Eliminate an impossible global namespace without changing checked evidence.
    pub fn eliminate_void<G>(&self) -> FrozenCheckedCore<G> {
        let term = eliminate_void_term(&self.term);
        FrozenCheckedCore::seal(self.core_type.clone(), term)
    }
}

/// A checked canonical term relative to the listed nearest-first binders.
/// Carries no fact authority; fields are strictly private.
#[derive(Clone)]
pub struct ScopedCheckedCore<G> {
    context: CoreContext,
    core_type: CoreType,
    term: CanonicalTerm<G>,
    global_types: GlobalTypeEvidence<G>,
}

impl<G: fmt::Debug> ScopedCheckedCore<G> {
    /// Iterative, budget-sharing debug formatter (`R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        if *remaining == 0 {
            return f.write_str("<...>");
        }
        *remaining -= 1;
        f.write_str("ScopedCheckedCore { context: ")?;
        self.context.fmt_debug_bounded(f, remaining)?;
        f.write_str(", core_type: ")?;
        self.core_type.fmt_debug_bounded(f, remaining)?;
        f.write_str(", term: ")?;
        self.term.fmt_debug_bounded(f, remaining)?;
        f.write_str(" }")
    }
}

impl<G: fmt::Debug> fmt::Debug for ScopedCheckedCore<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = crate::types::MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

impl<G: PartialEq> PartialEq for ScopedCheckedCore<G> {
    fn eq(&self, other: &Self) -> bool {
        self.context == other.context
            && self.core_type == other.core_type
            && self.term == other.term
    }
}

impl<G: Eq> Eq for ScopedCheckedCore<G> {}

impl<G: Ord> PartialOrd for ScopedCheckedCore<G> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<G: Ord> Ord for ScopedCheckedCore<G> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.context
            .cmp(&other.context)
            .then_with(|| self.core_type.cmp(&other.core_type))
            .then_with(|| self.term.cmp(&other.term))
    }
}

impl<G> ScopedCheckedCore<G> {
    #[inline]
    pub(crate) fn seal(context: CoreContext, core_type: CoreType, term: CanonicalTerm<G>) -> Self {
        Self {
            context,
            core_type,
            term,
            global_types: None,
        }
    }

    #[inline]
    pub(crate) fn seal_with_globals(
        context: CoreContext,
        core_type: CoreType,
        term: CanonicalTerm<G>,
        global_types: GlobalTypeEvidence<G>,
    ) -> Self {
        Self {
            context,
            core_type,
            term,
            global_types,
        }
    }

    #[inline]
    pub fn context(&self) -> &CoreContext {
        &self.context
    }

    #[inline]
    pub fn core_type(&self) -> &CoreType {
        &self.core_type
    }

    #[inline]
    pub fn term(&self) -> &CanonicalTerm<G> {
        &self.term
    }

    #[inline]
    pub fn global_type_entries(&self) -> &[(G, CoreType)] {
        self.global_types.as_deref().unwrap_or(&[])
    }

    /// Admit an already checked scoped term into another visible snapshot,
    /// re-checking well-typedness under `global_typing` and its own lexical
    /// context so cross-closure global type confusion is impossible.
    pub fn admit(&self, global_typing: &GlobalTyping<G>) -> Result<Self, CoreCheckError>
    where
        G: Clone + Ord,
    {
        let (actual, inferred_globals) =
            infer_canonical_core(global_typing, &self.context, &self.term)?;
        if actual != self.core_type {
            return Err(CoreCheckError::ExpectedCoreType {
                expected: self.core_type.clone(),
                actual,
            });
        }
        let global_types =
            verify_and_merge_sealed_globals(global_typing, &self.global_types, inferred_globals)?;
        Ok(Self::seal_with_globals(
            self.context.clone(),
            self.core_type.clone(),
            self.term.clone(),
            global_types,
        ))
    }

    /// Budgeted DAG-memoized admission of an already checked scoped term under
    /// `global_typing`, failing closed with `StructuralWorkExhausted` if
    /// `remaining` work units are exhausted.
    pub fn admit_with_budget(
        &self,
        global_typing: &GlobalTyping<G>,
        remaining: u64,
    ) -> (Result<Self, CountedCoreFailure<CoreCheckError>>, u64)
    where
        G: Clone + Ord,
    {
        let mut rem = remaining;
        let result = (|| {
            let (actual, inferred_globals) = infer_canonical_core_inner(
                global_typing,
                &self.context,
                &self.term,
                Some(&mut rem),
            )?;
            let mut charge = || -> Result<(), CountedCoreFailure<CoreCheckError>> {
                rem = consume_core_structural_work(rem)?;
                Ok(())
            };
            if !actual.counted_eq_with(&self.core_type, &mut charge)? {
                return Err(CountedCoreFailure::OperationFailed(
                    CoreCheckError::ExpectedCoreType {
                        expected: self.core_type.clone(),
                        actual,
                    },
                ));
            }
            let global_types = counted_verify_and_merge_sealed_globals(
                &mut rem,
                global_typing,
                &self.global_types,
                inferred_globals,
                true,
            )?;
            Ok(Self::seal_with_globals(
                self.context.clone(),
                self.core_type.clone(),
                self.term.clone(),
                global_types,
            ))
        })();
        (result, rem)
    }

    pub fn close(&self) -> Option<FrozenCheckedCore<G>>
    where
        G: Clone,
    {
        if self.context.is_empty() {
            Some(FrozenCheckedCore::seal_with_globals(
                self.core_type.clone(),
                self.term.clone(),
                self.global_types.clone(),
            ))
        } else {
            None
        }
    }
}

impl ScopedCheckedCore<Infallible> {
    pub fn eliminate_void<G>(&self) -> ScopedCheckedCore<G> {
        let term = eliminate_void_term(&self.term);
        ScopedCheckedCore::seal(self.context.clone(), self.core_type.clone(), term)
    }
}

// ---------------------------------------------------------------------------
// Counted identity & ordering
// ---------------------------------------------------------------------------

pub const CORE_DIFFERENCE_PATH_LIMIT: usize = 12;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CoreDifferenceKind {
    ConstructorDifference,
    AtomDifference,
    TypeDifference,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CoreDifferenceStep {
    FirstChild,
    SecondChild,
    BodyChild,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreIdentityDifference {
    pub kind: CoreDifferenceKind,
    pub path: Vec<CoreDifferenceStep>,
    pub truncated: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CountedIdentityResult {
    Identical,
    Different(CoreIdentityDifference),
}

/// Compare checked types under explicit structural work. One unit is charged
/// before inspecting each pair of type constructors.
pub fn counted_core_type_identity(
    remaining: u64,
    left: &CoreType,
    right: &CoreType,
) -> (Result<bool, CountedCoreFailure<Infallible>>, u64) {
    let mut rem = remaining;
    let mut stack = vec![(left, right)];
    while let Some((l, r)) = stack.pop() {
        rem = match consume_core_structural_work(rem) {
            Ok(after) => after,
            Err(e) => return (Err(e), rem),
        };
        match (l, r) {
            (CoreType::Prop, CoreType::Prop) | (CoreType::Set, CoreType::Set) => {}
            (CoreType::Arrow(ld, lc), CoreType::Arrow(rd, rc)) => {
                stack.push((lc, rc));
                stack.push((ld, rd));
            }
            _ => return (Ok(false), rem),
        }
    }
    (Ok(true), rem)
}

/// Compare nearest-first checked contexts. Each shared row and recursive type
/// constructor consumes structural work.
pub fn counted_core_type_list_identity(
    remaining: u64,
    left: &CoreContext,
    right: &CoreContext,
) -> (Result<bool, CountedCoreFailure<Infallible>>, u64) {
    let mut rem = remaining;
    let mut li = left.iter();
    let mut ri = right.iter();
    loop {
        match (li.next(), ri.next()) {
            (None, None) => return (Ok(true), rem),
            (Some(l), Some(r)) => {
                rem = match consume_core_structural_work(rem) {
                    Ok(after) => after,
                    Err(e) => return (Err(e), rem),
                };
                match counted_core_type_identity(rem, l, r) {
                    (Err(e), after) => return (Err(e), after),
                    (Ok(false), after) => return (Ok(false), after),
                    (Ok(true), after) => rem = after,
                }
            }
            _ => return (Ok(false), rem),
        }
    }
}

/// Exact structural identity without uncounted `Eq` shortcuts.
pub fn counted_canonical_identity<G: Eq>(
    remaining: u64,
    left: &CanonicalTerm<G>,
    right: &CanonicalTerm<G>,
) -> (Result<bool, CountedCoreFailure<Infallible>>, u64) {
    let (res, rem) = counted_canonical_identity_detailed(remaining, left, right);
    (
        res.map(|r| matches!(r, CountedIdentityResult::Identical)),
        rem,
    )
}

pub fn counted_canonical_identity_detailed<G: Eq>(
    remaining: u64,
    left: &CanonicalTerm<G>,
    right: &CanonicalTerm<G>,
) -> (
    Result<CountedIdentityResult, CountedCoreFailure<Infallible>>,
    u64,
) {
    enum IdentityTask<'a, G> {
        Compare {
            step: Option<CoreDifferenceStep>,
            left: &'a CanonicalTerm<G>,
            right: &'a CanonicalTerm<G>,
        },
        PopStep,
    }

    let make_diff = |kind: CoreDifferenceKind, path: &[CoreDifferenceStep]| {
        let truncated = path.len() > CORE_DIFFERENCE_PATH_LIMIT;
        let kept = if truncated {
            path[path.len() - CORE_DIFFERENCE_PATH_LIMIT..].to_vec()
        } else {
            path.to_vec()
        };
        CountedIdentityResult::Different(CoreIdentityDifference {
            kind,
            path: kept,
            truncated,
        })
    };

    let mut rem = remaining;
    let mut path: Vec<CoreDifferenceStep> = Vec::new();
    let mut stack: Vec<IdentityTask<'_, G>> = vec![IdentityTask::Compare {
        step: None,
        left,
        right,
    }];

    while let Some(task) = stack.pop() {
        match task {
            IdentityTask::PopStep => {
                path.pop();
            }
            IdentityTask::Compare { step, left, right } => {
                if let Some(s) = step {
                    path.push(s);
                    stack.push(IdentityTask::PopStep);
                }
                rem = match consume_core_structural_work(rem) {
                    Ok(after) => after,
                    Err(e) => return (Err(e), rem),
                };
                match (left, right) {
                    (CanonicalTerm::Bound(l), CanonicalTerm::Bound(r)) => {
                        if l != r {
                            return (
                                Ok(make_diff(CoreDifferenceKind::AtomDifference, &path)),
                                rem,
                            );
                        }
                    }
                    (CanonicalTerm::Global(l), CanonicalTerm::Global(r)) => {
                        if l != r {
                            return (
                                Ok(make_diff(CoreDifferenceKind::AtomDifference, &path)),
                                rem,
                            );
                        }
                    }
                    (CanonicalTerm::Intrinsic(l), CanonicalTerm::Intrinsic(r)) => {
                        if l != r {
                            return (
                                Ok(make_diff(CoreDifferenceKind::AtomDifference, &path)),
                                rem,
                            );
                        }
                    }
                    (CanonicalTerm::LogicalSelect(l), CanonicalTerm::LogicalSelect(r)) => {
                        match counted_core_type_identity(rem, l, r) {
                            (Err(e), r) => return (Err(e), r),
                            (Ok(true), r) => rem = r,
                            (Ok(false), r) => {
                                return (
                                    Ok(make_diff(CoreDifferenceKind::TypeDifference, &path)),
                                    r,
                                );
                            }
                        }
                    }
                    (CanonicalTerm::OpaqueInteger(l), CanonicalTerm::OpaqueInteger(r)) => {
                        if l != r {
                            return (
                                Ok(make_diff(CoreDifferenceKind::AtomDifference, &path)),
                                rem,
                            );
                        }
                    }
                    (CanonicalTerm::App(lf, la), CanonicalTerm::App(rf, ra))
                    | (CanonicalTerm::And(lf, la), CanonicalTerm::And(rf, ra))
                    | (CanonicalTerm::Or(lf, la), CanonicalTerm::Or(rf, ra))
                    | (CanonicalTerm::Imp(lf, la), CanonicalTerm::Imp(rf, ra)) => {
                        stack.push(IdentityTask::Compare {
                            step: Some(CoreDifferenceStep::SecondChild),
                            left: la,
                            right: ra,
                        });
                        stack.push(IdentityTask::Compare {
                            step: Some(CoreDifferenceStep::FirstChild),
                            left: lf,
                            right: rf,
                        });
                    }
                    (CanonicalTerm::Lam(lt, lb), CanonicalTerm::Lam(rt, rb))
                    | (CanonicalTerm::Forall(lt, lb), CanonicalTerm::Forall(rt, rb))
                    | (CanonicalTerm::Exists(lt, lb), CanonicalTerm::Exists(rt, rb)) => {
                        match counted_core_type_identity(rem, lt, rt) {
                            (Err(e), r) => return (Err(e), r),
                            (Ok(false), r) => {
                                return (
                                    Ok(make_diff(CoreDifferenceKind::TypeDifference, &path)),
                                    r,
                                );
                            }
                            (Ok(true), r) => {
                                rem = r;
                                stack.push(IdentityTask::Compare {
                                    step: Some(CoreDifferenceStep::BodyChild),
                                    left: lb,
                                    right: rb,
                                });
                            }
                        }
                    }
                    (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                    | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
                    (CanonicalTerm::Not(lp), CanonicalTerm::Not(rp)) => {
                        stack.push(IdentityTask::Compare {
                            step: Some(CoreDifferenceStep::BodyChild),
                            left: lp,
                            right: rp,
                        });
                    }
                    (CanonicalTerm::Eq(lt, lf, ls), CanonicalTerm::Eq(rt, rf, rs)) => {
                        match counted_core_type_identity(rem, lt, rt) {
                            (Err(e), r) => return (Err(e), r),
                            (Ok(false), r) => {
                                return (
                                    Ok(make_diff(CoreDifferenceKind::TypeDifference, &path)),
                                    r,
                                );
                            }
                            (Ok(true), r) => {
                                rem = r;
                                stack.push(IdentityTask::Compare {
                                    step: Some(CoreDifferenceStep::SecondChild),
                                    left: ls,
                                    right: rs,
                                });
                                stack.push(IdentityTask::Compare {
                                    step: Some(CoreDifferenceStep::FirstChild),
                                    left: lf,
                                    right: rf,
                                });
                            }
                        }
                    }
                    _ => {
                        return (
                            Ok(make_diff(CoreDifferenceKind::ConstructorDifference, &path)),
                            rem,
                        );
                    }
                }
            }
        }
    }

    (Ok(CountedIdentityResult::Identical), rem)
}

pub fn counted_canonical_ordering<G: Ord>(
    allowance: u64,
    left: &CanonicalTerm<G>,
    right: &CanonicalTerm<G>,
) -> (Result<Ordering, CountedCoreFailure<Infallible>>, u64) {
    let mut rem = allowance;
    let res = compare_canonical_with(
        &mut || {
            rem = consume_core_structural_work(rem)?;
            Ok(())
        },
        left,
        right,
    );
    (res, rem)
}

pub fn counted_scoped_core_identity<G: Eq>(
    remaining: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (Result<bool, CountedCoreFailure<Infallible>>, u64) {
    let (res, rem) = counted_scoped_core_identity_detailed(remaining, left, right);
    (
        res.map(|r| matches!(r, CountedIdentityResult::Identical)),
        rem,
    )
}

pub fn counted_scoped_core_identity_detailed<G: Eq>(
    remaining: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (
    Result<CountedIdentityResult, CountedCoreFailure<Infallible>>,
    u64,
) {
    let type_diff = || {
        CountedIdentityResult::Different(CoreIdentityDifference {
            kind: CoreDifferenceKind::TypeDifference,
            path: Vec::new(),
            truncated: false,
        })
    };
    match counted_core_type_list_identity(remaining, left.context(), right.context()) {
        (Err(e), r) => (Err(e), r),
        (Ok(false), r) => (Ok(type_diff()), r),
        (Ok(true), r) => match counted_core_type_identity(r, left.core_type(), right.core_type()) {
            (Err(e), r2) => (Err(e), r2),
            (Ok(false), r2) => (Ok(type_diff()), r2),
            (Ok(true), r2) => counted_canonical_identity_detailed(r2, left.term(), right.term()),
        },
    }
}

// ---------------------------------------------------------------------------
// Type inference & checking (uncounted + counted)
// ---------------------------------------------------------------------------

pub fn check_canonical_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    term: &CanonicalTerm<G>,
) -> Result<FrozenCheckedCore<G>, CoreCheckError> {
    let (ty, global_types) = infer_canonical_core(global_typing, &CoreContext::empty(), term)?;
    Ok(FrozenCheckedCore::seal_with_globals(
        ty,
        term.clone(),
        global_types,
    ))
}

pub fn check_scoped_canonical_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<ScopedCheckedCore<G>, CoreCheckError> {
    let (ty, global_types) = infer_canonical_core(global_typing, context, term)?;
    Ok(ScopedCheckedCore::seal_with_globals(
        context.clone(),
        ty,
        term.clone(),
        global_types,
    ))
}

/// Budgeted DAG-memoized scoped core type checking.
pub fn check_scoped_canonical_core_with_budget<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let mut rem = remaining;
    match infer_canonical_core_inner(global_typing, context, term, Some(&mut rem)) {
        Ok((ty, global_types)) => (
            Ok(ScopedCheckedCore::seal_with_globals(
                context.clone(),
                ty,
                term.clone(),
                global_types,
            )),
            rem,
        ),
        Err(e) => (Err(e), rem),
    }
}

fn charge_optional_budget(
    budget: &mut Option<&mut u64>,
    unbudgeted_work: &mut usize,
) -> Result<(), CountedCoreFailure<CoreCheckError>> {
    if let Some(rem) = budget.as_deref_mut() {
        *rem = consume_core_structural_work(*rem)?;
    } else {
        *unbudgeted_work = unbudgeted_work.saturating_add(1);
        if *unbudgeted_work > MAX_UNCOUNTED_OCCURRENCE_STATES {
            return Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::StructuralLimitExceeded,
            ));
        }
    }
    Ok(())
}

/// Compute free de Bruijn indices for every unique node in a `CanonicalTerm` DAG
/// iteratively bottom-up in `O(V)` DAG visits (optionally metered by `budget`).
fn compute_free_indices_dag<G>(
    root: &CanonicalTerm<G>,
    budget: &mut Option<&mut u64>,
    unbudgeted_work: &mut usize,
) -> Result<HashMap<usize, Arc<BTreeSet<usize>>>, CountedCoreFailure<CoreCheckError>> {
    enum Task<'a, G> {
        Enter(&'a CanonicalTerm<G>),
        FinishUnary(usize, &'a CanonicalTerm<G>),
        FinishBinary(usize, &'a CanonicalTerm<G>, &'a CanonicalTerm<G>),
        FinishBinder(usize, &'a CanonicalTerm<G>),
    }

    let empty = Arc::new(BTreeSet::new());
    let mut free_map: HashMap<usize, Arc<BTreeSet<usize>>> = HashMap::new();
    let mut stack = vec![Task::Enter(root)];

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(node) => {
                let ptr = node as *const CanonicalTerm<G> as usize;
                if free_map.contains_key(&ptr) {
                    continue;
                }
                charge_optional_budget(budget, unbudgeted_work)?;
                match node {
                    CanonicalTerm::Bound(index) => {
                        let mut s = BTreeSet::new();
                        s.insert(*index);
                        free_map.insert(ptr, Arc::new(s));
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        free_map.insert(ptr, Arc::clone(&empty));
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Task::FinishUnary(ptr, p.as_ref()));
                        stack.push(Task::Enter(p.as_ref()));
                    }
                    CanonicalTerm::App(l, r)
                    | CanonicalTerm::And(l, r)
                    | CanonicalTerm::Or(l, r)
                    | CanonicalTerm::Imp(l, r)
                    | CanonicalTerm::Eq(_, l, r) => {
                        stack.push(Task::FinishBinary(ptr, l.as_ref(), r.as_ref()));
                        stack.push(Task::Enter(r.as_ref()));
                        stack.push(Task::Enter(l.as_ref()));
                    }
                    CanonicalTerm::Lam(_, b)
                    | CanonicalTerm::Forall(_, b)
                    | CanonicalTerm::Exists(_, b) => {
                        stack.push(Task::FinishBinder(ptr, b.as_ref()));
                        stack.push(Task::Enter(b.as_ref()));
                    }
                }
            }
            Task::FinishUnary(ptr, child) => {
                let cp = child as *const CanonicalTerm<G> as usize;
                let set = Arc::clone(&free_map[&cp]);
                free_map.insert(ptr, set);
            }
            Task::FinishBinary(ptr, l, r) => {
                let lp = l as *const CanonicalTerm<G> as usize;
                let rp = r as *const CanonicalTerm<G> as usize;
                let fl = &free_map[&lp];
                let fr = &free_map[&rp];
                let merged = if fl.is_empty() {
                    Arc::clone(fr)
                } else if fr.is_empty() || Arc::ptr_eq(fl, fr) {
                    Arc::clone(fl)
                } else {
                    let (larger, smaller) = if fl.len() >= fr.len() {
                        (fl, fr)
                    } else {
                        (fr, fl)
                    };
                    let mut all_present = true;
                    for &idx in smaller.iter() {
                        charge_optional_budget(budget, unbudgeted_work)?;
                        if !larger.contains(&idx) {
                            all_present = false;
                            break;
                        }
                    }
                    if all_present {
                        Arc::clone(larger)
                    } else {
                        for _ in 0..larger.len() {
                            charge_optional_budget(budget, unbudgeted_work)?;
                        }
                        let mut s = (**larger).clone();
                        for &idx in smaller.iter() {
                            charge_optional_budget(budget, unbudgeted_work)?;
                            s.insert(idx);
                        }
                        Arc::new(s)
                    }
                };
                free_map.insert(ptr, merged);
            }
            Task::FinishBinder(ptr, body) => {
                let bp = body as *const CanonicalTerm<G> as usize;
                let fb = &free_map[&bp];
                let shifted = if fb.is_empty() {
                    Arc::clone(&empty)
                } else {
                    let mut s = BTreeSet::new();
                    for &idx in fb.iter() {
                        charge_optional_budget(budget, unbudgeted_work)?;
                        if idx > 0 {
                            s.insert(idx - 1);
                        }
                    }
                    if s.is_empty() {
                        Arc::clone(&empty)
                    } else {
                        Arc::new(s)
                    }
                };
                free_map.insert(ptr, shifted);
            }
        }
    }
    Ok(free_map)
}

/// DAG-memoized, metered interner for `&'a CoreType` values borrowed from an
/// immutable term/context for lifetime `'a`. Reuses one `hash_memo` across all
/// calls so shared `CoreType` DAG nodes are hashed at most once.
struct CoreTypeInterner<'a> {
    ptr_to_id: HashMap<usize, usize>,
    hash_memo: HashMap<usize, u64>,
    buckets: HashMap<u64, Vec<usize>>,
    types: Vec<&'a CoreType>,
}

impl<'a> CoreTypeInterner<'a> {
    fn new() -> Self {
        Self {
            ptr_to_id: HashMap::new(),
            hash_memo: HashMap::new(),
            buckets: HashMap::new(),
            types: Vec::new(),
        }
    }

    fn intern<E>(
        &mut self,
        ty: &'a CoreType,
        charge: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<usize, E> {
        let ptr = ty as *const CoreType as usize;
        if let Some(&id) = self.ptr_to_id.get(&ptr) {
            return Ok(id);
        }
        let h = ty.structural_hash_with_memo(&mut self.hash_memo, charge)?;
        if let Some(bucket) = self.buckets.get(&h) {
            for &id in bucket {
                if self.types[id].counted_eq_with(ty, charge)? {
                    self.ptr_to_id.insert(ptr, id);
                    return Ok(id);
                }
            }
        }
        let id = self.types.len();
        self.types.push(ty);
        self.buckets.entry(h).or_default().push(id);
        self.ptr_to_id.insert(ptr, id);
        Ok(id)
    }
}

fn infer_canonical_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    binders: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<(CoreType, GlobalTypeEvidence<G>), CoreCheckError> {
    match infer_canonical_core_inner(global_typing, binders, term, None) {
        Ok(ok) => Ok(ok),
        Err(CountedCoreFailure::OperationFailed(e)) => Err(e),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            unreachable!("unbudgeted infer_canonical_core cannot exhaust budget")
        }
    }
}

fn is_small_core_type(root: &CoreType, max_nodes: usize) -> bool {
    const TY_STACK_CAP: usize = 16;
    if matches!(root, CoreType::Set | CoreType::Prop) {
        return true;
    }
    let mut stack: [&CoreType; TY_STACK_CAP] = [root; TY_STACK_CAP];
    let mut sp = 1usize;
    let mut count = 0usize;
    while sp > 0 {
        sp -= 1;
        count += 1;
        if count > max_nodes {
            return false;
        }
        if let CoreType::Arrow(a, b) = stack[sp] {
            if sp + 2 > TY_STACK_CAP {
                return false;
            }
            stack[sp] = b.as_ref();
            stack[sp + 1] = a.as_ref();
            sp += 2;
        }
    }
    true
}

fn is_small_canonical_tree<G>(root: &CanonicalTerm<G>, max_nodes: usize) -> bool {
    const STACK_CAP: usize = 64;
    const MAX_SMALL_TYPE_NODES: usize = 16;
    let is_simple_ty = |ty: &CoreType| is_small_core_type(ty, MAX_SMALL_TYPE_NODES);
    let mut stack: [&CanonicalTerm<G>; STACK_CAP] = [root; STACK_CAP];
    let mut sp = 1usize;
    let mut count = 0usize;
    while sp > 0 {
        sp -= 1;
        count += 1;
        if count > max_nodes {
            return false;
        }
        match stack[sp] {
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::LogicalSelect(ty) => {
                if !is_simple_ty(ty) {
                    return false;
                }
            }
            CanonicalTerm::Not(b) => {
                if sp >= STACK_CAP {
                    return false;
                }
                stack[sp] = b.as_ref();
                sp += 1;
            }
            CanonicalTerm::Lam(ty, b)
            | CanonicalTerm::Forall(ty, b)
            | CanonicalTerm::Exists(ty, b) => {
                if !is_simple_ty(ty) || sp >= STACK_CAP {
                    return false;
                }
                stack[sp] = b.as_ref();
                sp += 1;
            }
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r) => {
                if sp + 2 > STACK_CAP {
                    return false;
                }
                stack[sp] = r.as_ref();
                stack[sp + 1] = l.as_ref();
                sp += 2;
            }
            CanonicalTerm::Eq(ty, l, r) => {
                if !is_simple_ty(ty) || sp + 2 > STACK_CAP {
                    return false;
                }
                stack[sp] = r.as_ref();
                stack[sp + 1] = l.as_ref();
                sp += 2;
            }
        }
    }
    true
}

/// Fast single-pass iterative type checker for small trees (`<= 48` total nodes),
/// avoiding `compute_free_indices_dag`, `CoreTypeInterner`, and per-node `free_tys`
/// `HashMap`/`Vec` allocations (`R13-G7-P2-8`), while preserving exact left-to-right
/// error precedence and site-local `UnboundCoreIndex` (`R13-G1-2`).
fn infer_small_canonical_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    binders: &CoreContext,
    term: &CanonicalTerm<G>,
    budget: &mut Option<&mut u64>,
    unbudgeted_work: &mut usize,
) -> Result<(CoreType, GlobalTypeEvidence<G>), CountedCoreFailure<CoreCheckError>> {
    enum SmallTask<'a, G> {
        Enter(&'a CanonicalTerm<G>),
        CheckPropLeft,
        CheckImpLeft,
        CheckEqLeft(&'a CoreType),
        Finish(&'a CanonicalTerm<G>, bool),
    }

    let mut local_binders: Vec<&CoreType> = Vec::new();
    let mut seen_globals: Vec<(G, CoreType)> = Vec::new();
    let mut stack: Vec<SmallTask<'_, G>> = Vec::with_capacity(16);
    stack.push(SmallTask::Enter(term));
    let mut results: Vec<CoreType> = Vec::with_capacity(8);

    while let Some(task) = stack.pop() {
        match task {
            SmallTask::Enter(node) => {
                charge_optional_budget(budget, unbudgeted_work)?;
                match node {
                    CanonicalTerm::Bound(index) => {
                        if let Some(pos) = index
                            .checked_add(1)
                            .and_then(|o| local_binders.len().checked_sub(o))
                        {
                            results.push(local_binders[pos].clone());
                        } else {
                            let outer_idx = *index - local_binders.len();
                            let mut found = None;
                            for (pos, ty) in binders.iter().enumerate() {
                                if pos == outer_idx {
                                    found = Some(ty.clone());
                                    break;
                                }
                                charge_optional_budget(budget, unbudgeted_work)?;
                            }
                            let Some(ty) = found else {
                                return Err(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::UnboundCoreIndex(*index),
                                ));
                            };
                            results.push(ty);
                        }
                    }
                    CanonicalTerm::Global(g) => {
                        let ty =
                            global_typing
                                .lookup(g)
                                .ok_or(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::UnknownCoreGlobal,
                                ))?;
                        if let Some((_, prev)) = seen_globals.iter().find(|(k, _)| k == g) {
                            let mut charge = || charge_optional_budget(budget, unbudgeted_work);
                            if !prev.counted_eq_with(&ty, &mut charge)? {
                                return Err(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::InconsistentGlobalTyping {
                                        expected: prev.clone(),
                                        actual: ty,
                                    },
                                ));
                            }
                        } else {
                            seen_globals.push((g.clone(), ty.clone()));
                        }
                        results.push(ty);
                    }
                    CanonicalTerm::Intrinsic(tag) => results.push(tag.core_type()),
                    CanonicalTerm::LogicalSelect(ty) => {
                        results.push(ty.clone().logical_selection_type());
                    }
                    CanonicalTerm::OpaqueInteger(_) => results.push(CoreType::Set),
                    CanonicalTerm::Falsum | CanonicalTerm::Truth => results.push(CoreType::Prop),
                    CanonicalTerm::Not(p) => {
                        stack.push(SmallTask::Finish(node, false));
                        stack.push(SmallTask::Enter(p));
                    }
                    CanonicalTerm::App(l, r) => {
                        stack.push(SmallTask::Finish(node, false));
                        stack.push(SmallTask::Enter(r));
                        stack.push(SmallTask::Enter(l));
                    }
                    CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                        stack.push(SmallTask::Finish(node, false));
                        stack.push(SmallTask::Enter(r));
                        stack.push(SmallTask::CheckPropLeft);
                        stack.push(SmallTask::Enter(l));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(SmallTask::Finish(node, false));
                        stack.push(SmallTask::Enter(r));
                        stack.push(SmallTask::CheckImpLeft);
                        stack.push(SmallTask::Enter(l));
                    }
                    CanonicalTerm::Eq(operand, l, r) => {
                        stack.push(SmallTask::Finish(node, false));
                        stack.push(SmallTask::Enter(r));
                        stack.push(SmallTask::CheckEqLeft(operand));
                        stack.push(SmallTask::Enter(l));
                    }
                    CanonicalTerm::Lam(binder, body)
                    | CanonicalTerm::Forall(binder, body)
                    | CanonicalTerm::Exists(binder, body) => {
                        local_binders.push(binder);
                        stack.push(SmallTask::Finish(node, true));
                        stack.push(SmallTask::Enter(body));
                    }
                }
            }
            SmallTask::CheckPropLeft => {
                let l_ty = results.pop().expect("binop lhs type");
                if l_ty != CoreType::Prop {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::Prop,
                            actual: l_ty,
                        },
                    ));
                }
            }
            SmallTask::CheckImpLeft => {
                let l_ty = results.pop().expect("imp lhs type");
                if l_ty != CoreType::Prop {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::ImplicationOperandTypeMismatch(l_ty),
                    ));
                }
            }
            SmallTask::CheckEqLeft(operand) => {
                let l_ty = results.pop().expect("eq lhs type");
                let mut charge = || charge_optional_budget(budget, unbudgeted_work);
                if !l_ty.counted_eq_with(operand, &mut charge)? {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::EqualityOperandTypeMismatch {
                            expected: operand.clone(),
                            actual: l_ty,
                        },
                    ));
                }
            }
            SmallTask::Finish(node, pop_binder) => {
                if pop_binder {
                    local_binders.pop();
                }
                let ty = match node {
                    CanonicalTerm::App(_, _) => {
                        let a_ty = results.pop().expect("app arg type");
                        let f_ty = results.pop().expect("app fn type");
                        match &f_ty {
                            CoreType::Arrow(expected, result) => {
                                let mut charge = || charge_optional_budget(budget, unbudgeted_work);
                                if expected.counted_eq_with(&a_ty, &mut charge)? {
                                    (**result).clone()
                                } else {
                                    return Err(CountedCoreFailure::OperationFailed(
                                        CoreCheckError::ApplicationArgumentTypeMismatch {
                                            expected: (**expected).clone(),
                                            actual: a_ty,
                                        },
                                    ));
                                }
                            }
                            _ => {
                                return Err(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::AppliedNonFunction(f_ty),
                                ));
                            }
                        }
                    }
                    CanonicalTerm::Lam(binder, _) => {
                        let body_ty = results.pop().expect("lam body type");
                        CoreType::arrow(binder.clone(), body_ty)
                    }
                    CanonicalTerm::Not(_) => {
                        let p_ty = results.pop().expect("not operand type");
                        if p_ty == CoreType::Prop {
                            CoreType::Prop
                        } else {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ExpectedCoreType {
                                    expected: CoreType::Prop,
                                    actual: p_ty,
                                },
                            ));
                        }
                    }
                    CanonicalTerm::And(_, _) | CanonicalTerm::Or(_, _) => {
                        let r_ty = results.pop().expect("binop rhs type");
                        if r_ty != CoreType::Prop {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ExpectedCoreType {
                                    expected: CoreType::Prop,
                                    actual: r_ty,
                                },
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Imp(_, _) => {
                        let r_ty = results.pop().expect("imp rhs type");
                        if r_ty != CoreType::Prop {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ImplicationOperandTypeMismatch(r_ty),
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Eq(operand, _, _) => {
                        let r_ty = results.pop().expect("eq rhs type");
                        let mut charge = || charge_optional_budget(budget, unbudgeted_work);
                        if !r_ty.counted_eq_with(operand, &mut charge)? {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::EqualityOperandTypeMismatch {
                                    expected: operand.clone(),
                                    actual: r_ty,
                                },
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Forall(_, _) | CanonicalTerm::Exists(_, _) => {
                        let b_ty = results.pop().expect("quantifier body type");
                        if b_ty == CoreType::Prop {
                            CoreType::Prop
                        } else {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::QuantifierBodyTypeMismatch(b_ty),
                            ));
                        }
                    }
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => unreachable!("leaves finish in Enter"),
                };
                results.push(ty);
            }
        }
    }

    let evidence = if seen_globals.is_empty() {
        None
    } else {
        seen_globals.sort_by(|a, b| a.0.cmp(&b.0));
        Some(Arc::from(seen_globals))
    };
    Ok((results.pop().expect("root inferred type"), evidence))
}

fn infer_canonical_core_inner<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    binders: &CoreContext,
    term: &CanonicalTerm<G>,
    mut budget: Option<&mut u64>,
) -> Result<(CoreType, GlobalTypeEvidence<G>), CountedCoreFailure<CoreCheckError>> {
    let mut unbudgeted_work: usize = 0;
    // Zero-allocation fast path for leaf terms.
    match term {
        CanonicalTerm::Bound(index) => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            for (pos, ty) in binders.iter().enumerate() {
                if pos == *index {
                    return Ok((ty.clone(), None));
                }
                charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            }
            return Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::UnboundCoreIndex(*index),
            ));
        }
        CanonicalTerm::Global(g) => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            let ty = global_typing
                .lookup(g)
                .ok_or(CountedCoreFailure::OperationFailed(
                    CoreCheckError::UnknownCoreGlobal,
                ))?;
            return Ok((ty.clone(), single_global_type(g, &ty)));
        }
        CanonicalTerm::Intrinsic(tag) => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            return Ok((tag.core_type(), None));
        }
        CanonicalTerm::LogicalSelect(ty) => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            return Ok((ty.clone().logical_selection_type(), None));
        }
        CanonicalTerm::OpaqueInteger(_) => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            return Ok((CoreType::Set, None));
        }
        CanonicalTerm::Falsum | CanonicalTerm::Truth => {
            charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
            return Ok((CoreType::Prop, None));
        }
        _ => {}
    }

    if (budget.is_none() || binders.len() <= 32) && is_small_canonical_tree(term, 48) {
        return infer_small_canonical_core(
            global_typing,
            binders,
            term,
            &mut budget,
            &mut unbudgeted_work,
        );
    }

    type InferMemoKey = (usize, Vec<(usize, usize)>);

    enum InferTask<'a, G> {
        Enter(&'a CanonicalTerm<G>),
        CheckPropLeft,
        CheckImpLeft,
        CheckEqLeft(&'a CoreType),
        Finish(&'a CanonicalTerm<G>, Option<InferMemoKey>, bool),
    }

    let free_indices = compute_free_indices_dag(term, &mut budget, &mut unbudgeted_work)?;
    let mut seen_globals: BTreeMap<G, CoreType> = BTreeMap::new();
    let mut type_interner: CoreTypeInterner<'_> = CoreTypeInterner::new();
    // Outermost-to-innermost binder type stack with pre-interned type IDs for O(1) memo keys.
    let env_cap = match budget.as_deref() {
        Some(&rem) => binders
            .len()
            .min(usize::try_from(rem).unwrap_or(usize::MAX)),
        None => binders.len().min(MAX_UNCOUNTED_OCCURRENCE_STATES),
    };
    let mut env_stack: Vec<(&CoreType, usize)> = Vec::with_capacity(env_cap);
    for b_ty in binders.iter() {
        let mut charge = || charge_optional_budget(&mut budget, &mut unbudgeted_work);
        let id = type_interner.intern(b_ty, &mut charge)?;
        env_stack.push((b_ty, id));
    }
    env_stack.reverse();
    let mut memo: HashMap<InferMemoKey, CoreType> = HashMap::new();
    let mut stack: Vec<InferTask<'_, G>> = vec![InferTask::Enter(term)];
    let mut results: Vec<CoreType> = Vec::new();

    while let Some(task) = stack.pop() {
        match task {
            InferTask::Enter(node) => {
                charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
                let ptr = node as *const CanonicalTerm<G> as usize;
                let free = &free_indices[&ptr];
                let free_cap = match budget.as_deref() {
                    Some(&rem) => free.len().min(usize::try_from(rem).unwrap_or(usize::MAX)),
                    None => free.len().min(MAX_UNCOUNTED_OCCURRENCE_STATES),
                };
                // Skip memoization if any free index is unbound so traversal descends
                // left-to-right and reports the exact site-local `UnboundCoreIndex`
                // and earlier sibling error precedence (`R13-G1-2`).
                let mut free_tys = Vec::with_capacity(free_cap);
                let mut all_bound = true;
                for &idx in free.iter() {
                    charge_optional_budget(&mut budget, &mut unbudgeted_work)?;
                    let Some(pos) = idx
                        .checked_add(1)
                        .and_then(|offset| env_stack.len().checked_sub(offset))
                    else {
                        all_bound = false;
                        break;
                    };
                    free_tys.push((idx, env_stack[pos].1));
                }
                let key: Option<InferMemoKey> = if all_bound {
                    Some((ptr, free_tys))
                } else {
                    None
                };
                if !matches!(node, CanonicalTerm::Global(_)) {
                    if let Some(ref k) = key {
                        if let Some(ty) = memo.get(k) {
                            results.push(ty.clone());
                            continue;
                        }
                    }
                }
                match node {
                    CanonicalTerm::Bound(index) => {
                        let Some(pos) = index
                            .checked_add(1)
                            .and_then(|offset| env_stack.len().checked_sub(offset))
                        else {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::UnboundCoreIndex(*index),
                            ));
                        };
                        let ty = env_stack[pos].0.clone();
                        if let Some(k) = key {
                            memo.insert(k, ty.clone());
                        }
                        results.push(ty);
                    }
                    CanonicalTerm::Global(g) => {
                        let ty =
                            global_typing
                                .lookup(g)
                                .ok_or(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::UnknownCoreGlobal,
                                ))?;
                        if let Some(prev) = seen_globals.get(g) {
                            let mut charge =
                                || charge_optional_budget(&mut budget, &mut unbudgeted_work);
                            if !prev.counted_eq_with(&ty, &mut charge)? {
                                return Err(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::InconsistentGlobalTyping {
                                        expected: prev.clone(),
                                        actual: ty,
                                    },
                                ));
                            }
                        } else {
                            seen_globals.insert(g.clone(), ty.clone());
                        }
                        results.push(ty);
                    }
                    CanonicalTerm::Intrinsic(tag) => {
                        let ty = tag.core_type();
                        if let Some(k) = key {
                            memo.insert(k, ty.clone());
                        }
                        results.push(ty);
                    }
                    CanonicalTerm::LogicalSelect(ty) => {
                        let sel_ty = ty.clone().logical_selection_type();
                        if let Some(k) = key {
                            memo.insert(k, sel_ty.clone());
                        }
                        results.push(sel_ty);
                    }
                    CanonicalTerm::OpaqueInteger(_) => {
                        if let Some(k) = key {
                            memo.insert(k, CoreType::Set);
                        }
                        results.push(CoreType::Set);
                    }
                    CanonicalTerm::Falsum | CanonicalTerm::Truth => {
                        if let Some(k) = key {
                            memo.insert(k, CoreType::Prop);
                        }
                        results.push(CoreType::Prop);
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(InferTask::Finish(node, key, false));
                        stack.push(InferTask::Enter(p));
                    }
                    CanonicalTerm::App(l, r) => {
                        stack.push(InferTask::Finish(node, key, false));
                        stack.push(InferTask::Enter(r));
                        stack.push(InferTask::Enter(l));
                    }
                    CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                        stack.push(InferTask::Finish(node, key, false));
                        stack.push(InferTask::Enter(r));
                        stack.push(InferTask::CheckPropLeft);
                        stack.push(InferTask::Enter(l));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(InferTask::Finish(node, key, false));
                        stack.push(InferTask::Enter(r));
                        stack.push(InferTask::CheckImpLeft);
                        stack.push(InferTask::Enter(l));
                    }
                    CanonicalTerm::Eq(operand, l, r) => {
                        stack.push(InferTask::Finish(node, key, false));
                        stack.push(InferTask::Enter(r));
                        stack.push(InferTask::CheckEqLeft(operand));
                        stack.push(InferTask::Enter(l));
                    }
                    CanonicalTerm::Lam(binder, body)
                    | CanonicalTerm::Forall(binder, body)
                    | CanonicalTerm::Exists(binder, body) => {
                        let mut charge =
                            || charge_optional_budget(&mut budget, &mut unbudgeted_work);
                        let binder_id = type_interner.intern(binder, &mut charge)?;
                        env_stack.push((binder, binder_id));
                        stack.push(InferTask::Finish(node, key, true));
                        stack.push(InferTask::Enter(body));
                    }
                }
            }
            InferTask::CheckPropLeft => {
                let l_ty = results.pop().expect("binop lhs type");
                if l_ty != CoreType::Prop {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::Prop,
                            actual: l_ty,
                        },
                    ));
                }
            }
            InferTask::CheckImpLeft => {
                let l_ty = results.pop().expect("imp lhs type");
                if l_ty != CoreType::Prop {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::ImplicationOperandTypeMismatch(l_ty),
                    ));
                }
            }
            InferTask::CheckEqLeft(operand) => {
                let l_ty = results.pop().expect("eq lhs type");
                let mut charge = || charge_optional_budget(&mut budget, &mut unbudgeted_work);
                if !l_ty.counted_eq_with(operand, &mut charge)? {
                    return Err(CountedCoreFailure::OperationFailed(
                        CoreCheckError::EqualityOperandTypeMismatch {
                            expected: operand.clone(),
                            actual: l_ty,
                        },
                    ));
                }
            }
            InferTask::Finish(node, key, pop_binder) => {
                if pop_binder {
                    env_stack.pop();
                }
                let ty = match node {
                    CanonicalTerm::App(_, _) => {
                        let a_ty = results.pop().expect("app arg type");
                        let f_ty = results.pop().expect("app fn type");
                        match &f_ty {
                            CoreType::Arrow(expected, result) => {
                                let mut charge =
                                    || charge_optional_budget(&mut budget, &mut unbudgeted_work);
                                if expected.counted_eq_with(&a_ty, &mut charge)? {
                                    (**result).clone()
                                } else {
                                    return Err(CountedCoreFailure::OperationFailed(
                                        CoreCheckError::ApplicationArgumentTypeMismatch {
                                            expected: (**expected).clone(),
                                            actual: a_ty,
                                        },
                                    ));
                                }
                            }
                            _ => {
                                return Err(CountedCoreFailure::OperationFailed(
                                    CoreCheckError::AppliedNonFunction(f_ty),
                                ))
                            }
                        }
                    }
                    CanonicalTerm::Lam(binder, _) => {
                        let body_ty = results.pop().expect("lam body type");
                        CoreType::arrow(binder.clone(), body_ty)
                    }
                    CanonicalTerm::Not(_) => {
                        let p_ty = results.pop().expect("not operand type");
                        if p_ty == CoreType::Prop {
                            CoreType::Prop
                        } else {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ExpectedCoreType {
                                    expected: CoreType::Prop,
                                    actual: p_ty,
                                },
                            ));
                        }
                    }
                    CanonicalTerm::And(_, _) | CanonicalTerm::Or(_, _) => {
                        let r_ty = results.pop().expect("binop rhs type");
                        if r_ty != CoreType::Prop {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ExpectedCoreType {
                                    expected: CoreType::Prop,
                                    actual: r_ty,
                                },
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Imp(_, _) => {
                        let r_ty = results.pop().expect("imp rhs type");
                        if r_ty != CoreType::Prop {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::ImplicationOperandTypeMismatch(r_ty),
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Eq(operand, _, _) => {
                        let r_ty = results.pop().expect("eq rhs type");
                        let mut charge =
                            || charge_optional_budget(&mut budget, &mut unbudgeted_work);
                        if !r_ty.counted_eq_with(operand, &mut charge)? {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::EqualityOperandTypeMismatch {
                                    expected: operand.clone(),
                                    actual: r_ty,
                                },
                            ));
                        }
                        CoreType::Prop
                    }
                    CanonicalTerm::Forall(_, _) | CanonicalTerm::Exists(_, _) => {
                        let b_ty = results.pop().expect("quantifier body type");
                        if b_ty == CoreType::Prop {
                            CoreType::Prop
                        } else {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::QuantifierBodyTypeMismatch(b_ty),
                            ));
                        }
                    }
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => unreachable!("leaves finish in Enter"),
                };
                if let Some(k) = key {
                    memo.insert(k, ty.clone());
                }
                results.push(ty);
            }
        }
    }

    Ok((
        results.pop().expect("root inferred type"),
        seal_global_types(seen_globals),
    ))
}

pub fn counted_check_scoped_canonical_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let mut rem = remaining;
    match infer_canonical_core_counted(global_typing, &mut rem, context, term) {
        Ok((ty, global_types)) => (
            Ok(ScopedCheckedCore::seal_with_globals(
                context.clone(),
                ty,
                term.clone(),
                global_types,
            )),
            rem,
        ),
        Err(e) => (Err(e), rem),
    }
}

fn counted_binder_at(
    rem: &mut u64,
    index: usize,
    binders: &CoreContext,
) -> Result<CoreType, CountedCoreFailure<CoreCheckError>> {
    let mut remaining = index;
    for ty in binders.iter() {
        *rem = consume_core_structural_work(*rem)?;
        if remaining == 0 {
            return Ok(ty.clone());
        }
        remaining -= 1;
    }
    Err(CountedCoreFailure::OperationFailed(
        CoreCheckError::UnboundCoreIndex(index),
    ))
}

fn counted_require_type(
    rem: &mut u64,
    expected: &CoreType,
    actual: &CoreType,
    mismatch: CoreCheckError,
) -> Result<(), CountedCoreFailure<CoreCheckError>> {
    let (res, after) = counted_core_type_identity(*rem, expected, actual);
    *rem = after;
    let same = res.map_err(|e| e.widen())?;
    if same {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(mismatch))
    }
}

fn infer_canonical_core_counted<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    rem: &mut u64,
    binders: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<(CoreType, GlobalTypeEvidence<G>), CountedCoreFailure<CoreCheckError>> {
    enum Frame<'a, G> {
        AppAfterFn {
            arg: &'a CanonicalTerm<G>,
            binders: CoreContext,
        },
        AppAfterArg {
            f_ty: CoreType,
        },
        Lam {
            binder: &'a CoreType,
        },
        Not,
        BinPropAfterLeft {
            rhs: &'a CanonicalTerm<G>,
            binders: CoreContext,
            is_imp: bool,
        },
        BinPropAfterRight {
            is_imp: bool,
        },
        EqAfterLeft {
            operand: &'a CoreType,
            rhs: &'a CanonicalTerm<G>,
            binders: CoreContext,
        },
        EqAfterRight {
            operand: &'a CoreType,
        },
        Quant,
    }

    let mut seen_globals: BTreeMap<G, CoreType> = BTreeMap::new();
    let mut frames: Vec<Frame<'_, G>> = Vec::new();
    let mut cur_term = term;
    let mut cur_binders = binders.clone();

    'outer: loop {
        *rem = consume_core_structural_work(*rem)?;
        let mut inferred = match cur_term {
            CanonicalTerm::Bound(index) => counted_binder_at(rem, *index, &cur_binders)?,
            CanonicalTerm::Global(g) => {
                let ty = global_typing
                    .lookup(g)
                    .ok_or(CountedCoreFailure::OperationFailed(
                        CoreCheckError::UnknownCoreGlobal,
                    ))?;
                counted_record_seen_global(rem, &mut seen_globals, g, &ty)?;
                ty
            }
            CanonicalTerm::Intrinsic(tag) => tag.core_type(),
            CanonicalTerm::LogicalSelect(ty) => ty.clone().logical_selection_type(),
            CanonicalTerm::OpaqueInteger(_) => CoreType::Set,
            CanonicalTerm::Falsum | CanonicalTerm::Truth => CoreType::Prop,
            CanonicalTerm::App(f, a) => {
                frames.push(Frame::AppAfterFn {
                    arg: a,
                    binders: cur_binders.clone(),
                });
                cur_term = f;
                continue;
            }
            CanonicalTerm::Lam(binder, body) => {
                frames.push(Frame::Lam { binder });
                cur_binders = cur_binders.push(binder.clone());
                cur_term = body;
                continue;
            }
            CanonicalTerm::Not(p) => {
                frames.push(Frame::Not);
                cur_term = p;
                continue;
            }
            CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                frames.push(Frame::BinPropAfterLeft {
                    rhs: r,
                    binders: cur_binders.clone(),
                    is_imp: false,
                });
                cur_term = l;
                continue;
            }
            CanonicalTerm::Imp(l, r) => {
                frames.push(Frame::BinPropAfterLeft {
                    rhs: r,
                    binders: cur_binders.clone(),
                    is_imp: true,
                });
                cur_term = l;
                continue;
            }
            CanonicalTerm::Eq(operand, l, r) => {
                frames.push(Frame::EqAfterLeft {
                    operand,
                    rhs: r,
                    binders: cur_binders.clone(),
                });
                cur_term = l;
                continue;
            }
            CanonicalTerm::Forall(binder, body) | CanonicalTerm::Exists(binder, body) => {
                frames.push(Frame::Quant);
                cur_binders = cur_binders.push(binder.clone());
                cur_term = body;
                continue;
            }
        };

        while let Some(frame) = frames.pop() {
            match frame {
                Frame::AppAfterFn { arg, binders } => {
                    frames.push(Frame::AppAfterArg { f_ty: inferred });
                    cur_term = arg;
                    cur_binders = binders;
                    continue 'outer;
                }
                Frame::AppAfterArg { f_ty } => {
                    let a_ty = inferred;
                    match &f_ty {
                        CoreType::Arrow(expected, result) => {
                            counted_require_type(
                                rem,
                                expected,
                                &a_ty,
                                CoreCheckError::ApplicationArgumentTypeMismatch {
                                    expected: (**expected).clone(),
                                    actual: a_ty.clone(),
                                },
                            )?;
                            inferred = (**result).clone();
                        }
                        _ => {
                            return Err(CountedCoreFailure::OperationFailed(
                                CoreCheckError::AppliedNonFunction(f_ty),
                            ));
                        }
                    }
                }
                Frame::Lam { binder } => {
                    inferred = CoreType::arrow(binder.clone(), inferred);
                }
                Frame::Not => {
                    counted_require_type(
                        rem,
                        &CoreType::Prop,
                        &inferred,
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::Prop,
                            actual: inferred.clone(),
                        },
                    )?;
                    inferred = CoreType::Prop;
                }
                Frame::BinPropAfterLeft {
                    rhs,
                    binders,
                    is_imp,
                } => {
                    let mismatch = if is_imp {
                        CoreCheckError::ImplicationOperandTypeMismatch(inferred.clone())
                    } else {
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::Prop,
                            actual: inferred.clone(),
                        }
                    };
                    counted_require_type(rem, &CoreType::Prop, &inferred, mismatch)?;
                    frames.push(Frame::BinPropAfterRight { is_imp });
                    cur_term = rhs;
                    cur_binders = binders;
                    continue 'outer;
                }
                Frame::BinPropAfterRight { is_imp } => {
                    let mismatch = if is_imp {
                        CoreCheckError::ImplicationOperandTypeMismatch(inferred.clone())
                    } else {
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::Prop,
                            actual: inferred.clone(),
                        }
                    };
                    counted_require_type(rem, &CoreType::Prop, &inferred, mismatch)?;
                    inferred = CoreType::Prop;
                }
                Frame::EqAfterLeft {
                    operand,
                    rhs,
                    binders,
                } => {
                    counted_require_type(
                        rem,
                        operand,
                        &inferred,
                        CoreCheckError::EqualityOperandTypeMismatch {
                            expected: operand.clone(),
                            actual: inferred.clone(),
                        },
                    )?;
                    frames.push(Frame::EqAfterRight { operand });
                    cur_term = rhs;
                    cur_binders = binders;
                    continue 'outer;
                }
                Frame::EqAfterRight { operand } => {
                    counted_require_type(
                        rem,
                        operand,
                        &inferred,
                        CoreCheckError::EqualityOperandTypeMismatch {
                            expected: operand.clone(),
                            actual: inferred.clone(),
                        },
                    )?;
                    inferred = CoreType::Prop;
                }
                Frame::Quant => {
                    counted_require_type(
                        rem,
                        &CoreType::Prop,
                        &inferred,
                        CoreCheckError::QuantifierBodyTypeMismatch(inferred.clone()),
                    )?;
                    inferred = CoreType::Prop;
                }
            }
        }
        return Ok((inferred, seal_global_types(seen_globals)));
    }
}

/// Recheck scoped evidence in the destination typing snapshot. Work is charged
/// exactly as `counted_check_scoped_canonical_core`, followed by a counted
/// comparison with the evidence's original root type, and verification of any
/// sealed global type evidence against `global_typing`. In particular, a visible
/// global with a different type is not sufficient for admission.
pub fn counted_admit_scoped_checked_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    checked: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let mut rem = remaining;
    let result = (|| {
        let (actual, inferred_globals) = infer_canonical_core_counted(
            global_typing,
            &mut rem,
            checked.context(),
            checked.term(),
        )?;
        counted_require_type(
            &mut rem,
            checked.core_type(),
            &actual,
            CoreCheckError::ExpectedCoreType {
                expected: checked.core_type().clone(),
                actual: actual.clone(),
            },
        )?;
        let global_types = counted_verify_and_merge_sealed_globals(
            &mut rem,
            global_typing,
            &checked.global_types,
            inferred_globals,
            false,
        )?;
        Ok(ScopedCheckedCore::seal_with_globals(
            checked.context.clone(),
            checked.core_type.clone(),
            checked.term.clone(),
            global_types,
        ))
    })();
    (result, rem)
}

/// The checked witness principle supplied by the selection-augmented logical calculus.
pub fn logical_selection_witness(core_type: CoreType) -> FrozenCheckedCore<Infallible> {
    let pred_ty = CoreType::arrow(core_type.clone(), CoreType::Prop);
    let pred = CanonicalTerm::Bound(1);
    let witness = CanonicalTerm::forall(
        pred_ty,
        CanonicalTerm::forall(
            core_type.clone(),
            CanonicalTerm::imp(
                CanonicalTerm::app(pred.clone(), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(
                    pred.clone(),
                    CanonicalTerm::app(CanonicalTerm::LogicalSelect(core_type), pred),
                ),
            ),
        ),
    );
    // `witness` is closed, global-free, and structurally well-typed of type `Prop`
    // for every valid `CoreType` (even huge ones exceeding the uncounted occurrence cap).
    FrozenCheckedCore::seal(CoreType::Prop, witness)
}

// ---------------------------------------------------------------------------
// Weakening, Alignment, Instantiation, Abstraction, Occurrence Replacement
// ---------------------------------------------------------------------------

pub fn weaken_checked_scoped_core<G: Clone>(
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> ScopedCheckedCore<G> {
    ScopedCheckedCore::seal_with_globals(
        scoped.context.push(binder_type),
        scoped.core_type.clone(),
        shift_canonical(1, 0, &scoped.term),
        scoped.global_types.clone(),
    )
}

pub fn weaken_checked_scoped_core_at<G: Clone>(
    depth: usize,
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    let new_ctx = scoped.context.insert_at(depth, binder_type)?;
    Some(ScopedCheckedCore::seal_with_globals(
        new_ctx,
        scoped.core_type.clone(),
        shift_canonical(1, depth, &scoped.term),
        scoped.global_types.clone(),
    ))
}

pub fn weaken_scoped_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CoreCheckError> {
    let ctx = scoped.context.push(binder_type);
    let shifted = shift_canonical(1, 0, &scoped.term);
    let (actual, inferred_globals) = infer_canonical_core(global_typing, &ctx, &shifted)?;
    if actual != scoped.core_type {
        return Err(CoreCheckError::ExpectedCoreType {
            expected: scoped.core_type.clone(),
            actual,
        });
    }
    let global_types =
        verify_and_merge_sealed_globals(global_typing, &scoped.global_types, inferred_globals)?;
    Ok(ScopedCheckedCore::seal_with_globals(
        ctx,
        scoped.core_type.clone(),
        shifted,
        global_types,
    ))
}

pub fn counted_weaken_scoped_core<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let (shifted, mut rem) = match counted_shift_canonical(remaining, 1, 0, &scoped.term) {
        (Err(e), after) => return (Err(e.widen()), after),
        (Ok(shifted), after) => (shifted, after),
    };
    let ctx = scoped.context.push(binder_type);
    let result = (|| {
        let (actual, inferred_globals) =
            infer_canonical_core_counted(global_typing, &mut rem, &ctx, &shifted)?;
        counted_require_type(
            &mut rem,
            scoped.core_type(),
            &actual,
            CoreCheckError::ExpectedCoreType {
                expected: scoped.core_type().clone(),
                actual: actual.clone(),
            },
        )?;
        let global_types = counted_verify_and_merge_sealed_globals(
            &mut rem,
            global_typing,
            &scoped.global_types,
            inferred_globals,
            false,
        )?;
        Ok(ScopedCheckedCore::seal_with_globals(
            ctx,
            scoped.core_type.clone(),
            shifted,
            global_types,
        ))
    })();
    (result, rem)
}

pub fn counted_shift_scoped_core_into<G: Clone>(
    remaining: u64,
    target_context: &CoreContext,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let mut rem = remaining;
    let Some(delta) = target_context.len().checked_sub(scoped.context.len()) else {
        return (Ok(None), rem);
    };
    let mut tail_ctx = target_context.clone();
    for _ in 0..delta {
        rem = match consume_core_structural_work(rem) {
            Ok(after) => after,
            Err(e) => return (Err(e), rem),
        };
        let Some((_, rest)) = tail_ctx.uncons() else {
            return (Ok(None), rem);
        };
        tail_ctx = rest;
    }
    let mut charge = || -> Result<(), CountedCoreFailure<Infallible>> {
        rem = consume_core_structural_work(rem)?;
        Ok(())
    };
    match tail_ctx.counted_eq_with(&scoped.context, &mut charge) {
        Ok(true) => {}
        Ok(false) => return (Ok(None), rem),
        Err(e) => return (Err(e), rem),
    }
    if delta == 0 {
        return (Ok(Some(scoped.clone())), rem);
    }
    let (res, after) = counted_shift_canonical(rem, delta, 0, &scoped.term);
    (
        res.map(|shifted| {
            Some(ScopedCheckedCore::seal_with_globals(
                target_context.clone(),
                scoped.core_type.clone(),
                shifted,
                scoped.global_types.clone(),
            ))
        }),
        after,
    )
}

pub fn counted_weaken_checked_scoped_core<G: Clone>(
    remaining: u64,
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let (res, after) = counted_shift_canonical(remaining, 1, 0, &scoped.term);
    (
        res.map(|shifted| {
            ScopedCheckedCore::seal_with_globals(
                scoped.context.push(binder_type),
                scoped.core_type.clone(),
                shifted,
                scoped.global_types.clone(),
            )
        }),
        after,
    )
}

pub fn counted_align_scoped_core<G: Clone>(
    allowance: u64,
    target: &CoreContext,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    counted_align_scoped_core_at(allowance, 0, target, scoped)
}

pub fn counted_align_scoped_core_at<G: Clone>(
    allowance: u64,
    depth: usize,
    target: &CoreContext,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let mut rem = allowance;
    let mut measure = |ctx: &CoreContext| -> Result<usize, CountedCoreFailure<Infallible>> {
        let mut count = 0usize;
        for _ in ctx.iter() {
            rem = consume_core_structural_work(rem)?;
            count += 1;
        }
        Ok(count)
    };
    let target_size = match measure(target) {
        Ok(n) => n,
        Err(e) => return (Err(e), rem),
    };
    let source_size = match measure(scoped.context()) {
        Ok(n) => n,
        Err(e) => return (Err(e), rem),
    };
    if target_size < source_size || depth > source_size {
        return (Ok(None), rem);
    }
    let difference = target_size - source_size;
    // Charge suffix steps matching Haskell `suffix depth target` then `suffix difference afterPrefix`.
    let mut drop_counted =
        |count: usize, ctx: &CoreContext| -> Result<CoreContext, CountedCoreFailure<Infallible>> {
            let mut cur = ctx.clone();
            for _ in 0..count {
                rem = consume_core_structural_work(rem)?;
                cur = cur.uncons().expect("measured context prefix").1;
            }
            Ok(cur)
        };
    let after_prefix = match drop_counted(depth, target) {
        Ok(c) => c,
        Err(e) => return (Err(e), rem),
    };
    let ambient = match drop_counted(difference, &after_prefix) {
        Ok(c) => c,
        Err(e) => return (Err(e), rem),
    };
    let prefix_vec: Vec<CoreType> = target.iter().take(depth).cloned().collect();
    let mut original = ambient;
    for ty in prefix_vec.into_iter().rev() {
        original = original.push(ty);
    }
    let (matches_res, after_id) = counted_core_type_list_identity(rem, &original, scoped.context());
    rem = after_id;
    let matches = match matches_res {
        Ok(b) => b,
        Err(e) => return (Err(e), rem),
    };
    if !matches {
        return (Ok(None), rem);
    }
    if difference == 0 {
        return (Ok(Some(scoped.clone())), rem);
    }
    let (shifted_res, after_shift) = counted_shift_canonical(rem, difference, depth, scoped.term());
    rem = after_shift;
    match shifted_res {
        Ok(shifted) => (
            Ok(Some(ScopedCheckedCore::seal_with_globals(
                target.clone(),
                scoped.core_type.clone(),
                shifted,
                scoped.global_types.clone(),
            ))),
            rem,
        ),
        Err(e) => (Err(e), rem),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedInstantiationError {
    PrefixTooLong {
        requested: usize,
        available: usize,
    },
    ContextMismatch {
        slot: usize,
        expected: CoreContext,
        actual: CoreContext,
    },
    TypeMismatch {
        slot: usize,
        expected: CoreType,
        actual: CoreType,
    },
    GlobalTypingMismatch {
        expected: CoreType,
        actual: CoreType,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedInstantiationResult<G> {
    Open(BTreeSet<usize>),
    Closed(ScopedCheckedCore<G>),
}

pub fn instantiate_scoped_core<G: Clone + Ord>(
    argument: &ScopedCheckedCore<G>,
    body: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, ScopedInstantiationError> {
    let Some((binder_type, ambient)) = body.context.uncons() else {
        return Err(ScopedInstantiationError::PrefixTooLong {
            requested: 1,
            available: 0,
        });
    };
    if argument.context != ambient {
        return Err(ScopedInstantiationError::ContextMismatch {
            slot: 0,
            expected: ambient,
            actual: argument.context.clone(),
        });
    }
    if argument.core_type != *binder_type {
        return Err(ScopedInstantiationError::TypeMismatch {
            slot: 0,
            expected: binder_type.clone(),
            actual: argument.core_type.clone(),
        });
    }
    let global_types = merge_global_types(&body.global_types, &argument.global_types).map_err(
        |(expected, actual)| ScopedInstantiationError::GlobalTypingMismatch { expected, actual },
    )?;
    Ok(ScopedCheckedCore::seal_with_globals(
        ambient,
        body.core_type.clone(),
        instantiate_canonical(&argument.term, &body.term),
        global_types,
    ))
}

fn counted_validate_scoped_replacement<G>(
    available: u64,
    slot: usize,
    binder_type: &CoreType,
    ambient: &CoreContext,
    replacement: &ScopedCheckedCore<G>,
) -> (
    Result<(), CountedCoreFailure<ScopedInstantiationError>>,
    u64,
) {
    match counted_core_type_list_identity(available, ambient, replacement.context()) {
        (Err(e), r) => (Err(e.widen()), r),
        (Ok(false), r) => (
            Err(CountedCoreFailure::OperationFailed(
                ScopedInstantiationError::ContextMismatch {
                    slot,
                    expected: ambient.clone(),
                    actual: replacement.context().clone(),
                },
            )),
            r,
        ),
        (Ok(true), r) => {
            match counted_core_type_identity(r, binder_type, replacement.core_type()) {
                (Err(e), r2) => (Err(e.widen()), r2),
                (Ok(false), r2) => (
                    Err(CountedCoreFailure::OperationFailed(
                        ScopedInstantiationError::TypeMismatch {
                            slot,
                            expected: binder_type.clone(),
                            actual: replacement.core_type().clone(),
                        },
                    )),
                    r2,
                ),
                (Ok(true), r2) => (Ok(()), r2),
            }
        }
    }
}

pub fn counted_instantiate_scoped_core<G: Clone + Ord>(
    remaining: u64,
    argument: &ScopedCheckedCore<G>,
    body: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<ScopedInstantiationError>>,
    u64,
) {
    let after_entry = match consume_core_structural_work(remaining) {
        Ok(r) => r,
        Err(e) => return (Err(e), remaining),
    };
    let Some((binder_type, ambient)) = body.context.uncons() else {
        return (
            Err(CountedCoreFailure::OperationFailed(
                ScopedInstantiationError::PrefixTooLong {
                    requested: 1,
                    available: 0,
                },
            )),
            after_entry,
        );
    };
    match counted_validate_scoped_replacement(after_entry, 0, binder_type, &ambient, argument) {
        (Err(e), r) => (Err(e), r),
        (Ok(()), mut r) => {
            let merged = match counted_merge_global_types(
                &mut r,
                &body.global_types,
                &argument.global_types,
            ) {
                Err(e) => return (Err(e.widen()), r),
                Ok(Err((expected, actual))) => {
                    return (
                        Err(CountedCoreFailure::OperationFailed(
                            ScopedInstantiationError::GlobalTypingMismatch { expected, actual },
                        )),
                        r,
                    );
                }
                Ok(Ok(g)) => g,
            };
            let (res, after_sub) = counted_instantiate_canonical(r, argument.term(), body.term());
            (
                res.map(|t| {
                    ScopedCheckedCore::seal_with_globals(ambient, body.core_type.clone(), t, merged)
                })
                .map_err(|e| e.widen()),
                after_sub,
            )
        }
    }
}

pub fn counted_instantiate_scoped_prefix<G: Clone + Ord>(
    remaining: u64,
    binder_count: usize,
    replacements: &BTreeMap<usize, ScopedCheckedCore<G>>,
    body: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedInstantiationResult<G>, CountedCoreFailure<ScopedInstantiationError>>,
    u64,
) {
    let mut rem = remaining;
    let initial_cap = binder_count
        .min(body.context().len())
        .min(usize::try_from(remaining).unwrap_or(usize::MAX));
    let mut binders_to_validate: Vec<(usize, CoreType)> = Vec::with_capacity(initial_cap);
    let mut cur_ctx = body.context().clone();
    for step_idx in 0..binder_count {
        rem = match consume_core_structural_work(rem) {
            Ok(r) => r,
            Err(e) => return (Err(e), rem),
        };
        let Some((binder_type, rest)) = cur_ctx.uncons() else {
            return (
                Err(CountedCoreFailure::OperationFailed(
                    ScopedInstantiationError::PrefixTooLong {
                        requested: binder_count,
                        available: step_idx,
                    },
                )),
                rem,
            );
        };
        let slot = binder_count - step_idx - 1;
        binders_to_validate.push((slot, binder_type.clone()));
        cur_ctx = rest;
    }
    let ambient = cur_ctx;
    let mut merged_globals = body.global_types.clone();
    for (slot, binder_type) in binders_to_validate.into_iter().rev() {
        if let Some(repl) = replacements.get(&slot) {
            let (res, r2) =
                counted_validate_scoped_replacement(rem, slot, &binder_type, &ambient, repl);
            rem = r2;
            if let Err(e) = res {
                return (Err(e), rem);
            }
            match counted_merge_global_types(&mut rem, &merged_globals, &repl.global_types) {
                Err(e) => return (Err(e.widen()), rem),
                Ok(Err((expected, actual))) => {
                    return (
                        Err(CountedCoreFailure::OperationFailed(
                            ScopedInstantiationError::GlobalTypingMismatch { expected, actual },
                        )),
                        rem,
                    );
                }
                Ok(Ok(next)) => merged_globals = next,
            }
        }
    }

    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>, u128),
        BuildApp,
        BuildLam(CoreType),
        BuildNot,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
    }

    let mut steps = vec![Step::Visit(body.term(), 0)];
    let mut values: Vec<CanonicalTerm<G>> = Vec::new();
    let mut unresolved: BTreeSet<usize> = BTreeSet::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(term, depth) => {
                rem = match consume_core_structural_work(rem) {
                    Ok(r) => r,
                    Err(e) => return (Err(e), rem),
                };
                match term {
                    CanonicalTerm::Bound(index) => {
                        let idx_u128 = *index as u128;
                        if idx_u128 < depth {
                            values.push(CanonicalTerm::Bound(*index));
                        } else {
                            let rel = usize::try_from(idx_u128 - depth)
                                .expect("index - depth fits in usize");
                            if rel < binder_count {
                                let slot = binder_count - rel - 1;
                                match replacements.get(&slot) {
                                    None => {
                                        unresolved.insert(slot);
                                        values.push(CanonicalTerm::Bound(*index));
                                    }
                                    Some(repl) => {
                                        let depth_usize = usize::try_from(depth)
                                            .expect("index >= depth implies depth <= usize::MAX");
                                        let (res, r2) = counted_shift_canonical(
                                            rem,
                                            depth_usize,
                                            0,
                                            repl.term(),
                                        );
                                        rem = r2;
                                        match res {
                                            Err(e) => return (Err(e.widen()), rem),
                                            Ok(shifted) => values.push(shifted),
                                        }
                                    }
                                }
                            } else {
                                values.push(CanonicalTerm::Bound(*index - binder_count));
                            }
                        }
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => values.push(term.clone()),
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::BuildApp);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::BuildLam(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::BuildNot);
                        steps.push(Step::Visit(p.as_ref(), depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::BuildAnd);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::BuildOr);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::BuildImp);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::BuildEq(ty.clone()));
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::BuildForall(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::BuildExists(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), depth + 1));
                    }
                }
            }
            Step::BuildApp => {
                let r = values.pop().expect("app rhs");
                let l = values.pop().expect("app lhs");
                values.push(CanonicalTerm::app(l, r));
            }
            Step::BuildLam(ty) => {
                let b = values.pop().expect("lam body");
                values.push(CanonicalTerm::lam(ty, b));
            }
            Step::BuildNot => {
                let p = values.pop().expect("not body");
                values.push(CanonicalTerm::not(p));
            }
            Step::BuildAnd => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                values.push(CanonicalTerm::and(l, r));
            }
            Step::BuildOr => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                values.push(CanonicalTerm::or(l, r));
            }
            Step::BuildImp => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                values.push(CanonicalTerm::imp(l, r));
            }
            Step::BuildEq(ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                values.push(CanonicalTerm::eq_term(ty, l, r));
            }
            Step::BuildForall(ty) => {
                let b = values.pop().expect("forall body");
                values.push(CanonicalTerm::forall(ty, b));
            }
            Step::BuildExists(ty) => {
                let b = values.pop().expect("exists body");
                values.push(CanonicalTerm::exists(ty, b));
            }
        }
    }

    let term = values.pop().expect("transformed root");
    let res = if unresolved.is_empty() {
        ScopedInstantiationResult::Closed(ScopedCheckedCore::seal_with_globals(
            ambient,
            body.core_type.clone(),
            term,
            merged_globals,
        ))
    } else {
        ScopedInstantiationResult::Open(unresolved)
    };
    (Ok(res), rem)
}

// ---------------------------------------------------------------------------
// Scoped occurrence replacement
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedOccurrenceReplacementError {
    ContextMismatch,
    TypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    GlobalTypingMismatch {
        expected: CoreType,
        actual: CoreType,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedCoreReplacement<G> {
    abstraction: ScopedCheckedCore<G>,
    result: ScopedCheckedCore<G>,
}

impl<G> ScopedCoreReplacement<G> {
    pub fn abstraction(&self) -> &ScopedCheckedCore<G> {
        &self.abstraction
    }

    pub fn result(&self) -> &ScopedCheckedCore<G> {
        &self.result
    }
}

pub fn replace_scoped_core_occurrence<G: Clone + Ord>(
    target: &ScopedCheckedCore<G>,
    replacement: &ScopedCheckedCore<G>,
    original: &ScopedCheckedCore<G>,
) -> Result<Option<ScopedCoreReplacement<G>>, ScopedOccurrenceReplacementError> {
    if target.context != replacement.context || target.context != original.context {
        return Err(ScopedOccurrenceReplacementError::ContextMismatch);
    }
    if target.core_type != replacement.core_type {
        return Err(ScopedOccurrenceReplacementError::TypeMismatch {
            expected: target.core_type.clone(),
            actual: replacement.core_type.clone(),
        });
    }
    let merged_tr = merge_global_types(&target.global_types, &replacement.global_types).map_err(
        |(expected, actual)| ScopedOccurrenceReplacementError::GlobalTypingMismatch {
            expected,
            actual,
        },
    )?;
    let merged_all =
        merge_global_types(&merged_tr, &original.global_types).map_err(|(expected, actual)| {
            ScopedOccurrenceReplacementError::GlobalTypingMismatch { expected, actual }
        })?;
    let (found, abstracted) = abstract_canonical_occurrence(&target.term, 0, &original.term);
    if !found {
        return Ok(None);
    }
    let result_term = instantiate_canonical(&replacement.term, &abstracted);
    Ok(Some(ScopedCoreReplacement {
        abstraction: ScopedCheckedCore::seal_with_globals(
            target.context.clone(),
            CoreType::arrow(target.core_type.clone(), original.core_type.clone()),
            CanonicalTerm::lam(target.core_type.clone(), abstracted),
            merged_all.clone(),
        ),
        result: ScopedCheckedCore::seal_with_globals(
            target.context.clone(),
            original.core_type.clone(),
            result_term,
            merged_all,
        ),
    }))
}

pub fn counted_replace_scoped_core_occurrence<G: Clone + Ord>(
    available: u64,
    target: &ScopedCheckedCore<G>,
    replacement: &ScopedCheckedCore<G>,
    original: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCoreReplacement<G>>, CountedCoreFailure<ScopedOccurrenceReplacementError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        let (ok1, r1) =
            counted_core_type_list_identity(rem, target.context(), replacement.context());
        rem = r1;
        if !ok1.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                ScopedOccurrenceReplacementError::ContextMismatch,
            ));
        }
        let (ok2, r2) = counted_core_type_list_identity(rem, target.context(), original.context());
        rem = r2;
        if !ok2.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                ScopedOccurrenceReplacementError::ContextMismatch,
            ));
        }
        let (ok3, r3) =
            counted_core_type_identity(rem, target.core_type(), replacement.core_type());
        rem = r3;
        if !ok3.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                ScopedOccurrenceReplacementError::TypeMismatch {
                    expected: target.core_type().clone(),
                    actual: replacement.core_type().clone(),
                },
            ));
        }
        let merged_tr =
            counted_merge_global_types(&mut rem, &target.global_types, &replacement.global_types)
                .map_err(|e| e.widen())?
                .map_err(|(expected, actual)| {
                    CountedCoreFailure::OperationFailed(
                        ScopedOccurrenceReplacementError::GlobalTypingMismatch { expected, actual },
                    )
                })?;
        let merged_all = counted_merge_global_types(&mut rem, &merged_tr, &original.global_types)
            .map_err(|e| e.widen())?
            .map_err(|(expected, actual)| {
                CountedCoreFailure::OperationFailed(
                    ScopedOccurrenceReplacementError::GlobalTypingMismatch { expected, actual },
                )
            })?;
        let (found, abstracted) =
            counted_abstract_occ(&mut rem, 0, target.term(), original.term())?;
        if !found {
            return Ok(None);
        }
        let (inst_res, r4) = counted_instantiate_canonical(rem, replacement.term(), &abstracted);
        rem = r4;
        let result_term = inst_res.map_err(|e| e.widen())?;
        rem = consume_core_structural_work(rem)?;
        Ok(Some(ScopedCoreReplacement {
            abstraction: ScopedCheckedCore::seal_with_globals(
                original.context.clone(),
                CoreType::arrow(target.core_type.clone(), original.core_type.clone()),
                CanonicalTerm::lam(target.core_type.clone(), abstracted),
                merged_all.clone(),
            ),
            result: ScopedCheckedCore::seal_with_globals(
                original.context.clone(),
                original.core_type.clone(),
                result_term,
                merged_all,
            ),
        }))
    })();
    (res, rem)
}

fn counted_abstract_occ<G: Clone + Eq>(
    rem: &mut u64,
    initial_depth: usize,
    initial_endpoint: &CanonicalTerm<G>,
    root: &CanonicalTerm<G>,
) -> Result<(bool, CanonicalTerm<G>), CountedCoreFailure<ScopedOccurrenceReplacementError>> {
    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>, u128),
        BuildApp,
        BuildLam(CoreType),
        BuildNot,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
    }

    let mut endpoints: Vec<CanonicalTerm<G>> = vec![initial_endpoint.clone()];
    let mut steps = vec![Step::Visit(root, initial_depth as u128)];
    let mut values: Vec<(bool, CanonicalTerm<G>)> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(term, depth) => {
                *rem = consume_core_structural_work(*rem)?;
                let cur_endpoint = endpoints.last().expect("endpoint stack non-empty");
                if let Ok(depth_usize) = usize::try_from(depth) {
                    let (same_res, after_id) = counted_canonical_identity(*rem, cur_endpoint, term);
                    *rem = after_id;
                    if same_res.map_err(|e| e.widen())? {
                        values.push((true, CanonicalTerm::Bound(depth_usize)));
                        continue;
                    }
                }
                match term {
                    CanonicalTerm::Bound(index) => {
                        let new_ix = if (*index as u128) < depth {
                            *index
                        } else {
                            index.saturating_add(1)
                        };
                        values.push((false, CanonicalTerm::Bound(new_ix)));
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Truth
                    | CanonicalTerm::Falsum => values.push((false, term.clone())),
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::BuildApp);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Not(c) => {
                        steps.push(Step::BuildNot);
                        steps.push(Step::Visit(c.as_ref(), depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::BuildAnd);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::BuildOr);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::BuildImp);
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::BuildEq(ty.clone()));
                        steps.push(Step::Visit(r.as_ref(), depth));
                        steps.push(Step::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Lam(ty, c) => {
                        let (shifted_res, after_shift) =
                            counted_shift_canonical(*rem, 1, 0, cur_endpoint);
                        *rem = after_shift;
                        endpoints.push(shifted_res.map_err(|e| e.widen())?);
                        steps.push(Step::BuildLam(ty.clone()));
                        steps.push(Step::Visit(c.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Forall(ty, c) => {
                        let (shifted_res, after_shift) =
                            counted_shift_canonical(*rem, 1, 0, cur_endpoint);
                        *rem = after_shift;
                        endpoints.push(shifted_res.map_err(|e| e.widen())?);
                        steps.push(Step::BuildForall(ty.clone()));
                        steps.push(Step::Visit(c.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Exists(ty, c) => {
                        let (shifted_res, after_shift) =
                            counted_shift_canonical(*rem, 1, 0, cur_endpoint);
                        *rem = after_shift;
                        endpoints.push(shifted_res.map_err(|e| e.widen())?);
                        steps.push(Step::BuildExists(ty.clone()));
                        steps.push(Step::Visit(c.as_ref(), depth + 1));
                    }
                }
            }
            Step::BuildApp => {
                let (rf, rt) = values.pop().expect("app rhs");
                let (lf, lt) = values.pop().expect("app lhs");
                values.push((lf || rf, CanonicalTerm::app(lt, rt)));
            }
            Step::BuildNot => {
                let (f, ct) = values.pop().expect("not body");
                values.push((f, CanonicalTerm::not(ct)));
            }
            Step::BuildAnd => {
                let (rf, rt) = values.pop().expect("and rhs");
                let (lf, lt) = values.pop().expect("and lhs");
                values.push((lf || rf, CanonicalTerm::and(lt, rt)));
            }
            Step::BuildOr => {
                let (rf, rt) = values.pop().expect("or rhs");
                let (lf, lt) = values.pop().expect("or lhs");
                values.push((lf || rf, CanonicalTerm::or(lt, rt)));
            }
            Step::BuildImp => {
                let (rf, rt) = values.pop().expect("imp rhs");
                let (lf, lt) = values.pop().expect("imp lhs");
                values.push((lf || rf, CanonicalTerm::imp(lt, rt)));
            }
            Step::BuildEq(ty) => {
                let (rf, rt) = values.pop().expect("eq rhs");
                let (lf, lt) = values.pop().expect("eq lhs");
                values.push((lf || rf, CanonicalTerm::eq_term(ty, lt, rt)));
            }
            Step::BuildLam(ty) => {
                endpoints.pop();
                let (f, ct) = values.pop().expect("lam body");
                values.push((f, CanonicalTerm::lam(ty, ct)));
            }
            Step::BuildForall(ty) => {
                endpoints.pop();
                let (f, ct) = values.pop().expect("forall body");
                values.push((f, CanonicalTerm::forall(ty, ct)));
            }
            Step::BuildExists(ty) => {
                endpoints.pop();
                let (f, ct) = values.pop().expect("exists body");
                values.push((f, CanonicalTerm::exists(ty, ct)));
            }
        }
    }
    Ok(values.pop().expect("abstracted root"))
}

// ---------------------------------------------------------------------------
// Checked scoped combinators
// ---------------------------------------------------------------------------

pub fn scoped_bound<G>(context: &CoreContext, binder_type: CoreType) -> ScopedCheckedCore<G> {
    ScopedCheckedCore::seal(
        context.push(binder_type.clone()),
        binder_type,
        CanonicalTerm::Bound(0),
    )
}

pub fn apply_scoped_core<G: Clone + Ord>(
    function: &ScopedCheckedCore<G>,
    argument: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if function.context != argument.context {
        return None;
    }
    let global_types = merge_global_types(&function.global_types, &argument.global_types).ok()?;
    if let CoreType::Arrow(expected, result) = &function.core_type {
        if **expected == argument.core_type {
            return Some(ScopedCheckedCore::seal_with_globals(
                function.context.clone(),
                (**result).clone(),
                CanonicalTerm::app(function.term.clone(), argument.term.clone()),
                global_types,
            ));
        }
    }
    None
}

pub fn counted_apply_scoped_core<G: Clone + Ord>(
    available: u64,
    function: &ScopedCheckedCore<G>,
    argument: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    match counted_core_type_list_identity(after, function.context(), argument.context()) {
        (Err(e), r) => (Err(e), r),
        (Ok(false), r) => (Ok(None), r),
        (Ok(true), r) => match function.core_type() {
            CoreType::Arrow(expected, result) => {
                let (same, mut r2) = counted_core_type_identity(r, expected, argument.core_type());
                match same {
                    Err(e) => (Err(e), r2),
                    Ok(false) => (Ok(None), r2),
                    Ok(true) => match counted_merge_global_types(
                        &mut r2,
                        &function.global_types,
                        &argument.global_types,
                    ) {
                        Err(e) => (Err(e), r2),
                        Ok(Err(_)) => (Ok(None), r2),
                        Ok(Ok(global_types)) => (
                            Ok(Some(ScopedCheckedCore::seal_with_globals(
                                function.context.clone(),
                                (**result).clone(),
                                CanonicalTerm::app(function.term.clone(), argument.term.clone()),
                                global_types,
                            ))),
                            r2,
                        ),
                    },
                }
            }
            _ => (Ok(None), r),
        },
    }
}

pub fn pointwise_body_scoped_core<G: Clone>(
    operand: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if let CoreType::Arrow(domain, result) = &operand.core_type {
        let function = weaken_checked_scoped_core((**domain).clone(), operand);
        let argument = scoped_bound(operand.context(), (**domain).clone());
        Some(ScopedCheckedCore::seal_with_globals(
            function.context,
            (**result).clone(),
            CanonicalTerm::app(function.term, argument.term),
            function.global_types,
        ))
    } else {
        None
    }
}

pub fn counted_pointwise_body_scoped_core<G: Clone>(
    available: u64,
    operand: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    match operand.core_type() {
        CoreType::Arrow(domain, result) => {
            match counted_weaken_checked_scoped_core(after, (**domain).clone(), operand) {
                (Err(e), r) => (Err(e), r),
                (Ok(function), r) => match consume_core_structural_work(r) {
                    Err(e) => (Err(e), r),
                    Ok(after_arg) => {
                        let argument = scoped_bound(operand.context(), (**domain).clone());
                        (
                            Ok(Some(ScopedCheckedCore::seal_with_globals(
                                function.context,
                                (**result).clone(),
                                CanonicalTerm::app(function.term, argument.term),
                                function.global_types,
                            ))),
                            after_arg,
                        )
                    }
                },
            }
        }
        _ => (Ok(None), after),
    }
}

pub fn abstract_scoped_core<G: Clone>(
    binder_type: CoreType,
    body: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    let (actual, context) = body.context.uncons()?;
    if *actual == binder_type {
        Some(ScopedCheckedCore::seal_with_globals(
            context,
            CoreType::arrow(binder_type.clone(), body.core_type.clone()),
            CanonicalTerm::lam(binder_type, body.term.clone()),
            body.global_types.clone(),
        ))
    } else {
        None
    }
}

pub fn counted_abstract_scoped_core<G: Clone>(
    available: u64,
    binder_type: CoreType,
    body: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    let Some((actual, context)) = body.context.uncons() else {
        return (Ok(None), after);
    };
    let (res, r2) = counted_core_type_identity(after, &binder_type, actual);
    (
        res.map(|same| {
            if same {
                Some(ScopedCheckedCore::seal_with_globals(
                    context,
                    CoreType::arrow(binder_type.clone(), body.core_type.clone()),
                    CanonicalTerm::lam(binder_type, body.term.clone()),
                    body.global_types.clone(),
                ))
            } else {
                None
            }
        }),
        r2,
    )
}

pub fn scoped_definition<G: Clone>(expr: &ScopedCheckedCore<G>) -> ScopedCheckedCore<G> {
    ScopedCheckedCore::seal_with_globals(
        expr.context.push(expr.core_type.clone()),
        CoreType::Prop,
        CanonicalTerm::eq_term(
            expr.core_type.clone(),
            CanonicalTerm::Bound(0),
            shift_canonical(1, 0, &expr.term),
        ),
        expr.global_types.clone(),
    )
}

pub fn scoped_characteristic_definition<G: Clone + Ord>(
    characteristic: &FrozenCheckedCore<Infallible>,
    target: &ScopedCheckedCore<G>,
    arguments: &[ScopedCheckedCore<G>],
) -> Option<ScopedCheckedCore<G>> {
    if arguments.is_empty()
        || *characteristic.core_type() != CoreType::Prop
        || *target.core_type() != CoreType::Set
        || !arguments.iter().all(|a| a.context == target.context)
    {
        return None;
    }
    let mut merged_globals = target.global_types.clone();
    for arg in arguments {
        merged_globals = merge_global_types(&merged_globals, &arg.global_types).ok()?;
    }
    let mut term: CanonicalTerm<G> = eliminate_void_term(characteristic.term());
    for arg in arguments {
        match &term {
            CanonicalTerm::Forall(binder_ty, body) if *binder_ty == arg.core_type => {
                term = instantiate_canonical(&arg.term, body);
            }
            _ => return None,
        }
    }
    let normalized = beta_normalize_canonical(&term);
    let (found, abstracted) = abstract_canonical_occurrence(&target.term, 0, &normalized);
    if !found {
        return None;
    }
    Some(ScopedCheckedCore::seal_with_globals(
        target.context.push(CoreType::Set),
        CoreType::Prop,
        abstracted,
        merged_globals,
    ))
}

pub fn scoped_set_definition<G: Clone + Ord>(
    characteristic: &FrozenCheckedCore<Infallible>,
    expression: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if *expression.core_type() != CoreType::Set {
        return None;
    }
    if let CanonicalTerm::App(f, pred) = expression.term() {
        if let CanonicalTerm::App(sep, bound) = f.as_ref() {
            if matches!(
                sep.as_ref(),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep)
            ) && matches!(pred.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
            {
                let args = [
                    ScopedCheckedCore::seal_with_globals(
                        expression.context.clone(),
                        CoreType::Set,
                        (**bound).clone(),
                        expression.global_types.clone(),
                    ),
                    ScopedCheckedCore::seal_with_globals(
                        expression.context.clone(),
                        CoreType::arrow(CoreType::Set, CoreType::Prop),
                        (**pred).clone(),
                        expression.global_types.clone(),
                    ),
                ];
                return scoped_characteristic_definition(characteristic, expression, &args);
            }
        }
    }
    Some(scoped_definition(expression))
}

pub fn scoped_replacement_graph<G: Clone + Ord>(
    pair: &ScopedCheckedCore<G>,
    domain: &ScopedCheckedCore<G>,
    value: &ScopedCheckedCore<G>,
) -> Option<(
    ScopedCheckedCore<G>,
    ScopedCheckedCore<G>,
    ScopedCheckedCore<G>,
)> {
    let expected_pair_ty =
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
    if pair.core_type != expected_pair_ty
        || domain.core_type != CoreType::Set
        || value.core_type != CoreType::Set
        || domain.context != pair.context
        || value.context != pair.context.push(CoreType::Set)
    {
        return None;
    }
    let merged_pd = merge_global_types(&pair.global_types, &domain.global_types).ok()?;
    let merged_all = merge_global_types(&merged_pd, &value.global_types).ok()?;
    let merged_pv = merge_global_types(&pair.global_types, &value.global_types).ok()?;
    let pair_value = CanonicalTerm::app(
        CanonicalTerm::app(shift_canonical(1, 0, &pair.term), CanonicalTerm::Bound(0)),
        value.term.clone(),
    );
    let function = CanonicalTerm::lam(CoreType::Set, pair_value);
    let graph = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
            domain.term.clone(),
        ),
        function.clone(),
    );
    Some((
        ScopedCheckedCore::seal_with_globals(
            pair.context.clone(),
            CoreType::Set,
            graph,
            merged_all,
        ),
        domain.clone(),
        ScopedCheckedCore::seal_with_globals(
            pair.context.clone(),
            CoreType::arrow(CoreType::Set, CoreType::Set),
            function,
            merged_pv,
        ),
    ))
}

pub fn imply_scoped_core<G: Clone + Ord>(
    premise: &ScopedCheckedCore<G>,
    conclusion: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if premise.core_type == CoreType::Prop
        && conclusion.core_type == CoreType::Prop
        && premise.context == conclusion.context
    {
        let global_types =
            merge_global_types(&premise.global_types, &conclusion.global_types).ok()?;
        Some(ScopedCheckedCore::seal_with_globals(
            premise.context.clone(),
            CoreType::Prop,
            CanonicalTerm::imp(premise.term.clone(), conclusion.term.clone()),
            global_types,
        ))
    } else {
        None
    }
}

pub fn counted_imply_scoped_core<G: Clone + Ord>(
    available: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    if *left.core_type() != CoreType::Prop || *right.core_type() != CoreType::Prop {
        return (Ok(None), after);
    }
    let (res, mut r2) = counted_core_type_list_identity(after, left.context(), right.context());
    match res {
        Err(e) => (Err(e), r2),
        Ok(false) => (Ok(None), r2),
        Ok(true) => {
            match counted_merge_global_types(&mut r2, &left.global_types, &right.global_types) {
                Err(e) => (Err(e), r2),
                Ok(Err(_)) => (Ok(None), r2),
                Ok(Ok(global_types)) => (
                    Ok(Some(ScopedCheckedCore::seal_with_globals(
                        left.context.clone(),
                        CoreType::Prop,
                        CanonicalTerm::imp(left.term.clone(), right.term.clone()),
                        global_types,
                    ))),
                    r2,
                ),
            }
        }
    }
}

pub fn equal_scoped_core<G: Clone + Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if left.context == right.context && left.core_type == right.core_type {
        let global_types = merge_global_types(&left.global_types, &right.global_types).ok()?;
        Some(ScopedCheckedCore::seal_with_globals(
            left.context.clone(),
            CoreType::Prop,
            CanonicalTerm::eq_term(
                left.core_type.clone(),
                left.term.clone(),
                right.term.clone(),
            ),
            global_types,
        ))
    } else {
        None
    }
}

pub fn counted_equal_scoped_core<G: Clone + Ord>(
    available: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    match counted_core_type_list_identity(after, left.context(), right.context()) {
        (Err(e), r) => (Err(e), r),
        (Ok(false), r) => (Ok(None), r),
        (Ok(true), r) => {
            let (res, mut r2) = counted_core_type_identity(r, left.core_type(), right.core_type());
            match res {
                Err(e) => (Err(e), r2),
                Ok(false) => (Ok(None), r2),
                Ok(true) => match counted_merge_global_types(
                    &mut r2,
                    &left.global_types,
                    &right.global_types,
                ) {
                    Err(e) => (Err(e), r2),
                    Ok(Err(_)) => (Ok(None), r2),
                    Ok(Ok(global_types)) => (
                        Ok(Some(ScopedCheckedCore::seal_with_globals(
                            left.context.clone(),
                            CoreType::Prop,
                            CanonicalTerm::eq_term(
                                left.core_type.clone(),
                                left.term.clone(),
                                right.term.clone(),
                            ),
                            global_types,
                        ))),
                        r2,
                    ),
                },
            }
        }
    }
}

pub fn member_scoped_core<G: Clone + Ord>(
    element: &ScopedCheckedCore<G>,
    set: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if element.core_type == CoreType::Set
        && set.core_type == CoreType::Set
        && element.context == set.context
    {
        let global_types = merge_global_types(&element.global_types, &set.global_types).ok()?;
        Some(ScopedCheckedCore::seal_with_globals(
            element.context.clone(),
            CoreType::Prop,
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    element.term.clone(),
                ),
                set.term.clone(),
            ),
            global_types,
        ))
    } else {
        None
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedConjunctionError {
    ContextMismatch(CoreContext, CoreContext),
    ExpectedProposition(CoreType),
    GlobalTypingMismatch {
        expected: CoreType,
        actual: CoreType,
    },
}

pub fn conjoin_exact_scoped_core<G: Clone + Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if left.core_type == CoreType::Prop
        && right.core_type == CoreType::Prop
        && left.context == right.context
    {
        let global_types = merge_global_types(&left.global_types, &right.global_types).ok()?;
        Some(ScopedCheckedCore::seal_with_globals(
            left.context.clone(),
            CoreType::Prop,
            CanonicalTerm::and(left.term.clone(), right.term.clone()),
            global_types,
        ))
    } else {
        None
    }
}

pub fn counted_conjoin_exact_scoped_core<G: Clone + Ord>(
    available: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<ScopedConjunctionError>>,
    u64,
) {
    let after = match consume_core_structural_work(available) {
        Ok(r) => r,
        Err(e) => return (Err(e), available),
    };
    match counted_core_type_list_identity(after, left.context(), right.context()) {
        (Err(e), r) => (Err(e.widen()), r),
        (Ok(false), r) => (
            Err(CountedCoreFailure::OperationFailed(
                ScopedConjunctionError::ContextMismatch(
                    left.context.clone(),
                    right.context.clone(),
                ),
            )),
            r,
        ),
        (Ok(true), r) => match counted_core_type_identity(r, &CoreType::Prop, left.core_type()) {
            (Err(e), r2) => (Err(e.widen()), r2),
            (Ok(false), r2) => (
                Err(CountedCoreFailure::OperationFailed(
                    ScopedConjunctionError::ExpectedProposition(left.core_type.clone()),
                )),
                r2,
            ),
            (Ok(true), r2) => {
                match counted_core_type_identity(r2, &CoreType::Prop, right.core_type()) {
                    (Err(e), r3) => (Err(e.widen()), r3),
                    (Ok(false), r3) => (
                        Err(CountedCoreFailure::OperationFailed(
                            ScopedConjunctionError::ExpectedProposition(right.core_type.clone()),
                        )),
                        r3,
                    ),
                    (Ok(true), mut r3) => match counted_merge_global_types(
                        &mut r3,
                        &left.global_types,
                        &right.global_types,
                    ) {
                        Err(e) => (Err(e.widen()), r3),
                        Ok(Err((expected, actual))) => (
                            Err(CountedCoreFailure::OperationFailed(
                                ScopedConjunctionError::GlobalTypingMismatch { expected, actual },
                            )),
                            r3,
                        ),
                        Ok(Ok(global_types)) => (
                            Ok(ScopedCheckedCore::seal_with_globals(
                                left.context.clone(),
                                CoreType::Prop,
                                CanonicalTerm::and(left.term.clone(), right.term.clone()),
                                global_types,
                            )),
                            r3,
                        ),
                    },
                }
            }
        },
    }
}

pub fn conjoin_scoped_core<G: Clone + Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if left.core_type != CoreType::Prop
        || right.core_type != CoreType::Prop
        || left.context != right.context
    {
        return None;
    }
    let global_types = merge_global_types(&left.global_types, &right.global_types).ok()?;
    if left.term == CanonicalTerm::Truth {
        return Some(ScopedCheckedCore::seal_with_globals(
            right.context.clone(),
            CoreType::Prop,
            right.term.clone(),
            global_types,
        ));
    }
    if right.term == CanonicalTerm::Truth {
        return Some(ScopedCheckedCore::seal_with_globals(
            left.context.clone(),
            CoreType::Prop,
            left.term.clone(),
            global_types,
        ));
    }
    Some(ScopedCheckedCore::seal_with_globals(
        left.context.clone(),
        CoreType::Prop,
        CanonicalTerm::and(left.term.clone(), right.term.clone()),
        global_types,
    ))
}

pub fn disjoin_scoped_core<G: Clone + Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if left.core_type == CoreType::Prop
        && right.core_type == CoreType::Prop
        && left.context == right.context
    {
        let global_types = merge_global_types(&left.global_types, &right.global_types).ok()?;
        Some(ScopedCheckedCore::seal_with_globals(
            left.context.clone(),
            CoreType::Prop,
            CanonicalTerm::or(left.term.clone(), right.term.clone()),
            global_types,
        ))
    } else {
        None
    }
}

pub fn negate_scoped_core<G: Clone>(
    proposition: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if proposition.core_type == CoreType::Prop {
        Some(ScopedCheckedCore::seal_with_globals(
            proposition.context.clone(),
            CoreType::Prop,
            CanonicalTerm::not(proposition.term.clone()),
            proposition.global_types.clone(),
        ))
    } else {
        None
    }
}

pub fn falsum_scoped_core<G>(context: CoreContext) -> ScopedCheckedCore<G> {
    ScopedCheckedCore::seal(context, CoreType::Prop, CanonicalTerm::Falsum)
}

pub fn split_scoped_set_equality<G: Clone>(
    proposition: &ScopedCheckedCore<G>,
) -> Option<(ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if proposition.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Eq(CoreType::Set, left, right) = &proposition.term {
        let subset = |src: &CanonicalTerm<G>, dst: &CanonicalTerm<G>| {
            let member_of = |set: CanonicalTerm<G>| {
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    set,
                )
            };
            ScopedCheckedCore::seal_with_globals(
                proposition.context.clone(),
                CoreType::Prop,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        member_of(shift_canonical(1, 0, src)),
                        member_of(shift_canonical(1, 0, dst)),
                    ),
                ),
                proposition.global_types.clone(),
            )
        };
        Some((subset(left, right), subset(right, left)))
    } else {
        None
    }
}

#[allow(clippy::type_complexity)]
pub fn scoped_set_induction_instance<G: Clone>(
    selected: usize,
    property: &ScopedCheckedCore<G>,
) -> Option<(
    ScopedCheckedCore<G>,
    ScopedCheckedCore<G>,
    ScopedCheckedCore<G>,
    ScopedCheckedCore<G>,
)> {
    if property.core_type != CoreType::Prop
        || property.context.get(selected) != Some(&CoreType::Set)
    {
        return None;
    }
    fn abstract_selected<G: Clone>(
        selected: usize,
        initial_depth: usize,
        root: &CanonicalTerm<G>,
    ) -> CanonicalTerm<G> {
        let max_free = compute_max_free_index_dag(root, &mut None)
            .expect("unbudgeted max_free computation is infallible");
        let root_ptr = root as *const CanonicalTerm<G> as usize;
        if max_free
            .get(&root_ptr)
            .copied()
            .flatten()
            .is_none_or(|m| (m as u128) < initial_depth as u128)
        {
            return root.clone();
        }

        enum Step<'a, G> {
            Visit(TermNodeRef<'a, G>, u128),
            FinishApp(usize, u128),
            FinishLam(usize, u128, CoreType),
            FinishNot(usize, u128),
            FinishAnd(usize, u128),
            FinishOr(usize, u128),
            FinishImp(usize, u128),
            FinishEq(usize, u128, CoreType),
            FinishForall(usize, u128, CoreType),
            FinishExists(usize, u128, CoreType),
        }

        let mut memo: HashMap<(usize, u128), Arc<CanonicalTerm<G>>> = HashMap::new();
        let mut steps = vec![Step::Visit(TermNodeRef::Root(root), initial_depth as u128)];
        let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(node_ref, depth) => {
                    let term = node_ref.as_ref();
                    let ptr = term as *const CanonicalTerm<G> as usize;
                    if max_free
                        .get(&ptr)
                        .copied()
                        .flatten()
                        .is_none_or(|m| (m as u128) < depth)
                    {
                        values.push(node_ref.to_arc());
                        continue;
                    }
                    if let Some(cached) = memo.get(&(ptr, depth)) {
                        values.push(Arc::clone(cached));
                        continue;
                    }
                    match term {
                        CanonicalTerm::Bound(index) => {
                            let idx_u128 = *index as u128;
                            let mapped =
                                if idx_u128 >= depth && idx_u128 - depth == selected as u128 {
                                    CanonicalTerm::Bound(
                                        usize::try_from(depth)
                                            .expect("index >= depth implies depth <= usize::MAX"),
                                    )
                                } else if idx_u128 >= depth {
                                    CanonicalTerm::Bound(index.saturating_add(1))
                                } else {
                                    CanonicalTerm::Bound(*index)
                                };
                            let res = Arc::new(mapped);
                            memo.insert((ptr, depth), Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => {
                            let res = node_ref.to_arc();
                            memo.insert((ptr, depth), Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::App(l, r) => {
                            steps.push(Step::FinishApp(ptr, depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                        }
                        CanonicalTerm::Lam(ty, b) => {
                            steps.push(Step::FinishLam(ptr, depth, ty.clone()));
                            steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                        }
                        CanonicalTerm::Not(p) => {
                            steps.push(Step::FinishNot(ptr, depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(p), depth));
                        }
                        CanonicalTerm::And(l, r) => {
                            steps.push(Step::FinishAnd(ptr, depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                        }
                        CanonicalTerm::Or(l, r) => {
                            steps.push(Step::FinishOr(ptr, depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                        }
                        CanonicalTerm::Imp(l, r) => {
                            steps.push(Step::FinishImp(ptr, depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                        }
                        CanonicalTerm::Eq(ty, l, r) => {
                            steps.push(Step::FinishEq(ptr, depth, ty.clone()));
                            steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                            steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                        }
                        CanonicalTerm::Forall(ty, b) => {
                            steps.push(Step::FinishForall(ptr, depth, ty.clone()));
                            steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                        }
                        CanonicalTerm::Exists(ty, b) => {
                            steps.push(Step::FinishExists(ptr, depth, ty.clone()));
                            steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                        }
                    }
                }
                Step::FinishApp(ptr, depth) => {
                    let r = values.pop().expect("app rhs");
                    let l = values.pop().expect("app lhs");
                    let res = Arc::new(CanonicalTerm::App(l, r));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishLam(ptr, depth, ty) => {
                    let b = values.pop().expect("lam body");
                    let res = Arc::new(CanonicalTerm::Lam(ty, b));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishNot(ptr, depth) => {
                    let p = values.pop().expect("not body");
                    let res = Arc::new(CanonicalTerm::Not(p));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishAnd(ptr, depth) => {
                    let r = values.pop().expect("and rhs");
                    let l = values.pop().expect("and lhs");
                    let res = Arc::new(CanonicalTerm::And(l, r));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishOr(ptr, depth) => {
                    let r = values.pop().expect("or rhs");
                    let l = values.pop().expect("or lhs");
                    let res = Arc::new(CanonicalTerm::Or(l, r));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishImp(ptr, depth) => {
                    let r = values.pop().expect("imp rhs");
                    let l = values.pop().expect("imp lhs");
                    let res = Arc::new(CanonicalTerm::Imp(l, r));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishEq(ptr, depth, ty) => {
                    let r = values.pop().expect("eq rhs");
                    let l = values.pop().expect("eq lhs");
                    let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishForall(ptr, depth, ty) => {
                    let b = values.pop().expect("forall body");
                    let res = Arc::new(CanonicalTerm::Forall(ty, b));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishExists(ptr, depth, ty) => {
                    let b = values.pop().expect("exists body");
                    let res = Arc::new(CanonicalTerm::Exists(ty, b));
                    memo.insert((ptr, depth), Arc::clone(&res));
                    values.push(res);
                }
            }
        }
        let root_arc = values.pop().expect("abstracted root");
        (*root_arc).clone()
    }

    let abstracted_prop = abstract_selected(selected, 0, &property.term);
    let predicate = ScopedCheckedCore::seal_with_globals(
        property.context.clone(),
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        CanonicalTerm::lam(CoreType::Set, abstracted_prop.clone()),
        property.global_types.clone(),
    );
    let hypothesis_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Bound(selected + 1),
            ),
            abstracted_prop.clone(),
        ),
    );
    let hypothesis = ScopedCheckedCore::seal_with_globals(
        property.context.clone(),
        CoreType::Prop,
        hypothesis_term.clone(),
        property.global_types.clone(),
    );
    let step = ScopedCheckedCore::seal_with_globals(
        property.context.clone(),
        CoreType::Prop,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                abstract_selected(selected, 0, &hypothesis_term),
                abstracted_prop.clone(),
            ),
        ),
        property.global_types.clone(),
    );
    let result = ScopedCheckedCore::seal_with_globals(
        property.context.clone(),
        CoreType::Prop,
        CanonicalTerm::forall(CoreType::Set, abstracted_prop),
        property.global_types.clone(),
    );
    Some((predicate, hypothesis, step, result))
}

pub fn close_scoped_forall<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    let (binder_ty, context) = scoped.context.uncons()?;
    Some(ScopedCheckedCore::seal_with_globals(
        context,
        CoreType::Prop,
        CanonicalTerm::forall(binder_ty.clone(), scoped.term.clone()),
        scoped.global_types.clone(),
    ))
}

pub fn close_scoped_exists<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    let (binder_ty, context) = scoped.context.uncons()?;
    Some(ScopedCheckedCore::seal_with_globals(
        context,
        CoreType::Prop,
        CanonicalTerm::exists(binder_ty.clone(), scoped.term.clone()),
        scoped.global_types.clone(),
    ))
}

pub fn open_scoped_forall<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(CoreType, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Forall(binder_ty, body) = &scoped.term {
        Some((
            binder_ty.clone(),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.push(binder_ty.clone()),
                CoreType::Prop,
                (**body).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn open_scoped_exists<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(CoreType, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Exists(binder_ty, body) = &scoped.term {
        Some((
            binder_ty.clone(),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.push(binder_ty.clone()),
                CoreType::Prop,
                (**body).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn open_scoped_implication<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Imp(premise, conclusion) = &scoped.term {
        Some((
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**premise).clone(),
                scoped.global_types.clone(),
            ),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**conclusion).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn split_scoped_equality<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(CoreType, ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Eq(op_ty, left, right) = &scoped.term {
        Some((
            op_ty.clone(),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                op_ty.clone(),
                (**left).clone(),
                scoped.global_types.clone(),
            ),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                op_ty.clone(),
                (**right).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn split_scoped_membership<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::App(f, set) = &scoped.term {
        if let CanonicalTerm::App(mem, elem) = f.as_ref() {
            if matches!(
                mem.as_ref(),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
            ) {
                return Some((
                    ScopedCheckedCore::seal_with_globals(
                        scoped.context.clone(),
                        CoreType::Set,
                        (**elem).clone(),
                        scoped.global_types.clone(),
                    ),
                    ScopedCheckedCore::seal_with_globals(
                        scoped.context.clone(),
                        CoreType::Set,
                        (**set).clone(),
                        scoped.global_types.clone(),
                    ),
                ));
            }
        }
    }
    None
}

pub fn split_scoped_conjunction<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::And(l, r) = &scoped.term {
        Some((
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**l).clone(),
                scoped.global_types.clone(),
            ),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**r).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn split_scoped_disjunction<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<(ScopedCheckedCore<G>, ScopedCheckedCore<G>)> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Or(l, r) = &scoped.term {
        Some((
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**l).clone(),
                scoped.global_types.clone(),
            ),
            ScopedCheckedCore::seal_with_globals(
                scoped.context.clone(),
                CoreType::Prop,
                (**r).clone(),
                scoped.global_types.clone(),
            ),
        ))
    } else {
        None
    }
}

pub fn split_scoped_negation<G: Clone>(
    scoped: &ScopedCheckedCore<G>,
) -> Option<ScopedCheckedCore<G>> {
    if scoped.core_type != CoreType::Prop {
        return None;
    }
    if let CanonicalTerm::Not(p) = &scoped.term {
        Some(ScopedCheckedCore::seal_with_globals(
            scoped.context.clone(),
            CoreType::Prop,
            (**p).clone(),
            scoped.global_types.clone(),
        ))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Bottom-up Checked Occurrence Analysis & Rebasing
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct OccurrenceScope {
    context: CoreContext,
    ambient: CoreContext,
    binder_depth: usize,
}

/// One row of a bottom-up checked occurrence analysis. Private fields prevent
/// forging checked evidence.
#[derive(Clone)]
pub struct CheckedOccurrence<G> {
    term: CanonicalTerm<G>,
    core_type: CoreType,
    scope: Arc<OccurrenceScope>,
    depends: bool,
    root_globals: Arc<OnceLock<GlobalTypeEvidence<G>>>,
    view: CheckedOccurrenceView<G>,
}

#[derive(Clone)]
pub enum CheckedOccurrenceView<G> {
    Bound(usize),
    Global(G),
    Intrinsic(CoreIntrinsicTag),
    LogicalSelect(CoreType),
    OpaqueInteger(OpaqueInt),
    Application(Arc<CheckedOccurrence<G>>, Arc<CheckedOccurrence<G>>),
    Lambda(CoreType, Arc<CheckedOccurrence<G>>),
    Falsum,
    Truth,
    Negation(Arc<CheckedOccurrence<G>>),
    Conjunction(Arc<CheckedOccurrence<G>>, Arc<CheckedOccurrence<G>>),
    Disjunction(Arc<CheckedOccurrence<G>>, Arc<CheckedOccurrence<G>>),
    Implication(Arc<CheckedOccurrence<G>>, Arc<CheckedOccurrence<G>>),
    Equality(
        CoreType,
        Arc<CheckedOccurrence<G>>,
        Arc<CheckedOccurrence<G>>,
    ),
    Universal(CoreType, Arc<CheckedOccurrence<G>>),
    Existential(CoreType, Arc<CheckedOccurrence<G>>),
}

fn fmt_checked_occurrence_view<G: fmt::Debug>(
    root: &CheckedOccurrenceView<G>,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    enum Piece<'a, G> {
        View(&'a CheckedOccurrenceView<G>),
        Occ(&'a CheckedOccurrence<G>),
        Type(&'a CoreType),
        Lit(&'static str),
    }
    let mut stack = vec![Piece::View(root)];
    let mut remaining = crate::types::MAX_DEBUG_NODES;
    while let Some(piece) = stack.pop() {
        match piece {
            Piece::Lit(s) => f.write_str(s)?,
            Piece::Type(ty) => ty.fmt_debug_bounded(f, &mut remaining)?,
            Piece::Occ(occ) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                stack.push(Piece::Lit(")"));
                stack.push(Piece::View(&occ.view));
                stack.push(Piece::Lit(", "));
                stack.push(Piece::Type(&occ.core_type));
                write!(f, "CheckedOccurrence(depends={}, ", occ.depends)?;
            }
            Piece::View(view) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match view {
                    CheckedOccurrenceView::Bound(i) => write!(f, "Bound({i})")?,
                    CheckedOccurrenceView::Global(g) => write!(f, "Global({g:?})")?,
                    CheckedOccurrenceView::Intrinsic(tag) => write!(f, "Intrinsic({tag:?})")?,
                    CheckedOccurrenceView::LogicalSelect(ty) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("LogicalSelect("));
                    }
                    CheckedOccurrenceView::OpaqueInteger(n) => write!(f, "OpaqueInteger({n:?})")?,
                    CheckedOccurrenceView::Falsum => f.write_str("Falsum")?,
                    CheckedOccurrenceView::Truth => f.write_str("Truth")?,
                    CheckedOccurrenceView::Application(l, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Occ(l));
                        stack.push(Piece::Lit("Application("));
                    }
                    CheckedOccurrenceView::Lambda(ty, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(b));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("Lambda("));
                    }
                    CheckedOccurrenceView::Negation(p) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(p));
                        stack.push(Piece::Lit("Negation("));
                    }
                    CheckedOccurrenceView::Conjunction(l, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Occ(l));
                        stack.push(Piece::Lit("Conjunction("));
                    }
                    CheckedOccurrenceView::Disjunction(l, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Occ(l));
                        stack.push(Piece::Lit("Disjunction("));
                    }
                    CheckedOccurrenceView::Implication(l, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Occ(l));
                        stack.push(Piece::Lit("Implication("));
                    }
                    CheckedOccurrenceView::Equality(ty, l, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Occ(l));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("Equality("));
                    }
                    CheckedOccurrenceView::Universal(ty, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(b));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("Universal("));
                    }
                    CheckedOccurrenceView::Existential(ty, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Occ(b));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("Existential("));
                    }
                }
            }
        }
    }
    Ok(())
}

impl<G: fmt::Debug> fmt::Debug for CheckedOccurrenceView<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_checked_occurrence_view(self, f)
    }
}

impl<G: fmt::Debug> fmt::Debug for CheckedOccurrence<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CheckedOccurrence {{ core_type: {:?}, depends: {}, view: ",
            self.core_type, self.depends
        )?;
        fmt_checked_occurrence_view(&self.view, f)?;
        f.write_str(" }")
    }
}

impl<G> Drop for CheckedOccurrence<G> {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf<G>(view: &CheckedOccurrenceView<G>) -> bool {
            matches!(
                view,
                CheckedOccurrenceView::Bound(_)
                    | CheckedOccurrenceView::Global(_)
                    | CheckedOccurrenceView::Intrinsic(_)
                    | CheckedOccurrenceView::LogicalSelect(_)
                    | CheckedOccurrenceView::OpaqueInteger(_)
                    | CheckedOccurrenceView::Falsum
                    | CheckedOccurrenceView::Truth
            )
        }
        if is_leaf(&self.view) {
            return;
        }
        let mut stack: Vec<Arc<CheckedOccurrence<G>>> = Vec::new();
        let peel = |view: &mut CheckedOccurrenceView<G>,
                    stack: &mut Vec<Arc<CheckedOccurrence<G>>>| {
            let owned = std::mem::replace(view, CheckedOccurrenceView::Falsum);
            match owned {
                CheckedOccurrenceView::Application(l, r)
                | CheckedOccurrenceView::Conjunction(l, r)
                | CheckedOccurrenceView::Disjunction(l, r)
                | CheckedOccurrenceView::Implication(l, r)
                | CheckedOccurrenceView::Equality(_, l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                CheckedOccurrenceView::Lambda(_, b)
                | CheckedOccurrenceView::Negation(b)
                | CheckedOccurrenceView::Universal(_, b)
                | CheckedOccurrenceView::Existential(_, b) => {
                    stack.push(b);
                }
                CheckedOccurrenceView::Bound(_)
                | CheckedOccurrenceView::Global(_)
                | CheckedOccurrenceView::Intrinsic(_)
                | CheckedOccurrenceView::LogicalSelect(_)
                | CheckedOccurrenceView::OpaqueInteger(_)
                | CheckedOccurrenceView::Falsum
                | CheckedOccurrenceView::Truth => {}
            }
        };
        peel(&mut self.view, &mut stack);
        while let Some(child) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(child) {
                if !is_leaf(&inner.view) {
                    peel(&mut inner.view, &mut stack);
                }
            }
        }
    }
}

impl<G> CheckedOccurrence<G> {
    pub fn view(&self) -> &CheckedOccurrenceView<G> {
        &self.view
    }

    pub fn core_type(&self) -> &CoreType {
        &self.core_type
    }

    pub fn depends_on_binder_prefix(&self) -> bool {
        self.depends
    }

    #[inline]
    fn resolved_global_types(&self) -> GlobalTypeEvidence<G> {
        self.root_globals.get().cloned().flatten()
    }

    pub fn scoped_core(&self) -> ScopedCheckedCore<G>
    where
        G: Clone,
    {
        ScopedCheckedCore::seal_with_globals(
            self.scope.context.clone(),
            self.core_type.clone(),
            self.term.clone(),
            self.resolved_global_types(),
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedOccurrenceAnalysisError {
    BinderDepthOutOfScope,
    CheckFailed(CoreCheckError),
    RootTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedOccurrenceRebaseInvariant;

fn min_opt(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match (a, b) {
        (None, r) => r,
        (l, None) => l,
        (Some(l), Some(r)) => Some(l.min(r)),
    }
}

fn make_occurrence<G: Clone>(
    scope: Arc<OccurrenceScope>,
    term: &CanonicalTerm<G>,
    core_type: CoreType,
    root_globals: Arc<OnceLock<GlobalTypeEvidence<G>>>,
    view: CheckedOccurrenceView<G>,
    min_level: Option<usize>,
) -> (Arc<CheckedOccurrence<G>>, Option<usize>) {
    let depends = min_level.is_some_and(|lvl| lvl < scope.binder_depth);
    (
        Arc::new(CheckedOccurrence {
            term: term.clone(),
            core_type,
            scope,
            depends,
            root_globals,
            view,
        }),
        min_level,
    )
}

const MAX_UNCOUNTED_OCCURRENCE_STATES: usize = 2_000_000;

pub fn analyse_canonical_occurrences<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<CheckedOccurrence<G>, CoreCheckError> {
    enum Step<'a, G> {
        Visit(usize, &'a CanonicalTerm<G>),
        FinishApp(usize, &'a CanonicalTerm<G>),
        FinishLam(usize, &'a CanonicalTerm<G>, CoreType),
        FinishNot(usize, &'a CanonicalTerm<G>),
        CheckPropLeft,
        CheckImpLeft,
        CheckEqLeft(CoreType),
        FinishAnd(usize, &'a CanonicalTerm<G>),
        FinishOr(usize, &'a CanonicalTerm<G>),
        FinishImp(usize, &'a CanonicalTerm<G>),
        FinishEq(usize, &'a CanonicalTerm<G>, CoreType),
        FinishForall(usize, &'a CanonicalTerm<G>, CoreType),
        FinishExists(usize, &'a CanonicalTerm<G>, CoreType),
    }

    let root_scope = Arc::new(OccurrenceScope {
        context: context.clone(),
        ambient: context.clone(),
        binder_depth: 0,
    });
    let root_globals: Arc<OnceLock<GlobalTypeEvidence<G>>> = Arc::new(OnceLock::new());
    let mut scopes: Vec<Arc<OccurrenceScope>> = vec![root_scope];
    let mut type_interner: CoreTypeInterner<'_> = CoreTypeInterner::new();
    let mut child_scopes: HashMap<(usize, usize), usize> = HashMap::new();
    let mut seen_globals: BTreeMap<G, CoreType> = BTreeMap::new();
    type OccurrenceEntry<G> = (Arc<CheckedOccurrence<G>>, Option<usize>);
    let mut memo: HashMap<(usize, usize), OccurrenceEntry<G>> = HashMap::new();
    let mut visited_states: usize = 0;
    let mut steps = vec![Step::Visit(0, term)];
    let mut results: Vec<OccurrenceEntry<G>> = Vec::new();

    let charge_state = |visited: &mut usize| -> Result<(), CoreCheckError> {
        *visited = visited.saturating_add(1);
        if *visited > MAX_UNCOUNTED_OCCURRENCE_STATES {
            Err(CoreCheckError::StructuralLimitExceeded)
        } else {
            Ok(())
        }
    };

    fn push_child_scope<'a>(
        scopes: &mut Vec<Arc<OccurrenceScope>>,
        type_interner: &mut CoreTypeInterner<'a>,
        child_scopes: &mut HashMap<(usize, usize), usize>,
        visited_states: &mut usize,
        scope_id: usize,
        binder: &'a CoreType,
    ) -> Result<usize, CoreCheckError> {
        let mut charge = || -> Result<(), CoreCheckError> {
            *visited_states = visited_states.saturating_add(1);
            if *visited_states > MAX_UNCOUNTED_OCCURRENCE_STATES {
                Err(CoreCheckError::StructuralLimitExceeded)
            } else {
                Ok(())
            }
        };
        let binder_id = type_interner.intern(binder, &mut charge)?;
        if let Some(&existing) = child_scopes.get(&(scope_id, binder_id)) {
            return Ok(existing);
        }
        let parent = &scopes[scope_id];
        let next_id = scopes.len();
        scopes.push(Arc::new(OccurrenceScope {
            context: parent.context.push(binder.clone()),
            ambient: parent.ambient.clone(),
            binder_depth: parent.binder_depth + 1,
        }));
        child_scopes.insert((scope_id, binder_id), next_id);
        Ok(next_id)
    }

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(scope_id, cur) => {
                charge_state(&mut visited_states)?;
                let ptr = cur as *const CanonicalTerm<G> as usize;
                if !matches!(cur, CanonicalTerm::Global(_)) {
                    if let Some((cached, min_lvl)) = memo.get(&(ptr, scope_id)) {
                        results.push((Arc::clone(cached), *min_lvl));
                        continue;
                    }
                }
                let scope = Arc::clone(&scopes[scope_id]);
                let bd = scope.binder_depth;
                match cur {
                    CanonicalTerm::Bound(index) => {
                        let mut found_ty = None;
                        for (pos, binder_ty) in scope.context.iter().enumerate() {
                            if pos == *index {
                                found_ty = Some(binder_ty.clone());
                                break;
                            }
                            charge_state(&mut visited_states)?;
                        }
                        let ty = found_ty.ok_or(CoreCheckError::UnboundCoreIndex(*index))?;
                        let min_lvl = if *index < bd {
                            Some(bd - *index - 1)
                        } else {
                            None
                        };
                        let entry = make_occurrence(
                            scope,
                            cur,
                            ty,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Bound(*index),
                            min_lvl,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::Global(g) => {
                        let ty = global_typing
                            .lookup(g)
                            .ok_or(CoreCheckError::UnknownCoreGlobal)?;
                        if let Some(prev) = seen_globals.get(g) {
                            let mut charge = || charge_state(&mut visited_states);
                            if !prev.counted_eq_with(&ty, &mut charge)? {
                                return Err(CoreCheckError::InconsistentGlobalTyping {
                                    expected: prev.clone(),
                                    actual: ty,
                                });
                            }
                        } else {
                            seen_globals.insert(g.clone(), ty.clone());
                        }
                        results.push(make_occurrence(
                            scope,
                            cur,
                            ty,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Global(g.clone()),
                            None,
                        ));
                    }
                    CanonicalTerm::Intrinsic(tag) => {
                        let entry = make_occurrence(
                            scope,
                            cur,
                            tag.core_type(),
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Intrinsic(*tag),
                            None,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::LogicalSelect(ty) => {
                        let entry = make_occurrence(
                            scope,
                            cur,
                            ty.clone().logical_selection_type(),
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::LogicalSelect(ty.clone()),
                            None,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::OpaqueInteger(n) => {
                        let entry = make_occurrence(
                            scope,
                            cur,
                            CoreType::Set,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::OpaqueInteger(n.clone()),
                            None,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::Falsum => {
                        let entry = make_occurrence(
                            scope,
                            cur,
                            CoreType::Prop,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Falsum,
                            None,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::Truth => {
                        let entry = make_occurrence(
                            scope,
                            cur,
                            CoreType::Prop,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Truth,
                            None,
                        );
                        memo.insert((ptr, scope_id), (Arc::clone(&entry.0), entry.1));
                        results.push(entry);
                    }
                    CanonicalTerm::App(f, a) => {
                        steps.push(Step::FinishApp(scope_id, cur));
                        steps.push(Step::Visit(scope_id, a.as_ref()));
                        steps.push(Step::Visit(scope_id, f.as_ref()));
                    }
                    CanonicalTerm::Lam(binder, body) => {
                        let child_scope = push_child_scope(
                            &mut scopes,
                            &mut type_interner,
                            &mut child_scopes,
                            &mut visited_states,
                            scope_id,
                            binder,
                        )?;
                        steps.push(Step::FinishLam(scope_id, cur, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(scope_id, cur));
                        steps.push(Step::Visit(scope_id, p.as_ref()));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(scope_id, cur));
                        steps.push(Step::Visit(scope_id, r.as_ref()));
                        steps.push(Step::CheckPropLeft);
                        steps.push(Step::Visit(scope_id, l.as_ref()));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(scope_id, cur));
                        steps.push(Step::Visit(scope_id, r.as_ref()));
                        steps.push(Step::CheckPropLeft);
                        steps.push(Step::Visit(scope_id, l.as_ref()));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(scope_id, cur));
                        steps.push(Step::Visit(scope_id, r.as_ref()));
                        steps.push(Step::CheckImpLeft);
                        steps.push(Step::Visit(scope_id, l.as_ref()));
                    }
                    CanonicalTerm::Eq(op, l, r) => {
                        steps.push(Step::FinishEq(scope_id, cur, op.clone()));
                        steps.push(Step::Visit(scope_id, r.as_ref()));
                        steps.push(Step::CheckEqLeft(op.clone()));
                        steps.push(Step::Visit(scope_id, l.as_ref()));
                    }
                    CanonicalTerm::Forall(binder, body) => {
                        let child_scope = push_child_scope(
                            &mut scopes,
                            &mut type_interner,
                            &mut child_scopes,
                            &mut visited_states,
                            scope_id,
                            binder,
                        )?;
                        steps.push(Step::FinishForall(scope_id, cur, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                    CanonicalTerm::Exists(binder, body) => {
                        let child_scope = push_child_scope(
                            &mut scopes,
                            &mut type_interner,
                            &mut child_scopes,
                            &mut visited_states,
                            scope_id,
                            binder,
                        )?;
                        steps.push(Step::FinishExists(scope_id, cur, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                }
            }
            Step::CheckPropLeft => {
                let (lo, _) = results.last().expect("left prop");
                if *lo.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: lo.core_type().clone(),
                    });
                }
            }
            Step::CheckImpLeft => {
                let (lo, _) = results.last().expect("left imp");
                if *lo.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ImplicationOperandTypeMismatch(
                        lo.core_type().clone(),
                    ));
                }
            }
            Step::CheckEqLeft(op) => {
                let (lo, _) = results.last().expect("left eq");
                let mut charge = || charge_state(&mut visited_states);
                if !lo.core_type().counted_eq_with(&op, &mut charge)? {
                    return Err(CoreCheckError::EqualityOperandTypeMismatch {
                        expected: op,
                        actual: lo.core_type().clone(),
                    });
                }
            }
            Step::FinishApp(scope_id, cur) => {
                let (ao, am) = results.pop().expect("app arg");
                let (fo, fm) = results.pop().expect("app fn");
                let res_ty = match fo.core_type() {
                    CoreType::Arrow(expected, result) => {
                        let mut charge = || charge_state(&mut visited_states);
                        if expected.counted_eq_with(ao.core_type(), &mut charge)? {
                            (**result).clone()
                        } else {
                            return Err(CoreCheckError::ApplicationArgumentTypeMismatch {
                                expected: (**expected).clone(),
                                actual: ao.core_type().clone(),
                            });
                        }
                    }
                    other => return Err(CoreCheckError::AppliedNonFunction(other.clone())),
                };
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    res_ty,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Application(fo, ao),
                    min_opt(fm, am),
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishLam(scope_id, cur, binder) => {
                let (bo, bm) = results.pop().expect("lam body");
                let ty = CoreType::arrow(binder.clone(), bo.core_type().clone());
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    ty,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Lambda(binder, bo),
                    bm,
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishNot(scope_id, cur) => {
                let (po, pm) = results.pop().expect("not body");
                if *po.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: po.core_type().clone(),
                    });
                }
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Negation(po),
                    pm,
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishAnd(scope_id, cur) => {
                let (ro, rm) = results.pop().expect("and rhs");
                if *ro.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: ro.core_type().clone(),
                    });
                }
                let (lo, lm) = results.pop().expect("and lhs");
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Conjunction(lo, ro),
                    min_opt(lm, rm),
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishOr(scope_id, cur) => {
                let (ro, rm) = results.pop().expect("or rhs");
                if *ro.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: ro.core_type().clone(),
                    });
                }
                let (lo, lm) = results.pop().expect("or lhs");
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Disjunction(lo, ro),
                    min_opt(lm, rm),
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishImp(scope_id, cur) => {
                let (ro, rm) = results.pop().expect("imp rhs");
                if *ro.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::ImplicationOperandTypeMismatch(
                        ro.core_type().clone(),
                    ));
                }
                let (lo, lm) = results.pop().expect("imp lhs");
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Implication(lo, ro),
                    min_opt(lm, rm),
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishEq(scope_id, cur, op) => {
                let (ro, rm) = results.pop().expect("eq rhs");
                let mut charge = || charge_state(&mut visited_states);
                if !ro.core_type().counted_eq_with(&op, &mut charge)? {
                    return Err(CoreCheckError::EqualityOperandTypeMismatch {
                        expected: op,
                        actual: ro.core_type().clone(),
                    });
                }
                let (lo, lm) = results.pop().expect("eq lhs");
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Equality(op, lo, ro),
                    min_opt(lm, rm),
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishForall(scope_id, cur, binder) => {
                let (bo, bm) = results.pop().expect("forall body");
                if *bo.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::QuantifierBodyTypeMismatch(
                        bo.core_type().clone(),
                    ));
                }
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Universal(binder, bo),
                    bm,
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
            Step::FinishExists(scope_id, cur, binder) => {
                let (bo, bm) = results.pop().expect("exists body");
                if *bo.core_type() != CoreType::Prop {
                    return Err(CoreCheckError::QuantifierBodyTypeMismatch(
                        bo.core_type().clone(),
                    ));
                }
                let entry = make_occurrence(
                    Arc::clone(&scopes[scope_id]),
                    cur,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Existential(binder, bo),
                    bm,
                );
                memo.insert(
                    (cur as *const CanonicalTerm<G> as usize, scope_id),
                    (Arc::clone(&entry.0), entry.1),
                );
                results.push(entry);
            }
        }
    }

    let _ = root_globals.set(seal_global_types(seen_globals));
    let root = results.pop().expect("root occurrence").0;
    drop(memo);
    Ok(Arc::try_unwrap(root).unwrap_or_else(|arc| (*arc).clone()))
}

#[allow(clippy::type_complexity)]
fn analyse_canonical_occurrences_counted_at<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    rem: &mut u64,
    root_scope: Arc<OccurrenceScope>,
    root_term: &CanonicalTerm<G>,
) -> Result<
    (
        CheckedOccurrence<G>,
        Option<usize>,
        GlobalTypeEvidence<G>,
        Arc<OnceLock<GlobalTypeEvidence<G>>>,
    ),
    CountedCoreFailure<CoreCheckError>,
> {
    enum Step<'a, G> {
        Visit(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        FinishApp(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        FinishLam(Arc<OccurrenceScope>, &'a CanonicalTerm<G>, CoreType),
        FinishNot(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        CheckPropLeft,
        CheckImpLeft,
        CheckEqLeft(CoreType),
        FinishAnd(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        FinishOr(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        FinishImp(Arc<OccurrenceScope>, &'a CanonicalTerm<G>),
        FinishEq(Arc<OccurrenceScope>, &'a CanonicalTerm<G>, CoreType),
        FinishForall(Arc<OccurrenceScope>, &'a CanonicalTerm<G>, CoreType),
        FinishExists(Arc<OccurrenceScope>, &'a CanonicalTerm<G>, CoreType),
    }

    let root_globals: Arc<OnceLock<GlobalTypeEvidence<G>>> = Arc::new(OnceLock::new());
    let mut seen_globals: BTreeMap<G, CoreType> = BTreeMap::new();
    let mut steps = vec![Step::Visit(root_scope, root_term)];
    let mut results: Vec<(Arc<CheckedOccurrence<G>>, Option<usize>)> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(scope, term) => {
                *rem = consume_core_structural_work(*rem)?;
                let bd = scope.binder_depth;
                match term {
                    CanonicalTerm::Bound(index) => {
                        let ty = counted_binder_at(rem, *index, &scope.context)?;
                        let min_lvl = if *index < bd {
                            Some(bd - *index - 1)
                        } else {
                            None
                        };
                        results.push(make_occurrence(
                            scope,
                            term,
                            ty,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Bound(*index),
                            min_lvl,
                        ));
                    }
                    CanonicalTerm::Global(g) => {
                        let ty = gt.lookup(g).ok_or(CountedCoreFailure::OperationFailed(
                            CoreCheckError::UnknownCoreGlobal,
                        ))?;
                        counted_record_seen_global(rem, &mut seen_globals, g, &ty)?;
                        results.push(make_occurrence(
                            scope,
                            term,
                            ty,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Global(g.clone()),
                            None,
                        ));
                    }
                    CanonicalTerm::Intrinsic(tag) => {
                        results.push(make_occurrence(
                            scope,
                            term,
                            tag.core_type(),
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Intrinsic(*tag),
                            None,
                        ));
                    }
                    CanonicalTerm::LogicalSelect(ty) => {
                        results.push(make_occurrence(
                            scope,
                            term,
                            ty.clone().logical_selection_type(),
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::LogicalSelect(ty.clone()),
                            None,
                        ));
                    }
                    CanonicalTerm::OpaqueInteger(n) => {
                        results.push(make_occurrence(
                            scope,
                            term,
                            CoreType::Set,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::OpaqueInteger(n.clone()),
                            None,
                        ));
                    }
                    CanonicalTerm::Falsum => {
                        results.push(make_occurrence(
                            scope,
                            term,
                            CoreType::Prop,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Falsum,
                            None,
                        ));
                    }
                    CanonicalTerm::Truth => {
                        results.push(make_occurrence(
                            scope,
                            term,
                            CoreType::Prop,
                            Arc::clone(&root_globals),
                            CheckedOccurrenceView::Truth,
                            None,
                        ));
                    }
                    CanonicalTerm::App(f, a) => {
                        steps.push(Step::FinishApp(scope.clone(), term));
                        steps.push(Step::Visit(scope.clone(), a.as_ref()));
                        steps.push(Step::Visit(scope, f.as_ref()));
                    }
                    CanonicalTerm::Lam(binder, body) => {
                        let child_scope = Arc::new(OccurrenceScope {
                            context: scope.context.push(binder.clone()),
                            ambient: scope.ambient.clone(),
                            binder_depth: bd + 1,
                        });
                        steps.push(Step::FinishLam(scope, term, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(scope.clone(), term));
                        steps.push(Step::Visit(scope, p.as_ref()));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(scope.clone(), term));
                        steps.push(Step::Visit(scope.clone(), r.as_ref()));
                        steps.push(Step::CheckPropLeft);
                        steps.push(Step::Visit(scope, l.as_ref()));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(scope.clone(), term));
                        steps.push(Step::Visit(scope.clone(), r.as_ref()));
                        steps.push(Step::CheckPropLeft);
                        steps.push(Step::Visit(scope, l.as_ref()));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(scope.clone(), term));
                        steps.push(Step::Visit(scope.clone(), r.as_ref()));
                        steps.push(Step::CheckImpLeft);
                        steps.push(Step::Visit(scope, l.as_ref()));
                    }
                    CanonicalTerm::Eq(op, l, r) => {
                        steps.push(Step::FinishEq(scope.clone(), term, op.clone()));
                        steps.push(Step::Visit(scope.clone(), r.as_ref()));
                        steps.push(Step::CheckEqLeft(op.clone()));
                        steps.push(Step::Visit(scope, l.as_ref()));
                    }
                    CanonicalTerm::Forall(binder, body) => {
                        let child_scope = Arc::new(OccurrenceScope {
                            context: scope.context.push(binder.clone()),
                            ambient: scope.ambient.clone(),
                            binder_depth: bd + 1,
                        });
                        steps.push(Step::FinishForall(scope, term, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                    CanonicalTerm::Exists(binder, body) => {
                        let child_scope = Arc::new(OccurrenceScope {
                            context: scope.context.push(binder.clone()),
                            ambient: scope.ambient.clone(),
                            binder_depth: bd + 1,
                        });
                        steps.push(Step::FinishExists(scope, term, binder.clone()));
                        steps.push(Step::Visit(child_scope, body.as_ref()));
                    }
                }
            }
            Step::CheckPropLeft => {
                let (lo, _) = results.last().expect("left prop");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    lo.core_type(),
                    CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: lo.core_type().clone(),
                    },
                )?;
            }
            Step::CheckImpLeft => {
                let (lo, _) = results.last().expect("left imp");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    lo.core_type(),
                    CoreCheckError::ImplicationOperandTypeMismatch(lo.core_type().clone()),
                )?;
            }
            Step::CheckEqLeft(op) => {
                let (lo, _) = results.last().expect("left eq");
                counted_require_type(
                    rem,
                    &op,
                    lo.core_type(),
                    CoreCheckError::EqualityOperandTypeMismatch {
                        expected: op.clone(),
                        actual: lo.core_type().clone(),
                    },
                )?;
            }
            Step::FinishApp(scope, term) => {
                let (ao, am) = results.pop().expect("app arg");
                let (fo, fm) = results.pop().expect("app fn");
                let res_ty = match fo.core_type() {
                    CoreType::Arrow(expected, result) => {
                        counted_require_type(
                            rem,
                            expected,
                            ao.core_type(),
                            CoreCheckError::ApplicationArgumentTypeMismatch {
                                expected: (**expected).clone(),
                                actual: ao.core_type().clone(),
                            },
                        )?;
                        (**result).clone()
                    }
                    other => {
                        return Err(CountedCoreFailure::OperationFailed(
                            CoreCheckError::AppliedNonFunction(other.clone()),
                        ))
                    }
                };
                results.push(make_occurrence(
                    scope,
                    term,
                    res_ty,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Application(fo, ao),
                    min_opt(fm, am),
                ));
            }
            Step::FinishLam(scope, term, binder) => {
                let (bo, bm) = results.pop().expect("lam body");
                let ty = CoreType::arrow(binder.clone(), bo.core_type().clone());
                results.push(make_occurrence(
                    scope,
                    term,
                    ty,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Lambda(binder, bo),
                    bm,
                ));
            }
            Step::FinishNot(scope, term) => {
                let (po, pm) = results.pop().expect("not body");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    po.core_type(),
                    CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: po.core_type().clone(),
                    },
                )?;
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Negation(po),
                    pm,
                ));
            }
            Step::FinishAnd(scope, term) => {
                let (ro, rm) = results.pop().expect("and rhs");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    ro.core_type(),
                    CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: ro.core_type().clone(),
                    },
                )?;
                let (lo, lm) = results.pop().expect("and lhs");
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Conjunction(lo, ro),
                    min_opt(lm, rm),
                ));
            }
            Step::FinishOr(scope, term) => {
                let (ro, rm) = results.pop().expect("or rhs");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    ro.core_type(),
                    CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: ro.core_type().clone(),
                    },
                )?;
                let (lo, lm) = results.pop().expect("or lhs");
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Disjunction(lo, ro),
                    min_opt(lm, rm),
                ));
            }
            Step::FinishImp(scope, term) => {
                let (ro, rm) = results.pop().expect("imp rhs");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    ro.core_type(),
                    CoreCheckError::ImplicationOperandTypeMismatch(ro.core_type().clone()),
                )?;
                let (lo, lm) = results.pop().expect("imp lhs");
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Implication(lo, ro),
                    min_opt(lm, rm),
                ));
            }
            Step::FinishEq(scope, term, op) => {
                let (ro, rm) = results.pop().expect("eq rhs");
                counted_require_type(
                    rem,
                    &op,
                    ro.core_type(),
                    CoreCheckError::EqualityOperandTypeMismatch {
                        expected: op.clone(),
                        actual: ro.core_type().clone(),
                    },
                )?;
                let (lo, lm) = results.pop().expect("eq lhs");
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Equality(op, lo, ro),
                    min_opt(lm, rm),
                ));
            }
            Step::FinishForall(scope, term, binder) => {
                let (bo, bm) = results.pop().expect("forall body");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    bo.core_type(),
                    CoreCheckError::QuantifierBodyTypeMismatch(bo.core_type().clone()),
                )?;
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Universal(binder, bo),
                    bm,
                ));
            }
            Step::FinishExists(scope, term, binder) => {
                let (bo, bm) = results.pop().expect("exists body");
                counted_require_type(
                    rem,
                    &CoreType::Prop,
                    bo.core_type(),
                    CoreCheckError::QuantifierBodyTypeMismatch(bo.core_type().clone()),
                )?;
                results.push(make_occurrence(
                    scope,
                    term,
                    CoreType::Prop,
                    Arc::clone(&root_globals),
                    CheckedOccurrenceView::Existential(binder, bo),
                    bm,
                ));
            }
        }
    }

    let inferred_globals = seal_global_types(seen_globals);
    let (root, min_lvl) = results.pop().expect("root counted occurrence");
    Ok((
        Arc::try_unwrap(root).unwrap_or_else(|arc| (*arc).clone()),
        min_lvl,
        inferred_globals,
        root_globals,
    ))
}

pub fn counted_analyse_canonical_occurrences<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    ambient: &CoreContext,
    term: &CanonicalTerm<G>,
) -> (
    Result<CheckedOccurrence<G>, CountedCoreFailure<CoreCheckError>>,
    u64,
) {
    let mut rem = remaining;
    let scope = Arc::new(OccurrenceScope {
        context: ambient.clone(),
        ambient: ambient.clone(),
        binder_depth: 0,
    });
    match analyse_canonical_occurrences_counted_at(global_typing, &mut rem, scope, term) {
        Ok((occ, _, inferred_globals, root_globals)) => {
            let _ = root_globals.set(inferred_globals);
            (Ok(occ), rem)
        }
        Err(e) => (Err(e), rem),
    }
}

pub fn counted_analyse_scoped_occurrences_under_binders<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    remaining: u64,
    binder_depth: usize,
    checked: &ScopedCheckedCore<G>,
) -> (
    Result<CheckedOccurrence<G>, CountedCoreFailure<CheckedOccurrenceAnalysisError>>,
    u64,
) {
    let mut rem = remaining;
    let mut ambient = checked.context().clone();
    for _ in 0..binder_depth {
        if rem == 0 {
            return (Err(CountedCoreFailure::StructuralWorkExhausted), 0);
        }
        match ambient.uncons() {
            None => {
                return (
                    Err(CountedCoreFailure::OperationFailed(
                        CheckedOccurrenceAnalysisError::BinderDepthOutOfScope,
                    )),
                    rem,
                );
            }
            Some((_, rest)) => {
                rem -= 1;
                ambient = rest;
            }
        }
    }
    let scope = Arc::new(OccurrenceScope {
        context: checked.context().clone(),
        ambient,
        binder_depth,
    });
    let (occ, _, inferred_globals, root_globals) = match analyse_canonical_occurrences_counted_at(
        global_typing,
        &mut rem,
        scope,
        checked.term(),
    ) {
        Ok(v) => v,
        Err(e) => {
            return (
                Err(e.map_error(CheckedOccurrenceAnalysisError::CheckFailed)),
                rem,
            )
        }
    };
    let (same, after_type) = counted_core_type_identity(rem, occ.core_type(), checked.core_type());
    rem = after_type;
    match same {
        Err(e) => return (Err(e.widen()), rem),
        Ok(false) => {
            return (
                Err(CountedCoreFailure::OperationFailed(
                    CheckedOccurrenceAnalysisError::RootTypeMismatch {
                        expected: checked.core_type().clone(),
                        actual: occ.core_type().clone(),
                    },
                )),
                rem,
            );
        }
        Ok(true) => {}
    }
    match counted_verify_and_merge_sealed_globals(
        &mut rem,
        global_typing,
        &checked.global_types,
        inferred_globals,
        false,
    ) {
        Ok(merged_globals) => {
            let _ = root_globals.set(merged_globals);
            (Ok(occ), rem)
        }
        Err(e) => (
            Err(e.map_error(CheckedOccurrenceAnalysisError::CheckFailed)),
            rem,
        ),
    }
}

pub fn counted_rebase_checked_occurrence<G: Clone>(
    remaining: u64,
    occurrence: &CheckedOccurrence<G>,
) -> (
    Result<Option<ScopedCheckedCore<G>>, CountedCoreFailure<CheckedOccurrenceRebaseInvariant>>,
    u64,
) {
    if occurrence.depends {
        return (Ok(None), remaining);
    }
    let binder_depth = occurrence.scope.binder_depth;
    if binder_depth == 0 {
        return (
            Ok(Some(ScopedCheckedCore::seal_with_globals(
                occurrence.scope.ambient.clone(),
                occurrence.core_type.clone(),
                occurrence.term.clone(),
                occurrence.resolved_global_types(),
            ))),
            remaining,
        );
    }

    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>, u128),
        BuildApp,
        BuildLam(CoreType),
        BuildNot,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
    }

    let mut rem = remaining;
    let mut steps = vec![Step::Visit(&occurrence.term, 0)];
    let mut values: Vec<CanonicalTerm<G>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(candidate, local_depth) => {
                rem = match consume_core_structural_work(rem) {
                    Ok(r) => r,
                    Err(e) => return (Err(e), rem),
                };
                match candidate {
                    CanonicalTerm::Bound(index) => {
                        let idx_u128 = *index as u128;
                        if idx_u128 < local_depth {
                            values.push(CanonicalTerm::Bound(*index));
                        } else if idx_u128 - local_depth < binder_depth as u128 {
                            return (
                                Err(CountedCoreFailure::OperationFailed(
                                    CheckedOccurrenceRebaseInvariant,
                                )),
                                rem,
                            );
                        } else {
                            values.push(CanonicalTerm::Bound(*index - binder_depth));
                        }
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => values.push(candidate.clone()),
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::BuildApp);
                        steps.push(Step::Visit(r.as_ref(), local_depth));
                        steps.push(Step::Visit(l.as_ref(), local_depth));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::BuildLam(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), local_depth + 1));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::BuildNot);
                        steps.push(Step::Visit(p.as_ref(), local_depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::BuildAnd);
                        steps.push(Step::Visit(r.as_ref(), local_depth));
                        steps.push(Step::Visit(l.as_ref(), local_depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::BuildOr);
                        steps.push(Step::Visit(r.as_ref(), local_depth));
                        steps.push(Step::Visit(l.as_ref(), local_depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::BuildImp);
                        steps.push(Step::Visit(r.as_ref(), local_depth));
                        steps.push(Step::Visit(l.as_ref(), local_depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::BuildEq(ty.clone()));
                        steps.push(Step::Visit(r.as_ref(), local_depth));
                        steps.push(Step::Visit(l.as_ref(), local_depth));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::BuildForall(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), local_depth + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::BuildExists(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), local_depth + 1));
                    }
                }
            }
            Step::BuildApp => {
                let r = values.pop().expect("app rhs");
                let l = values.pop().expect("app lhs");
                values.push(CanonicalTerm::app(l, r));
            }
            Step::BuildLam(ty) => {
                let b = values.pop().expect("lam body");
                values.push(CanonicalTerm::lam(ty, b));
            }
            Step::BuildNot => {
                let p = values.pop().expect("not body");
                values.push(CanonicalTerm::not(p));
            }
            Step::BuildAnd => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                values.push(CanonicalTerm::and(l, r));
            }
            Step::BuildOr => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                values.push(CanonicalTerm::or(l, r));
            }
            Step::BuildImp => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                values.push(CanonicalTerm::imp(l, r));
            }
            Step::BuildEq(ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                values.push(CanonicalTerm::eq_term(ty, l, r));
            }
            Step::BuildForall(ty) => {
                let b = values.pop().expect("forall body");
                values.push(CanonicalTerm::forall(ty, b));
            }
            Step::BuildExists(ty) => {
                let b = values.pop().expect("exists body");
                values.push(CanonicalTerm::exists(ty, b));
            }
        }
    }
    let rebased = values.pop().expect("rebased root");
    (
        Ok(Some(ScopedCheckedCore::seal_with_globals(
            occurrence.scope.ambient.clone(),
            occurrence.core_type.clone(),
            rebased,
            occurrence.resolved_global_types(),
        ))),
        rem,
    )
}

/// Syntax identity key under extension of one nominal lexical scope.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum LevelOrGlobal<G> {
    Level(usize),
    Global(G),
}

pub fn counted_scoped_level_key<G: Clone>(
    available: u64,
    scoped: &ScopedCheckedCore<G>,
) -> (
    Result<CanonicalTerm<LevelOrGlobal<G>>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let mut rem = available;
    let mut ambient = 0usize;
    for _ in scoped.context().iter() {
        rem = match consume_core_structural_work(rem) {
            Ok(r) => r,
            Err(e) => return (Err(e), rem),
        };
        ambient += 1;
    }
    let res = traverse_canonical_scope(
        &mut || {
            rem = consume_core_structural_work(rem)?;
            Ok(())
        },
        &mut |g: &G| Ok(CanonicalTerm::Global(LevelOrGlobal::Global(g.clone()))),
        &mut |_v, depth, index| {
            if index < depth {
                Ok(CanonicalTerm::Bound(index))
            } else {
                Ok(CanonicalTerm::Global(LevelOrGlobal::Level(
                    ambient - (index - depth) - 1,
                )))
            }
        },
        0,
        scoped.term(),
    );
    (res, rem)
}
