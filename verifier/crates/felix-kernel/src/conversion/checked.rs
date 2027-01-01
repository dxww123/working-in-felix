//! Checked conversion facade (`Felix.Checking.Kernel.Conversion.Checked`).
//! Sealed witness & cost types prevent external forgery.

use std::collections::BTreeMap;

use felix_core::{
    consume_core_structural_work, counted_admit_scoped_checked_core, counted_canonical_identity,
    counted_check_scoped_canonical_core, counted_core_type_identity,
    counted_core_type_list_identity, counted_scoped_with_merged_globals, CoreCheckError,
    CoreContext, CoreType, CountedCoreFailure, GlobalTyping, ScopedCheckedCore,
};

use super::pure::{self, EngineFailure, QuotedCore, QuotedSpineStep};

/// Production conversion operation limit (`2,000,000` work units).
pub const PRODUCTION_CONVERSION_OPERATION_LIMIT: ConversionLimit = ConversionLimit(2_000_000);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ConversionLimit(u64);

impl ConversionLimit {
    #[inline]
    pub const fn new(amount: u64) -> Self {
        Self(amount)
    }

    #[inline]
    pub const fn amount(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ConversionPool(u64);

impl ConversionPool {
    #[inline]
    pub const fn new(amount: u64) -> Self {
        Self(amount)
    }

    #[inline]
    pub const fn amount(self) -> u64 {
        self.0
    }

    #[inline]
    pub const fn cap_limit(self, requested: ConversionLimit) -> ConversionLimit {
        ConversionLimit(if self.0 < requested.0 {
            self.0
        } else {
            requested.0
        })
    }

    #[inline]
    pub const fn debit(self, cost: ConversionCost) -> Option<ConversionPool> {
        if cost.0 <= self.0 {
            Some(ConversionPool(self.0 - cost.0))
        } else {
            None
        }
    }
}

/// Sealed conversion cost. Cannot be forged outside `felix-kernel`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ConversionCost(u64);

impl ConversionCost {
    // A decoded claim stays private to the candidate until exact-cost replay.
    #[inline]
    pub(crate) const fn from_raw(amount: u64) -> Self {
        Self(amount)
    }

    #[inline]
    pub const fn amount(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Debug)]
pub struct ConversionRecoveryTyping<G> {
    pub operation_typing: GlobalTyping<G>,
    pub destination_typing: GlobalTyping<G>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ConversionDecision {
    Convertible,
    NotConvertible,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConversionInputError {
    ContextMismatch(CoreContext, CoreContext),
    RootTypeMismatch(CoreType, CoreType),
    AdmissionFailure(CoreCheckError),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConversionInternalError {
    ExpectedArrow(CoreType),
    TypeFlowMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    BoundIndexOutOfScope {
        depth: usize,
        index: usize,
    },
    SemanticLevelOutOfScope {
        depth: usize,
        level: usize,
    },
    ReflectedLevelEscaped {
        depth: usize,
        level: usize,
    },
    QuotedCoreRejected(CoreCheckError),
    RecoveredTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    WitnessReplayMismatch,
    WitnessReplayCostMismatch {
        recorded: ConversionCost,
        replayed: ConversionCost,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConversionFailure {
    InputFailure(ConversionInputError),
    CheckedRecoveryFailure(CoreCheckError),
    LimitExhausted(ConversionLimit),
    InvariantFailure(ConversionInternalError),
}

/// Sealed conversion report retaining both outcome and spent cost.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConversionReport<T> {
    result: Result<T, ConversionFailure>,
    cost: ConversionCost,
}

impl<T> ConversionReport<T> {
    #[inline]
    pub fn result(&self) -> &Result<T, ConversionFailure> {
        &self.result
    }

    #[inline]
    pub fn into_result(self) -> Result<T, ConversionFailure> {
        self.result
    }

    #[inline]
    pub const fn cost(&self) -> ConversionCost {
        self.cost
    }
}

/// Sealed conversion witness. Only `felix-kernel` can construct or eliminate it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SuccessfulConversion<G> {
    source: ScopedCheckedCore<G>,
    target: ScopedCheckedCore<G>,
    cost: ConversionCost,
}

impl<G> SuccessfulConversion<G> {
    pub(crate) fn source(&self) -> &ScopedCheckedCore<G> {
        &self.source
    }

    pub(crate) fn target(&self) -> &ScopedCheckedCore<G> {
        &self.target
    }

    pub(crate) const fn cost(&self) -> ConversionCost {
        self.cost
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConversionWitnessResult<G> {
    NotConvertible,
    Convertible(SuccessfulConversion<G>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedSpine<G> {
    steps: Vec<PreparedSpineStep<G>>,
    terminal: ScopedCheckedCore<G>,
}

impl<G> PreparedSpine<G> {
    pub fn steps(&self) -> &[PreparedSpineStep<G>] {
        &self.steps
    }

    pub fn terminal(&self) -> &ScopedCheckedCore<G> {
        &self.terminal
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparedSpineStep<G> {
    Universal(CoreType),
    Premise(ScopedCheckedCore<G>),
}

struct CheckedRunner {
    original_limit: ConversionLimit,
    remaining: u64,
}

enum SealedGlobalBudget<'a> {
    Inline { hidden_work: &'a mut u64 },
    External { remaining: &'a mut u64 },
}

enum SealedCheckError {
    Conversion(ConversionFailure),
    ExternalBudgetExhausted,
}

impl From<ConversionFailure> for SealedCheckError {
    fn from(e: ConversionFailure) -> Self {
        Self::Conversion(e)
    }
}

pub(crate) enum ReplayConversionFailure {
    AdmissionBudgetExhausted,
    Conversion(ConversionFailure),
}

impl CheckedRunner {
    fn new(limit: ConversionLimit) -> Self {
        Self {
            original_limit: limit,
            remaining: limit.amount(),
        }
    }

    fn finish<T>(self, result: Result<T, ConversionFailure>) -> ConversionReport<T> {
        ConversionReport {
            result,
            cost: ConversionCost(self.original_limit.amount() - self.remaining),
        }
    }

    fn exhausted(&self) -> ConversionFailure {
        ConversionFailure::LimitExhausted(self.original_limit)
    }

    fn compare_types(
        &mut self,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<bool, ConversionFailure> {
        let (res, after) = counted_core_type_identity(self.remaining, left, right);
        self.remaining = after;
        res.map_err(|_| self.exhausted())
    }

    fn compare_contexts(
        &mut self,
        left: &CoreContext,
        right: &CoreContext,
    ) -> Result<bool, ConversionFailure> {
        let (res, after) = counted_core_type_list_identity(self.remaining, left, right);
        self.remaining = after;
        res.map_err(|_| self.exhausted())
    }

    fn compare_canonical_roots<G: Eq>(
        &mut self,
        left: &felix_core::CanonicalTerm<G>,
        right: &felix_core::CanonicalTerm<G>,
    ) -> Result<bool, ConversionFailure> {
        let (res, after) = counted_canonical_identity(self.remaining, left, right);
        self.remaining = after;
        res.map_err(|_| self.exhausted())
    }

    fn admit_syntactic<G: Clone + Ord>(
        &mut self,
        gt: &GlobalTyping<G>,
        checked: &ScopedCheckedCore<G>,
    ) -> Result<ScopedCheckedCore<G>, ConversionFailure> {
        let (res, after) = felix_core::counted_check_scoped_canonical_core(
            gt,
            self.remaining,
            checked.context(),
            checked.term(),
        );
        self.remaining = after;
        let admitted = match res {
            Ok(admitted) => admitted,
            Err(CountedCoreFailure::StructuralWorkExhausted) => return Err(self.exhausted()),
            Err(CountedCoreFailure::OperationFailed(cause)) => {
                return Err(ConversionFailure::InputFailure(
                    ConversionInputError::AdmissionFailure(cause),
                ));
            }
        };
        if !self.compare_types(checked.core_type(), admitted.core_type())? {
            return Err(ConversionFailure::InputFailure(
                ConversionInputError::AdmissionFailure(CoreCheckError::ExpectedCoreType {
                    expected: checked.core_type().clone(),
                    actual: admitted.core_type().clone(),
                }),
            ));
        }
        Ok(admitted)
    }

    fn charge_sealed_unit(
        &mut self,
        budget: &mut SealedGlobalBudget<'_>,
    ) -> Result<(), SealedCheckError> {
        match budget {
            SealedGlobalBudget::Inline { hidden_work } => {
                match consume_core_structural_work::<std::convert::Infallible>(self.remaining) {
                    Ok(after) => {
                        self.remaining = after;
                        **hidden_work = hidden_work.saturating_add(1);
                        Ok(())
                    }
                    Err(_) => {
                        self.remaining = 0;
                        Err(SealedCheckError::Conversion(self.exhausted()))
                    }
                }
            }
            SealedGlobalBudget::External { remaining } => {
                match consume_core_structural_work::<std::convert::Infallible>(**remaining) {
                    Ok(after) => {
                        **remaining = after;
                        Ok(())
                    }
                    Err(_) => {
                        **remaining = 0;
                        Err(SealedCheckError::ExternalBudgetExhausted)
                    }
                }
            }
        }
    }

    fn compare_types_sealed(
        &mut self,
        budget: &mut SealedGlobalBudget<'_>,
        left: &CoreType,
        right: &CoreType,
    ) -> Result<bool, SealedCheckError> {
        match budget {
            SealedGlobalBudget::Inline { hidden_work } => {
                let before = self.remaining;
                let (res, after) = counted_core_type_identity(self.remaining, left, right);
                self.remaining = after;
                **hidden_work = hidden_work.saturating_add(before - after);
                res.map_err(|_| SealedCheckError::Conversion(self.exhausted()))
            }
            SealedGlobalBudget::External { remaining } => {
                let mut charge = || -> Result<(), SealedCheckError> {
                    match consume_core_structural_work::<std::convert::Infallible>(**remaining) {
                        Ok(after) => {
                            **remaining = after;
                            Ok(())
                        }
                        Err(_) => {
                            **remaining = 0;
                            Err(SealedCheckError::ExternalBudgetExhausted)
                        }
                    }
                };
                left.counted_eq_with(right, &mut charge)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_and_merge_sealed_globals<G: Clone + Ord>(
        &mut self,
        gt: &GlobalTyping<G>,
        expected_globals: &BTreeMap<G, CoreType>,
        hidden_seen: &mut BTreeMap<G, CoreType>,
        orig: &ScopedCheckedCore<G>,
        syn: &ScopedCheckedCore<G>,
        budget: &mut SealedGlobalBudget<'_>,
    ) -> Result<ScopedCheckedCore<G>, SealedCheckError> {
        let orig_entries = orig.global_type_entries();
        let syn_entries = syn.global_type_entries();
        let mut i = 0usize;
        let mut j = 0usize;
        let mut has_hidden = false;
        while i < orig_entries.len() {
            let (g, ty) = &orig_entries[i];
            while j < syn_entries.len() && syn_entries[j].0 < *g {
                j += 1;
            }
            if j < syn_entries.len() && syn_entries[j].0 == *g {
                // Visible global: already checked against `gt` in `admit_syntactic`;
                // verify recorded evidence agrees with `syn` under syntactic budget.
                if !self.compare_types(&syn_entries[j].1, ty)? {
                    return Err(SealedCheckError::Conversion(
                        ConversionFailure::InputFailure(ConversionInputError::AdmissionFailure(
                            CoreCheckError::InconsistentGlobalTyping {
                                expected: syn_entries[j].1.clone(),
                                actual: ty.clone(),
                            },
                        )),
                    ));
                }
                i += 1;
                j += 1;
            } else {
                // Hidden global carried on sealed evidence: meter strictly under `budget`.
                has_hidden = true;
                self.charge_sealed_unit(budget)?;
                let Some(actual) = gt.lookup(g) else {
                    return Err(SealedCheckError::Conversion(
                        ConversionFailure::InputFailure(ConversionInputError::AdmissionFailure(
                            CoreCheckError::UnknownCoreGlobal,
                        )),
                    ));
                };
                if !self.compare_types_sealed(budget, &actual, ty)? {
                    return Err(SealedCheckError::Conversion(
                        ConversionFailure::InputFailure(ConversionInputError::AdmissionFailure(
                            CoreCheckError::InconsistentGlobalTyping {
                                expected: ty.clone(),
                                actual,
                            },
                        )),
                    ));
                }
                if let Some(prev) = expected_globals.get(g) {
                    if !self.compare_types_sealed(budget, prev, ty)? {
                        return Err(SealedCheckError::Conversion(
                            ConversionFailure::InputFailure(
                                ConversionInputError::AdmissionFailure(
                                    CoreCheckError::InconsistentGlobalTyping {
                                        expected: prev.clone(),
                                        actual: ty.clone(),
                                    },
                                ),
                            ),
                        ));
                    }
                }
                if let Some(prev) = hidden_seen.get(g) {
                    if !self.compare_types_sealed(budget, prev, ty)? {
                        return Err(SealedCheckError::Conversion(
                            ConversionFailure::InputFailure(
                                ConversionInputError::AdmissionFailure(
                                    CoreCheckError::InconsistentGlobalTyping {
                                        expected: prev.clone(),
                                        actual: ty.clone(),
                                    },
                                ),
                            ),
                        ));
                    }
                } else {
                    hidden_seen.insert(g.clone(), ty.clone());
                }
                i += 1;
            }
        }
        if !has_hidden {
            return Ok(syn.clone());
        }
        let merged = match budget {
            SealedGlobalBudget::Inline { hidden_work } => {
                let before = self.remaining;
                let (res, after) = counted_scoped_with_merged_globals(self.remaining, syn, &[orig]);
                self.remaining = after;
                **hidden_work = hidden_work.saturating_add(before - after);
                match res {
                    Ok(m) => m,
                    Err(CountedCoreFailure::StructuralWorkExhausted) => {
                        return Err(SealedCheckError::Conversion(self.exhausted()));
                    }
                    Err(CountedCoreFailure::OperationFailed(cause)) => {
                        return Err(SealedCheckError::Conversion(
                            ConversionFailure::InputFailure(
                                ConversionInputError::AdmissionFailure(cause),
                            ),
                        ));
                    }
                }
            }
            SealedGlobalBudget::External { remaining } => {
                let (res, after) = counted_scoped_with_merged_globals(**remaining, syn, &[orig]);
                **remaining = after;
                match res {
                    Ok(m) => m,
                    Err(CountedCoreFailure::StructuralWorkExhausted) => {
                        return Err(SealedCheckError::ExternalBudgetExhausted);
                    }
                    Err(CountedCoreFailure::OperationFailed(cause)) => {
                        return Err(SealedCheckError::Conversion(
                            ConversionFailure::InputFailure(
                                ConversionInputError::AdmissionFailure(cause),
                            ),
                        ));
                    }
                }
            }
        };
        Ok(merged)
    }

    fn admit<G: Clone + Ord>(
        &mut self,
        gt: &GlobalTyping<G>,
        checked: &ScopedCheckedCore<G>,
    ) -> Result<ScopedCheckedCore<G>, ConversionFailure> {
        let (res, after) = counted_admit_scoped_checked_core(gt, self.remaining, checked);
        self.remaining = after;
        match res {
            Ok(admitted) => Ok(admitted),
            Err(CountedCoreFailure::StructuralWorkExhausted) => Err(self.exhausted()),
            Err(CountedCoreFailure::OperationFailed(cause)) => Err(
                ConversionFailure::InputFailure(ConversionInputError::AdmissionFailure(cause)),
            ),
        }
    }

    fn collect_consistent_globals<G: Clone + Ord>(
        &mut self,
        terms: &[&ScopedCheckedCore<G>],
    ) -> Result<BTreeMap<G, CoreType>, ConversionFailure> {
        let mut map: BTreeMap<G, CoreType> = BTreeMap::new();
        for term in terms {
            for (g, ty) in term.global_type_entries() {
                match consume_core_structural_work::<std::convert::Infallible>(self.remaining) {
                    Ok(after) => self.remaining = after,
                    Err(_) => {
                        self.remaining = 0;
                        return Err(self.exhausted());
                    }
                }
                if let Some(prev) = map.get(g) {
                    if !self.compare_types(prev, ty)? {
                        return Err(ConversionFailure::InputFailure(
                            ConversionInputError::AdmissionFailure(
                                CoreCheckError::InconsistentGlobalTyping {
                                    expected: prev.clone(),
                                    actual: ty.clone(),
                                },
                            ),
                        ));
                    }
                } else {
                    map.insert(g.clone(), ty.clone());
                }
            }
        }
        Ok(map)
    }

    fn require_pair_compatibility<G>(
        &mut self,
        left: &ScopedCheckedCore<G>,
        right: &ScopedCheckedCore<G>,
    ) -> Result<(), ConversionFailure> {
        if !self.compare_contexts(left.context(), right.context())? {
            return Err(ConversionFailure::InputFailure(
                ConversionInputError::ContextMismatch(
                    left.context().clone(),
                    right.context().clone(),
                ),
            ));
        }
        if !self.compare_types(left.core_type(), right.core_type())? {
            return Err(ConversionFailure::InputFailure(
                ConversionInputError::RootTypeMismatch(
                    left.core_type().clone(),
                    right.core_type().clone(),
                ),
            ));
        }
        Ok(())
    }

    fn translate_engine_failure(&self, e: EngineFailure) -> ConversionFailure {
        match e {
            EngineFailure::LimitExhausted => self.exhausted(),
            EngineFailure::ExpectedArrow(ty) => {
                ConversionFailure::InvariantFailure(ConversionInternalError::ExpectedArrow(ty))
            }
            EngineFailure::TypeFlowMismatch { expected, actual } => {
                ConversionFailure::InvariantFailure(ConversionInternalError::TypeFlowMismatch {
                    expected,
                    actual,
                })
            }
            EngineFailure::BoundIndexOutOfScope { depth, index } => {
                ConversionFailure::InvariantFailure(ConversionInternalError::BoundIndexOutOfScope {
                    depth,
                    index,
                })
            }
            EngineFailure::SemanticLevelOutOfScope { depth, level } => {
                ConversionFailure::InvariantFailure(
                    ConversionInternalError::SemanticLevelOutOfScope { depth, level },
                )
            }
        }
    }

    fn run_engine<T, F>(&mut self, f: F) -> Result<T, ConversionFailure>
    where
        F: FnOnce(u64) -> (Result<T, EngineFailure>, u64),
    {
        let (res, after) = f(self.remaining);
        self.remaining = after;
        res.map_err(|e| self.translate_engine_failure(e))
    }

    fn recover_quoted<G: Clone + Ord>(
        &mut self,
        destination: &GlobalTyping<G>,
        quoted: &QuotedCore<G>,
    ) -> Result<ScopedCheckedCore<G>, ConversionFailure> {
        let (res, after) = counted_check_scoped_canonical_core(
            destination,
            self.remaining,
            &quoted.context,
            &quoted.term,
        );
        self.remaining = after;
        let checked = match res {
            Ok(v) => v,
            Err(CountedCoreFailure::StructuralWorkExhausted) => return Err(self.exhausted()),
            Err(CountedCoreFailure::OperationFailed(CoreCheckError::UnknownCoreGlobal)) => {
                return Err(ConversionFailure::CheckedRecoveryFailure(
                    CoreCheckError::UnknownCoreGlobal,
                ))
            }
            Err(CountedCoreFailure::OperationFailed(cause)) => {
                return Err(ConversionFailure::InvariantFailure(
                    ConversionInternalError::QuotedCoreRejected(cause),
                ))
            }
        };
        if !self.compare_types(&quoted.core_type, checked.core_type())? {
            return Err(ConversionFailure::InvariantFailure(
                ConversionInternalError::RecoveredTypeMismatch {
                    expected: quoted.core_type.clone(),
                    actual: checked.core_type().clone(),
                },
            ));
        }
        Ok(checked)
    }
}

struct AdmittedConversionOutcome<G> {
    decision: ConversionDecision,
    left: ScopedCheckedCore<G>,
    right: ScopedCheckedCore<G>,
    syntactic_cost: ConversionCost,
}

fn convertible_checked_admitted_with_budget<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    limit: ConversionLimit,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
    external_sealed_budget: Option<&mut u64>,
) -> (
    Result<AdmittedConversionOutcome<G>, SealedCheckError>,
    ConversionCost,
) {
    let mut r = CheckedRunner::new(limit);
    let mut inline_hidden_work = 0u64;
    let res = (|| -> Result<AdmittedConversionOutcome<G>, SealedCheckError> {
        r.require_pair_compatibility(left, right)?;
        let l_syn = r.admit_syntactic(global_typing, left)?;
        let rt_syn = r.admit_syntactic(global_typing, right)?;
        let expected_globals = r.collect_consistent_globals(&[&l_syn, &rt_syn])?;
        let mut hidden_seen: BTreeMap<G, CoreType> = BTreeMap::new();
        let mut sealed_budget = match external_sealed_budget {
            Some(rem) => SealedGlobalBudget::External { remaining: rem },
            None => SealedGlobalBudget::Inline {
                hidden_work: &mut inline_hidden_work,
            },
        };
        let l = r.verify_and_merge_sealed_globals(
            global_typing,
            &expected_globals,
            &mut hidden_seen,
            left,
            &l_syn,
            &mut sealed_budget,
        )?;
        let rt = r.verify_and_merge_sealed_globals(
            global_typing,
            &expected_globals,
            &mut hidden_seen,
            right,
            &rt_syn,
            &mut sealed_budget,
        )?;
        if r.compare_canonical_roots(l.term(), rt.term())? {
            let total_spent = r.original_limit.amount() - r.remaining;
            let syntactic_cost = ConversionCost(total_spent.saturating_sub(inline_hidden_work));
            return Ok(AdmittedConversionOutcome {
                decision: ConversionDecision::Convertible,
                left: l,
                right: rt,
                syntactic_cost,
            });
        }
        let matches = r.run_engine(|rem| {
            pure::run_convertible(
                global_typing,
                &expected_globals,
                rem,
                l.context(),
                l.core_type(),
                l.term(),
                rt.term(),
            )
        })?;
        let decision = if matches {
            ConversionDecision::Convertible
        } else {
            ConversionDecision::NotConvertible
        };
        let total_spent = r.original_limit.amount() - r.remaining;
        let syntactic_cost = ConversionCost(total_spent.saturating_sub(inline_hidden_work));
        Ok(AdmittedConversionOutcome {
            decision,
            left: l,
            right: rt,
            syntactic_cost,
        })
    })();
    let total_cost = ConversionCost(r.original_limit.amount() - r.remaining);
    (res, total_cost)
}

fn convertible_checked_admitted<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    limit: ConversionLimit,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> ConversionReport<AdmittedConversionOutcome<G>> {
    let (res, cost) =
        convertible_checked_admitted_with_budget(global_typing, limit, left, right, None);
    let result = match res {
        Ok(out) => Ok(out),
        Err(SealedCheckError::Conversion(e)) => Err(e),
        Err(SealedCheckError::ExternalBudgetExhausted) => {
            unreachable!("inline sealed budget never reports external exhaustion")
        }
    };
    ConversionReport { result, cost }
}

pub fn convertible_checked<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    limit: ConversionLimit,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> ConversionReport<ConversionDecision> {
    let report = convertible_checked_admitted(global_typing, limit, left, right);
    let cost = report.cost();
    let result = report.into_result().map(|out| out.decision);
    ConversionReport { result, cost }
}

pub fn beta_normalize_checked<G: Clone + Ord>(
    typing: &ConversionRecoveryTyping<G>,
    limit: ConversionLimit,
    checked: &ScopedCheckedCore<G>,
) -> ConversionReport<ScopedCheckedCore<G>> {
    let mut r = CheckedRunner::new(limit);
    let res = (|| {
        let admitted = r.admit(&typing.operation_typing, checked)?;
        let expected_globals = r.collect_consistent_globals(&[&admitted])?;
        let quoted = r.run_engine(|rem| {
            pure::run_beta_normalize(
                &typing.operation_typing,
                &expected_globals,
                rem,
                admitted.context(),
                admitted.core_type(),
                admitted.term(),
            )
        })?;
        r.recover_quoted(&typing.destination_typing, &quoted)
    })();
    r.finish(res)
}

pub fn residualize_head_checked<G: Clone + Ord>(
    typing: &ConversionRecoveryTyping<G>,
    limit: ConversionLimit,
    checked: &ScopedCheckedCore<G>,
) -> ConversionReport<ScopedCheckedCore<G>> {
    let mut r = CheckedRunner::new(limit);
    let res = (|| {
        let admitted = r.admit(&typing.operation_typing, checked)?;
        let expected_globals = r.collect_consistent_globals(&[&admitted])?;
        let quoted = r.run_engine(|rem| {
            pure::run_residualize_head(
                &typing.operation_typing,
                &expected_globals,
                rem,
                admitted.context(),
                admitted.core_type(),
                admitted.term(),
            )
        })?;
        r.recover_quoted(&typing.destination_typing, &quoted)
    })();
    r.finish(res)
}

pub fn prepare_implication_spine_checked<G: Clone + Ord>(
    typing: &ConversionRecoveryTyping<G>,
    limit: ConversionLimit,
    checked: &ScopedCheckedCore<G>,
) -> ConversionReport<PreparedSpine<G>> {
    let mut r = CheckedRunner::new(limit);
    let res = (|| {
        if !r.compare_types(&CoreType::Prop, checked.core_type())? {
            return Err(ConversionFailure::InputFailure(
                ConversionInputError::RootTypeMismatch(CoreType::Prop, checked.core_type().clone()),
            ));
        }
        let admitted = r.admit(&typing.operation_typing, checked)?;
        let expected_globals = r.collect_consistent_globals(&[&admitted])?;
        let spine = r.run_engine(|rem| {
            pure::run_prepare_implication_spine(
                &typing.operation_typing,
                &expected_globals,
                rem,
                admitted.context(),
                admitted.term(),
            )
        })?;
        let cap = spine
            .steps
            .len()
            .min(usize::try_from(r.remaining).unwrap_or(usize::MAX));
        let mut steps = Vec::with_capacity(cap);
        for step in spine.steps {
            if r.remaining == 0 {
                return Err(r.exhausted());
            }
            r.remaining -= 1;
            match step {
                QuotedSpineStep::Universal(ty) => steps.push(PreparedSpineStep::Universal(ty)),
                QuotedSpineStep::Premise(p) => {
                    let recovered = r.recover_quoted(&typing.destination_typing, &p)?;
                    steps.push(PreparedSpineStep::Premise(recovered));
                }
            }
        }
        let terminal = r.recover_quoted(&typing.destination_typing, &spine.terminal)?;
        Ok(PreparedSpine { steps, terminal })
    })();
    r.finish(res)
}

pub fn witness_conversion_checked<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    limit: ConversionLimit,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> ConversionReport<ConversionWitnessResult<G>> {
    let report = convertible_checked_admitted(global_typing, limit, left, right);
    let cost = report.cost();
    let result = match report.into_result() {
        Err(e) => Err(e),
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::NotConvertible,
            ..
        }) => Ok(ConversionWitnessResult::NotConvertible),
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::Convertible,
            left: admitted_left,
            right: admitted_right,
            syntactic_cost,
        }) => Ok(ConversionWitnessResult::Convertible(SuccessfulConversion {
            source: admitted_left,
            target: admitted_right,
            cost: syntactic_cost,
        })),
    };
    ConversionReport { result, cost }
}

pub(crate) fn replay_stored_conversion_with_admission_budget<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    recorded_cost: ConversionCost,
    source: &ScopedCheckedCore<G>,
    target: &ScopedCheckedCore<G>,
    admission_remaining: &mut u64,
) -> Result<ConversionDecision, ReplayConversionFailure> {
    let limit = ConversionLimit::new(recorded_cost.amount());
    let (res, cost) = convertible_checked_admitted_with_budget(
        global_typing,
        limit,
        source,
        target,
        Some(admission_remaining),
    );
    let mismatch = Err(ReplayConversionFailure::Conversion(
        ConversionFailure::InvariantFailure(ConversionInternalError::WitnessReplayMismatch),
    ));
    match res {
        Err(SealedCheckError::ExternalBudgetExhausted) => {
            Err(ReplayConversionFailure::AdmissionBudgetExhausted)
        }
        Err(SealedCheckError::Conversion(ConversionFailure::LimitExhausted(_))) => mismatch,
        Err(SealedCheckError::Conversion(other)) => Err(ReplayConversionFailure::Conversion(other)),
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::NotConvertible,
            ..
        }) => mismatch,
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::Convertible,
            ..
        }) => {
            if cost == recorded_cost {
                Ok(ConversionDecision::Convertible)
            } else {
                Err(ReplayConversionFailure::Conversion(
                    ConversionFailure::InvariantFailure(
                        ConversionInternalError::WitnessReplayCostMismatch {
                            recorded: recorded_cost,
                            replayed: cost,
                        },
                    ),
                ))
            }
        }
    }
}

pub fn replay_stored_conversion_checked<G: Clone + Ord>(
    global_typing: &GlobalTyping<G>,
    recorded_cost: ConversionCost,
    source: &ScopedCheckedCore<G>,
    target: &ScopedCheckedCore<G>,
) -> ConversionReport<ConversionDecision> {
    let limit = ConversionLimit::new(recorded_cost.amount());
    // Use `SealedGlobalBudget::Inline` (`None`) to match `convertible_checked` and
    // `witness_conversion_checked`, whose public `ConversionReport::cost()` reports
    // `syntactic_cost + inline_hidden_work`.
    let (res, cost) =
        convertible_checked_admitted_with_budget(global_typing, limit, source, target, None);
    let mismatch = Err(ConversionFailure::InvariantFailure(
        ConversionInternalError::WitnessReplayMismatch,
    ));
    let result = match res {
        Err(SealedCheckError::ExternalBudgetExhausted)
        | Err(SealedCheckError::Conversion(ConversionFailure::LimitExhausted(_))) => mismatch,
        Err(SealedCheckError::Conversion(other)) => Err(other),
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::NotConvertible,
            ..
        }) => mismatch,
        Ok(AdmittedConversionOutcome {
            decision: ConversionDecision::Convertible,
            ..
        }) => {
            if cost == recorded_cost {
                Ok(ConversionDecision::Convertible)
            } else {
                Err(ConversionFailure::InvariantFailure(
                    ConversionInternalError::WitnessReplayCostMismatch {
                        recorded: recorded_cost,
                        replayed: cost,
                    },
                ))
            }
        }
    };
    ConversionReport { result, cost }
}
