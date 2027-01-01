//! Checked logical inference over scoped canonical HOL terms
//! (`Felix.Checking.Kernel.Semantics`).

use felix_core::{
    abstract_scoped_core, apply_scoped_core, check_scoped_canonical_core, close_scoped_exists,
    close_scoped_forall, conjoin_exact_scoped_core, consume_core_structural_work,
    counted_abstract_scoped_core, counted_apply_scoped_core, counted_canonical_identity,
    counted_check_scoped_canonical_core, counted_conjoin_exact_scoped_core,
    counted_core_type_identity, counted_core_type_list_identity, counted_equal_scoped_core,
    counted_imply_scoped_core, counted_instantiate_canonical, counted_instantiate_scoped_core,
    counted_scoped_compatible_with_global_typing, counted_scoped_with_merged_globals,
    counted_shift_canonical, disjoin_scoped_core, equal_scoped_core, falsum_scoped_core,
    imply_scoped_core, instantiate_canonical, instantiate_scoped_core, negate_scoped_core,
    open_scoped_exists, open_scoped_forall, open_scoped_implication,
    scoped_compatible_with_global_typing, scoped_with_merged_globals, shift_canonical,
    split_scoped_conjunction, split_scoped_disjunction, split_scoped_equality,
    split_scoped_negation, CanonicalTerm, CoreCheckError, CoreContext, CoreType,
    CountedCoreFailure, GlobalTyping, ScopedCheckedCore, ScopedInstantiationError,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelSemanticsError {
    ContextMismatch(CoreContext, CoreContext),
    BinderContextMismatch(CoreType, CoreContext),
    ExpectedProposition(CoreType),
    ExpectedImplication,
    ImplicationPremiseMismatch,
    ExpectedForall,
    ForallArgumentTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    ExpectedFalsum,
    ExpectedNegation,
    NegationPremiseMismatch,
    ExpectedConjunction,
    ExpectedDisjunction,
    DisjunctionBranchMismatch,
    ExpectedExists,
    ExistentialWitnessTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    ExistentialPremiseMismatch,
    ExistentialResultMismatch,
    ExpectedEquality,
    EqualityOperandTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    ExpectedFunctionEquality(CoreType),
    EqualityPremiseMismatch,
    ConclusionIllTyped(CoreCheckError),
    ScopedInstantiationFailed(ScopedInstantiationError),
    CheckedCompositionFailed(String),
}

fn require_prop<G>(s: &ScopedCheckedCore<G>) -> Result<(), KernelSemanticsError> {
    if *s.core_type() == CoreType::Prop {
        Ok(())
    } else {
        Err(KernelSemanticsError::ExpectedProposition(
            s.core_type().clone(),
        ))
    }
}

fn require_same_context<G>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<(), KernelSemanticsError> {
    if left.context() == right.context() {
        Ok(())
    } else {
        Err(KernelSemanticsError::ContextMismatch(
            left.context().clone(),
            right.context().clone(),
        ))
    }
}

fn require_same_context_opt<G>(
    budget: &mut Option<&mut u64>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let mut charge = || -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
            *rem = consume_core_structural_work(*rem)?;
            Ok(())
        };
        if left
            .context()
            .counted_eq_with(right.context(), &mut charge)?
        {
            Ok(())
        } else {
            Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ContextMismatch(
                    left.context().clone(),
                    right.context().clone(),
                ),
            ))
        }
    } else {
        require_same_context(left, right).map_err(CountedCoreFailure::OperationFailed)
    }
}

fn require_same_type_opt(
    budget: &mut Option<&mut u64>,
    left: &CoreType,
    right: &CoreType,
) -> Result<bool, CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let mut charge = || -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
            *rem = consume_core_structural_work(*rem)?;
            Ok(())
        };
        left.counted_eq_with(right, &mut charge)
    } else {
        Ok(left == right)
    }
}

fn require_gt_compatible<G: Ord>(
    gt: &GlobalTyping<G>,
    s: &ScopedCheckedCore<G>,
) -> Result<(), KernelSemanticsError> {
    scoped_compatible_with_global_typing(gt, s).map_err(KernelSemanticsError::ConclusionIllTyped)
}

fn require_gt_compatible_opt<G: Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    s: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = counted_scoped_compatible_with_global_typing(*rem, gt, s);
        *rem = after;
        res.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    } else {
        require_gt_compatible(gt, s).map_err(CountedCoreFailure::OperationFailed)
    }
}

fn check_conclusion<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    check_scoped_canonical_core(gt, context, term).map_err(KernelSemanticsError::ConclusionIllTyped)
}

fn charge_step_opt(
    budget: &mut Option<&mut u64>,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        *rem = consume_core_structural_work(*rem)?;
    }
    Ok(())
}

fn merge_globals_opt<G: Clone + Ord>(
    budget: &mut Option<&mut u64>,
    target: &ScopedCheckedCore<G>,
    extra: &[&ScopedCheckedCore<G>],
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = counted_scoped_with_merged_globals(*rem, target, extra);
        *rem = after;
        res.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    } else {
        scoped_with_merged_globals(target, extra).map_err(|e| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ConclusionIllTyped(e))
        })
    }
}

fn same_term_opt<G: Eq>(
    budget: &mut Option<&mut u64>,
    l: &CanonicalTerm<G>,
    r: &CanonicalTerm<G>,
    err: KernelSemanticsError,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let mut charge = || -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
            *rem = consume_core_structural_work(*rem)?;
            Ok(())
        };
        if l.counted_eq_with(r, &mut charge)? {
            Ok(())
        } else {
            Err(CountedCoreFailure::OperationFailed(err))
        }
    } else if l == r {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(err))
    }
}

fn unwrap_unbudgeted<T>(
    res: Result<T, CountedCoreFailure<KernelSemanticsError>>,
) -> Result<T, KernelSemanticsError> {
    match res {
        Ok(v) => Ok(v),
        Err(CountedCoreFailure::OperationFailed(e)) => Err(e),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            unreachable!("unbudgeted semantics cannot exhaust structural work")
        }
    }
}

pub fn truth_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    context: &CoreContext,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    check_conclusion(gt, context, &CanonicalTerm::Truth)
}

pub(crate) fn negation_introduction_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    premise: &ScopedCheckedCore<G>,
    falsum_proof: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_same_context_opt(budget, premise, falsum_proof)?;
    require_prop(premise).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(falsum_proof).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, premise)?;
    require_gt_compatible_opt(gt, budget, falsum_proof)?;
    if !matches!(falsum_proof.term(), CanonicalTerm::Falsum) {
        return Err(CountedCoreFailure::OperationFailed(
            KernelSemanticsError::ExpectedFalsum,
        ));
    }
    charge_step_opt(budget)?;
    let concl = negate_scoped_core(premise).ok_or_else(|| {
        CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
            "negation introduction".into(),
        ))
    })?;
    let merged = merge_globals_opt(budget, &concl, &[falsum_proof])?;
    require_gt_compatible_opt(gt, budget, &merged)?;
    Ok(merged)
}

pub fn negation_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    premise: &ScopedCheckedCore<G>,
    falsum_proof: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(negation_introduction_budgeted(
        gt,
        &mut None,
        premise,
        falsum_proof,
    ))
}

pub(crate) fn negation_elimination_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    premise: &ScopedCheckedCore<G>,
    negation: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_same_context_opt(budget, premise, negation)?;
    require_prop(premise).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(negation).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, premise)?;
    require_gt_compatible_opt(gt, budget, negation)?;
    let inner = split_scoped_negation(negation).ok_or(CountedCoreFailure::OperationFailed(
        KernelSemanticsError::ExpectedNegation,
    ))?;
    same_term_opt(
        budget,
        inner.term(),
        premise.term(),
        KernelSemanticsError::NegationPremiseMismatch,
    )?;
    charge_step_opt(budget)?;
    let concl = falsum_scoped_core(premise.context().clone());
    merge_globals_opt(budget, &concl, &[premise, negation])
}

pub fn negation_elimination<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    premise: &ScopedCheckedCore<G>,
    negation: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(negation_elimination_budgeted(
        gt, &mut None, premise, negation,
    ))
}

pub fn conjunction_introduction<G: Clone + Ord>(
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(left, right)?;
    require_prop(left)?;
    require_prop(right)?;
    conjoin_exact_scoped_core(left, right).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("conjunction introduction".into())
    })
}

pub fn conjunction_left_elimination<G: Clone + Ord>(
    conj: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_prop(conj)?;
    let (left, _) =
        split_scoped_conjunction(conj).ok_or(KernelSemanticsError::ExpectedConjunction)?;
    Ok(left)
}

pub fn conjunction_right_elimination<G: Clone + Ord>(
    conj: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_prop(conj)?;
    let (_, right) =
        split_scoped_conjunction(conj).ok_or(KernelSemanticsError::ExpectedConjunction)?;
    Ok(right)
}

pub(crate) fn disjunction_left_introduction_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_same_context_opt(budget, left, right)?;
    require_prop(left).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(right).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, left)?;
    require_gt_compatible_opt(gt, budget, right)?;
    charge_step_opt(budget)?;
    let merged_left = merge_globals_opt(budget, left, &[right])?;
    disjoin_scoped_core(&merged_left, right).ok_or_else(|| {
        CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
            "disjunction left introduction".into(),
        ))
    })
}

pub fn disjunction_left_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(disjunction_left_introduction_budgeted(
        gt, &mut None, left, right,
    ))
}

pub(crate) fn disjunction_right_introduction_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_same_context_opt(budget, left, right)?;
    require_prop(left).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(right).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, left)?;
    require_gt_compatible_opt(gt, budget, right)?;
    charge_step_opt(budget)?;
    let merged_left = merge_globals_opt(budget, left, &[right])?;
    disjoin_scoped_core(&merged_left, right).ok_or_else(|| {
        CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
            "disjunction right introduction".into(),
        ))
    })
}

pub fn disjunction_right_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(disjunction_right_introduction_budgeted(
        gt, &mut None, left, right,
    ))
}

pub(crate) fn disjunction_elimination_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    disjunction: &ScopedCheckedCore<G>,
    left_branch: &ScopedCheckedCore<G>,
    right_branch: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_same_context_opt(budget, disjunction, left_branch)?;
    require_same_context_opt(budget, disjunction, right_branch)?;
    require_prop(disjunction).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(left_branch).map_err(CountedCoreFailure::OperationFailed)?;
    require_prop(right_branch).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, disjunction)?;
    require_gt_compatible_opt(gt, budget, left_branch)?;
    require_gt_compatible_opt(gt, budget, right_branch)?;
    let (left_disj, right_disj) = split_scoped_disjunction(disjunction).ok_or(
        CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedDisjunction),
    )?;
    let (left_prem, left_concl) = open_scoped_implication(left_branch).ok_or(
        CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedImplication),
    )?;
    let (right_prem, right_concl) = open_scoped_implication(right_branch).ok_or(
        CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedImplication),
    )?;
    same_term_opt(
        budget,
        left_prem.term(),
        left_disj.term(),
        KernelSemanticsError::DisjunctionBranchMismatch,
    )?;
    same_term_opt(
        budget,
        right_prem.term(),
        right_disj.term(),
        KernelSemanticsError::DisjunctionBranchMismatch,
    )?;
    same_term_opt(
        budget,
        left_concl.term(),
        right_concl.term(),
        KernelSemanticsError::DisjunctionBranchMismatch,
    )?;
    charge_step_opt(budget)?;
    merge_globals_opt(
        budget,
        &left_concl,
        &[disjunction, left_branch, right_branch],
    )
}

pub fn disjunction_elimination<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    disjunction: &ScopedCheckedCore<G>,
    left_branch: &ScopedCheckedCore<G>,
    right_branch: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(disjunction_elimination_budgeted(
        gt,
        &mut None,
        disjunction,
        left_branch,
        right_branch,
    ))
}

pub fn existential_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    witness: &ScopedCheckedCore<G>,
    body: &ScopedCheckedCore<G>,
    instantiated: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(witness, instantiated)?;
    require_prop(body)?;
    require_prop(instantiated)?;
    require_gt_compatible(gt, witness)?;
    require_gt_compatible(gt, body)?;
    require_gt_compatible(gt, instantiated)?;
    let Some((binder_ty, outer)) = body.context().uncons() else {
        return Err(KernelSemanticsError::BinderContextMismatch(
            witness.core_type().clone(),
            body.context().clone(),
        ));
    };
    if outer != *witness.context() {
        return Err(KernelSemanticsError::ContextMismatch(
            witness.context().clone(),
            outer,
        ));
    }
    if *binder_ty != *witness.core_type() {
        return Err(KernelSemanticsError::ExistentialWitnessTypeMismatch {
            expected: binder_ty.clone(),
            actual: witness.core_type().clone(),
        });
    }
    let expected = instantiate_canonical(witness.term(), body.term());
    if expected != *instantiated.term() {
        return Err(KernelSemanticsError::ExistentialPremiseMismatch);
    }
    let concl = close_scoped_exists(body).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("existential introduction".into())
    })?;
    scoped_with_merged_globals(&concl, &[witness, instantiated])
        .map_err(KernelSemanticsError::ConclusionIllTyped)
}

pub fn existential_elimination<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    existential: &ScopedCheckedCore<G>,
    result: &ScopedCheckedCore<G>,
    body_implication: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(existential, result)?;
    require_prop(existential)?;
    require_prop(result)?;
    require_prop(body_implication)?;
    require_gt_compatible(gt, existential)?;
    require_gt_compatible(gt, result)?;
    require_gt_compatible(gt, body_implication)?;
    let (binder_ty, body) =
        open_scoped_exists(existential).ok_or(KernelSemanticsError::ExpectedExists)?;
    let expected_ctx = existential.context().push(binder_ty);
    if *body_implication.context() != expected_ctx {
        return Err(KernelSemanticsError::ContextMismatch(
            expected_ctx,
            body_implication.context().clone(),
        ));
    }
    let (prem, concl) = open_scoped_implication(body_implication)
        .ok_or(KernelSemanticsError::ExpectedImplication)?;
    if prem.term() != body.term() {
        return Err(KernelSemanticsError::ExistentialPremiseMismatch);
    }
    let shifted_result = shift_canonical(1, 0, result.term());
    if concl.term() != &shifted_result {
        return Err(KernelSemanticsError::ExistentialResultMismatch);
    }
    scoped_with_merged_globals(result, &[existential, body_implication])
        .map_err(KernelSemanticsError::ConclusionIllTyped)
}

pub fn implication_elimination<G: Clone + Ord>(
    implication: &ScopedCheckedCore<G>,
    premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(implication, premise)?;
    require_prop(implication)?;
    require_prop(premise)?;
    let (expected_prem, conclusion) =
        open_scoped_implication(implication).ok_or(KernelSemanticsError::ExpectedImplication)?;
    if premise.term() != expected_prem.term() {
        return Err(KernelSemanticsError::ImplicationPremiseMismatch);
    }
    scoped_with_merged_globals(&conclusion, &[implication, premise])
        .map_err(KernelSemanticsError::ConclusionIllTyped)
}

pub fn implication_introduction<G: Clone + Ord>(
    premise: &ScopedCheckedCore<G>,
    conclusion: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(premise, conclusion)?;
    require_prop(premise)?;
    require_prop(conclusion)?;
    imply_scoped_core(premise, conclusion).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("implication introduction".into())
    })
}

pub fn forall_elimination<G: Clone + Ord>(
    universal: &ScopedCheckedCore<G>,
    argument: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(universal, argument)?;
    require_prop(universal)?;
    let (binder_ty, body) =
        open_scoped_forall(universal).ok_or(KernelSemanticsError::ExpectedForall)?;
    if *argument.core_type() != binder_ty {
        return Err(KernelSemanticsError::ForallArgumentTypeMismatch {
            expected: binder_ty,
            actual: argument.core_type().clone(),
        });
    }
    instantiate_scoped_core(argument, &body)
        .map_err(KernelSemanticsError::ScopedInstantiationFailed)
}

pub(crate) fn forall_introduction_budgeted<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    binder_type: CoreType,
    body: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>> {
    require_prop(body).map_err(CountedCoreFailure::OperationFailed)?;
    require_gt_compatible_opt(gt, budget, body)?;
    let Some((actual_ty, _outer)) = body.context().uncons() else {
        return Err(CountedCoreFailure::OperationFailed(
            KernelSemanticsError::BinderContextMismatch(binder_type, body.context().clone()),
        ));
    };
    if !require_same_type_opt(budget, actual_ty, &binder_type)? {
        return Err(CountedCoreFailure::OperationFailed(
            KernelSemanticsError::BinderContextMismatch(binder_type, body.context().clone()),
        ));
    }
    if !matches!(binder_type, CoreType::Set | CoreType::Prop) {
        if let Some(rem) = budget.as_deref_mut() {
            let mut charge = || -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
                *rem = consume_core_structural_work(*rem)?;
                Ok(())
            };
            binder_type.charge_dag_nodes(&mut charge)?;
        }
    }
    charge_step_opt(budget)?;
    close_scoped_forall(body).ok_or_else(|| {
        CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
            "forall introduction".into(),
        ))
    })
}

pub fn forall_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    binder_type: CoreType,
    body: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    unwrap_unbudgeted(forall_introduction_budgeted(
        gt,
        &mut None,
        binder_type,
        body,
    ))
}

pub fn falsum_elimination<G: Clone + Ord>(
    falsum: &ScopedCheckedCore<G>,
    goal: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(falsum, goal)?;
    require_prop(falsum)?;
    require_prop(goal)?;
    if !matches!(falsum.term(), CanonicalTerm::Falsum) {
        return Err(KernelSemanticsError::ExpectedFalsum);
    }
    scoped_with_merged_globals(goal, &[falsum]).map_err(KernelSemanticsError::ConclusionIllTyped)
}

pub fn equality_reflexivity<G: Clone + Ord>(
    term: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    equal_scoped_core(term, term).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("equality reflexivity".into())
    })
}

pub fn equality_congruence_application<G: Clone + Ord>(
    function_eq: &ScopedCheckedCore<G>,
    argument_eq: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(function_eq, argument_eq)?;
    require_prop(function_eq)?;
    require_prop(argument_eq)?;
    let (fn_ty, f_left, f_right) =
        split_scoped_equality(function_eq).ok_or(KernelSemanticsError::ExpectedEquality)?;
    let (arg_ty, a_left, a_right) =
        split_scoped_equality(argument_eq).ok_or(KernelSemanticsError::ExpectedEquality)?;
    let CoreType::Arrow(expected_arg, _) = &fn_ty else {
        return Err(KernelSemanticsError::ExpectedFunctionEquality(fn_ty));
    };
    if **expected_arg != arg_ty {
        return Err(KernelSemanticsError::EqualityOperandTypeMismatch {
            expected: (**expected_arg).clone(),
            actual: arg_ty,
        });
    }
    let left_app = apply_scoped_core(&f_left, &a_left).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed(
            "equality congruence application left".into(),
        )
    })?;
    let right_app = apply_scoped_core(&f_right, &a_right).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed(
            "equality congruence application right".into(),
        )
    })?;
    equal_scoped_core(&left_app, &right_app).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("equality congruence application".into())
    })
}

pub fn equality_congruence_lambda<G: Clone + Ord>(
    binder_type: CoreType,
    body_eq: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_prop(body_eq)?;
    let Some((actual_ty, _)) = body_eq.context().uncons() else {
        return Err(KernelSemanticsError::BinderContextMismatch(
            binder_type,
            body_eq.context().clone(),
        ));
    };
    if *actual_ty != binder_type {
        return Err(KernelSemanticsError::BinderContextMismatch(
            binder_type,
            body_eq.context().clone(),
        ));
    }
    let (_, b_left, b_right) =
        split_scoped_equality(body_eq).ok_or(KernelSemanticsError::ExpectedEquality)?;
    let lam_left = abstract_scoped_core(binder_type.clone(), &b_left).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("equality congruence lambda left".into())
    })?;
    let lam_right = abstract_scoped_core(binder_type, &b_right).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("equality congruence lambda right".into())
    })?;
    equal_scoped_core(&lam_left, &lam_right).ok_or_else(|| {
        KernelSemanticsError::CheckedCompositionFailed("equality congruence lambda".into())
    })
}

pub fn equality_modus_ponens<G: Clone + Ord>(
    equality: &ScopedCheckedCore<G>,
    premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, KernelSemanticsError> {
    require_same_context(equality, premise)?;
    require_prop(equality)?;
    require_prop(premise)?;
    let (op_ty, left, right) =
        split_scoped_equality(equality).ok_or(KernelSemanticsError::ExpectedEquality)?;
    if op_ty != CoreType::Prop {
        return Err(KernelSemanticsError::EqualityOperandTypeMismatch {
            expected: CoreType::Prop,
            actual: op_ty,
        });
    }
    if premise.term() != left.term() {
        return Err(KernelSemanticsError::EqualityPremiseMismatch);
    }
    scoped_with_merged_globals(&right, &[equality, premise])
        .map_err(KernelSemanticsError::ConclusionIllTyped)
}

// ---------------------------------------------------------------------------
// Counted counterparts used by bounded proof search (Obvious / FormationProof)
// ---------------------------------------------------------------------------

fn counted_same_ctx<G>(
    rem: &mut u64,
    l: &ScopedCheckedCore<G>,
    r: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    let (res, after) = counted_core_type_list_identity(*rem, l.context(), r.context());
    *rem = after;
    if res.map_err(|e| e.widen())? {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(
            KernelSemanticsError::ContextMismatch(l.context().clone(), r.context().clone()),
        ))
    }
}

fn counted_prop<G>(
    rem: &mut u64,
    s: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    let (res, after) = counted_core_type_identity(*rem, &CoreType::Prop, s.core_type());
    *rem = after;
    if res.map_err(|e| e.widen())? {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(
            KernelSemanticsError::ExpectedProposition(s.core_type().clone()),
        ))
    }
}

fn counted_same_term<G: Eq>(
    rem: &mut u64,
    l: &CanonicalTerm<G>,
    r: &CanonicalTerm<G>,
    err: KernelSemanticsError,
) -> Result<(), CountedCoreFailure<KernelSemanticsError>> {
    let (res, after) = counted_canonical_identity(*rem, l, r);
    *rem = after;
    if res.map_err(|e| e.widen())? {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(err))
    }
}

pub fn counted_implication_elimination<G: Clone + Ord>(
    available: u64,
    implication: &ScopedCheckedCore<G>,
    premise: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, implication, premise)?;
        counted_prop(&mut rem, implication)?;
        counted_prop(&mut rem, premise)?;
        let (expected_prem, conclusion) = open_scoped_implication(implication).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedImplication),
        )?;
        counted_same_term(
            &mut rem,
            premise.term(),
            expected_prem.term(),
            KernelSemanticsError::ImplicationPremiseMismatch,
        )?;
        let (merged, after_m) =
            counted_scoped_with_merged_globals(rem, &conclusion, &[implication, premise]);
        rem = after_m;
        merged.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    })();
    (res, rem)
}

pub fn counted_implication_introduction<G: Clone + Ord>(
    available: u64,
    premise: &ScopedCheckedCore<G>,
    conclusion: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, premise, conclusion)?;
        counted_prop(&mut rem, premise)?;
        counted_prop(&mut rem, conclusion)?;
        let (r, after) = counted_imply_scoped_core(rem, premise, conclusion);
        rem = after;
        r.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted implication introduction".into(),
            ))
        })
    })();
    (res, rem)
}

pub fn counted_conjunction_introduction<G: Clone + Ord>(
    available: u64,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let (res, rem) = counted_conjoin_exact_scoped_core(available, left, right);
    (
        res.map_err(|e| {
            e.map_error(|ce| match ce {
                felix_core::ScopedConjunctionError::ContextMismatch(a, b) => {
                    KernelSemanticsError::ContextMismatch(a, b)
                }
                felix_core::ScopedConjunctionError::ExpectedProposition(ty) => {
                    KernelSemanticsError::ExpectedProposition(ty)
                }
                felix_core::ScopedConjunctionError::GlobalTypingMismatch { expected, actual } => {
                    KernelSemanticsError::ConclusionIllTyped(
                        CoreCheckError::InconsistentGlobalTyping { expected, actual },
                    )
                }
            })
        }),
        rem,
    )
}

pub fn counted_forall_elimination<G: Clone + Ord>(
    available: u64,
    universal: &ScopedCheckedCore<G>,
    argument: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, universal, argument)?;
        counted_prop(&mut rem, universal)?;
        let (binder_ty, body) = open_scoped_forall(universal).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedForall),
        )?;
        let (same, after) = counted_core_type_identity(rem, &binder_ty, argument.core_type());
        rem = after;
        if !same.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ForallArgumentTypeMismatch {
                    expected: binder_ty,
                    actual: argument.core_type().clone(),
                },
            ));
        }
        let (inst, after_inst) = counted_instantiate_scoped_core(rem, argument, &body);
        rem = after_inst;
        inst.map_err(|e| e.map_error(KernelSemanticsError::ScopedInstantiationFailed))
    })();
    (res, rem)
}

pub fn counted_equality_reflexivity<G: Clone + Ord>(
    available: u64,
    term: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let (res, rem) = counted_equal_scoped_core(available, term, term);
    (
        res.map_err(|e| e.widen()).and_then(|opt| {
            opt.ok_or_else(|| {
                CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                    "counted equality reflexivity".into(),
                ))
            })
        }),
        rem,
    )
}

pub fn counted_equality_modus_ponens<G: Clone + Ord>(
    available: u64,
    equality: &ScopedCheckedCore<G>,
    premise: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, equality, premise)?;
        counted_prop(&mut rem, equality)?;
        counted_prop(&mut rem, premise)?;
        let (op_ty, left, right) = split_scoped_equality(equality).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedEquality),
        )?;
        let (is_prop, after) = counted_core_type_identity(rem, &CoreType::Prop, &op_ty);
        rem = after;
        if !is_prop.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::EqualityOperandTypeMismatch {
                    expected: CoreType::Prop,
                    actual: op_ty,
                },
            ));
        }
        counted_same_term(
            &mut rem,
            premise.term(),
            left.term(),
            KernelSemanticsError::EqualityPremiseMismatch,
        )?;
        let (merged, after_m) =
            counted_scoped_with_merged_globals(rem, &right, &[equality, premise]);
        rem = after_m;
        merged.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    })();
    (res, rem)
}

pub fn counted_truth_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    available: u64,
    context: &CoreContext,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let (res, rem) =
        counted_check_scoped_canonical_core(gt, available, context, &CanonicalTerm::Truth);
    (
        res.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped)),
        rem,
    )
}

pub fn counted_existential_introduction<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    available: u64,
    witness: &ScopedCheckedCore<G>,
    body: &ScopedCheckedCore<G>,
    instantiated: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, witness, instantiated)?;
        counted_prop(&mut rem, body)?;
        counted_prop(&mut rem, instantiated)?;
        let mut opt_rem = Some(&mut rem);
        require_gt_compatible_opt(gt, &mut opt_rem, witness)?;
        require_gt_compatible_opt(gt, &mut opt_rem, body)?;
        require_gt_compatible_opt(gt, &mut opt_rem, instantiated)?;
        let Some((binder_ty, outer)) = body.context().uncons() else {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::BinderContextMismatch(
                    witness.core_type().clone(),
                    body.context().clone(),
                ),
            ));
        };
        let (same_ctx, r1) = counted_core_type_list_identity(rem, witness.context(), &outer);
        rem = r1;
        if !same_ctx.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ContextMismatch(witness.context().clone(), outer),
            ));
        }
        let (same_ty, r2) = counted_core_type_identity(rem, binder_ty, witness.core_type());
        rem = r2;
        if !same_ty.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ExistentialWitnessTypeMismatch {
                    expected: binder_ty.clone(),
                    actual: witness.core_type().clone(),
                },
            ));
        }
        let (exp_res, r3) = counted_instantiate_canonical(rem, witness.term(), body.term());
        rem = r3;
        let expected = exp_res.map_err(|e| e.widen())?;
        counted_same_term(
            &mut rem,
            &expected,
            instantiated.term(),
            KernelSemanticsError::ExistentialPremiseMismatch,
        )?;
        rem = consume_core_structural_work(rem)?;
        let concl = close_scoped_exists(body).ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "existential introduction".into(),
            ))
        })?;
        let (merged, r5) =
            counted_scoped_with_merged_globals(rem, &concl, &[witness, instantiated]);
        rem = r5;
        merged.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    })();
    (res, rem)
}

pub fn counted_existential_elimination<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    available: u64,
    existential: &ScopedCheckedCore<G>,
    result: &ScopedCheckedCore<G>,
    body_implication: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, existential, result)?;
        counted_prop(&mut rem, existential)?;
        counted_prop(&mut rem, result)?;
        counted_prop(&mut rem, body_implication)?;
        let mut opt_rem = Some(&mut rem);
        require_gt_compatible_opt(gt, &mut opt_rem, existential)?;
        require_gt_compatible_opt(gt, &mut opt_rem, result)?;
        require_gt_compatible_opt(gt, &mut opt_rem, body_implication)?;
        let (binder_ty, body) = open_scoped_exists(existential).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedExists),
        )?;
        let expected_ctx = existential.context().push(binder_ty);
        let (same_ctx, r1) =
            counted_core_type_list_identity(rem, &expected_ctx, body_implication.context());
        rem = r1;
        if !same_ctx.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ContextMismatch(
                    expected_ctx,
                    body_implication.context().clone(),
                ),
            ));
        }
        let (prem, concl) = open_scoped_implication(body_implication).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedImplication),
        )?;
        counted_same_term(
            &mut rem,
            prem.term(),
            body.term(),
            KernelSemanticsError::ExistentialPremiseMismatch,
        )?;
        let (shifted_res, r2) = counted_shift_canonical(rem, 1, 0, result.term());
        rem = r2;
        let shifted = shifted_res.map_err(|e| e.widen())?;
        counted_same_term(
            &mut rem,
            concl.term(),
            &shifted,
            KernelSemanticsError::ExistentialResultMismatch,
        )?;
        rem = consume_core_structural_work(rem)?;
        let (merged, r4) =
            counted_scoped_with_merged_globals(rem, result, &[existential, body_implication]);
        rem = r4;
        merged.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    })();
    (res, rem)
}

pub fn counted_falsum_elimination<G: Clone + Ord>(
    available: u64,
    falsum: &ScopedCheckedCore<G>,
    goal: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, falsum, goal)?;
        counted_prop(&mut rem, falsum)?;
        counted_prop(&mut rem, goal)?;
        if !matches!(falsum.term(), CanonicalTerm::Falsum) {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ExpectedFalsum,
            ));
        }
        let (merged, r1) = counted_scoped_with_merged_globals(rem, goal, &[falsum]);
        rem = r1;
        merged.map_err(|e| e.map_error(KernelSemanticsError::ConclusionIllTyped))
    })();
    (res, rem)
}

pub fn counted_equality_congruence_application<G: Clone + Ord>(
    available: u64,
    function_eq: &ScopedCheckedCore<G>,
    argument_eq: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_same_ctx(&mut rem, function_eq, argument_eq)?;
        counted_prop(&mut rem, function_eq)?;
        counted_prop(&mut rem, argument_eq)?;
        let (fn_ty, f_left, f_right) = split_scoped_equality(function_eq).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedEquality),
        )?;
        let (arg_ty, a_left, a_right) = split_scoped_equality(argument_eq).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedEquality),
        )?;
        let CoreType::Arrow(expected_arg, _) = &fn_ty else {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::ExpectedFunctionEquality(fn_ty),
            ));
        };
        let (same_ty, r1) = counted_core_type_identity(rem, expected_arg, &arg_ty);
        rem = r1;
        if !same_ty.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::EqualityOperandTypeMismatch {
                    expected: (**expected_arg).clone(),
                    actual: arg_ty,
                },
            ));
        }
        let (left_res, r2) = counted_apply_scoped_core(rem, &f_left, &a_left);
        rem = r2;
        let left_app = left_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence application left".into(),
            ))
        })?;
        let (right_res, r3) = counted_apply_scoped_core(rem, &f_right, &a_right);
        rem = r3;
        let right_app = right_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence application right".into(),
            ))
        })?;
        let (eq_res, r4) = counted_equal_scoped_core(rem, &left_app, &right_app);
        rem = r4;
        eq_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence application".into(),
            ))
        })
    })();
    (res, rem)
}

pub fn counted_equality_congruence_lambda<G: Clone + Ord>(
    available: u64,
    binder_type: CoreType,
    body_eq: &ScopedCheckedCore<G>,
) -> (
    Result<ScopedCheckedCore<G>, CountedCoreFailure<KernelSemanticsError>>,
    u64,
) {
    let mut rem = available;
    let res = (|| {
        counted_prop(&mut rem, body_eq)?;
        let Some((actual_ty, _)) = body_eq.context().uncons() else {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::BinderContextMismatch(binder_type, body_eq.context().clone()),
            ));
        };
        let (same_ty, r1) = counted_core_type_identity(rem, actual_ty, &binder_type);
        rem = r1;
        if !same_ty.map_err(|e| e.widen())? {
            return Err(CountedCoreFailure::OperationFailed(
                KernelSemanticsError::BinderContextMismatch(binder_type, body_eq.context().clone()),
            ));
        }
        let (_, b_left, b_right) = split_scoped_equality(body_eq).ok_or(
            CountedCoreFailure::OperationFailed(KernelSemanticsError::ExpectedEquality),
        )?;
        let (left_res, r2) = counted_abstract_scoped_core(rem, binder_type.clone(), &b_left);
        rem = r2;
        let lam_left = left_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence lambda left".into(),
            ))
        })?;
        let (right_res, r3) = counted_abstract_scoped_core(rem, binder_type, &b_right);
        rem = r3;
        let lam_right = right_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence lambda right".into(),
            ))
        })?;
        let (eq_res, r4) = counted_equal_scoped_core(rem, &lam_left, &lam_right);
        rem = r4;
        eq_res.map_err(|e| e.widen())?.ok_or_else(|| {
            CountedCoreFailure::OperationFailed(KernelSemanticsError::CheckedCompositionFailed(
                "counted equality congruence lambda".into(),
            ))
        })
    })();
    (res, rem)
}
