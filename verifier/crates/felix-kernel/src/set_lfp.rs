//! The four checked guarded rules for the bounded set-valued least fixed point
//! (`Felix.Checking.Kernel.SetLfp`).

use felix_core::{
    check_scoped_canonical_core, check_scoped_canonical_core_with_budget,
    consume_core_structural_work, counted_scoped_compatible_with_global_typing,
    counted_scoped_core_identity, counted_scoped_with_merged_globals, counted_shift_canonical,
    scoped_compatible_with_global_typing, scoped_with_merged_globals, weaken_scoped_core,
    CanonicalTerm, CheckedFoundation, CoreCheckError, CoreContext, CoreIntrinsicTag, CoreType,
    CountedCoreFailure, GlobalTyping, KernelRuleSignature, KernelRuleTag, ScopedCheckedCore,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SetLfpRuleError {
    SignatureMismatch {
        tag: KernelRuleTag,
        expected: KernelRuleSignature,
        actual: KernelRuleSignature,
    },
    ContextMismatch {
        tag: KernelRuleTag,
        expected: CoreContext,
        actual: CoreContext,
    },
    ArgumentTypeMismatch {
        tag: KernelRuleTag,
        index: usize,
        expected: CoreType,
        actual: CoreType,
    },
    PremiseIsNotProposition {
        tag: KernelRuleTag,
        index: usize,
        actual: CoreType,
    },
    PremiseMismatch {
        tag: KernelRuleTag,
        index: usize,
    },
    ConstructionIllTyped(KernelRuleTag, CoreCheckError),
}

fn require_context_opt<G>(
    tag: KernelRuleTag,
    budget: &mut Option<&mut u64>,
    expected: &ScopedCheckedCore<G>,
    actual: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
    let same = if let Some(rem) = budget.as_deref_mut() {
        let mut charge = || -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
            *rem = consume_core_structural_work(*rem)?;
            Ok(())
        };
        expected
            .context()
            .counted_eq_with(actual.context(), &mut charge)?
    } else {
        expected.context() == actual.context()
    };
    if same {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(
            SetLfpRuleError::ContextMismatch {
                tag,
                expected: expected.context().clone(),
                actual: actual.context().clone(),
            },
        ))
    }
}

fn require_type_eq_opt(
    budget: &mut Option<&mut u64>,
    left: &CoreType,
    right: &CoreType,
) -> Result<bool, CountedCoreFailure<SetLfpRuleError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let mut charge = || -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
            *rem = consume_core_structural_work(*rem)?;
            Ok(())
        };
        left.counted_eq_with(right, &mut charge)
    } else {
        Ok(left == right)
    }
}

fn require_gt_for<G: Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    scoped: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = counted_scoped_compatible_with_global_typing(*rem, gt, scoped);
        *rem = after;
        res.map_err(|e| e.map_error(|ce| SetLfpRuleError::ConstructionIllTyped(tag, ce)))
    } else {
        scoped_compatible_with_global_typing(gt, scoped).map_err(|ce| {
            CountedCoreFailure::OperationFailed(SetLfpRuleError::ConstructionIllTyped(tag, ce))
        })
    }
}

fn merge_lfp_globals_opt<G: Clone + Ord>(
    tag: KernelRuleTag,
    budget: &mut Option<&mut u64>,
    concl: &ScopedCheckedCore<G>,
    extra: &[&ScopedCheckedCore<G>],
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = counted_scoped_with_merged_globals(*rem, concl, extra);
        *rem = after;
        res.map_err(|e| e.map_error(|ce| SetLfpRuleError::ConstructionIllTyped(tag, ce)))
    } else {
        scoped_with_merged_globals(concl, extra).map_err(|ce| {
            CountedCoreFailure::OperationFailed(SetLfpRuleError::ConstructionIllTyped(tag, ce))
        })
    }
}

fn require_premise_eq<G: Ord>(
    tag: KernelRuleTag,
    index: usize,
    budget: &mut Option<&mut u64>,
    actual: &ScopedCheckedCore<G>,
    expected: &ScopedCheckedCore<G>,
) -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
    let same = if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = counted_scoped_core_identity(*rem, actual, expected);
        *rem = after;
        res.map_err(|e| e.widen())?
    } else {
        actual == expected
    };
    if same {
        Ok(())
    } else {
        Err(CountedCoreFailure::OperationFailed(
            SetLfpRuleError::PremiseMismatch { tag, index },
        ))
    }
}

fn validate_application<G: Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    tag: KernelRuleTag,
    arguments: &[&ScopedCheckedCore<G>],
    premises: &[&ScopedCheckedCore<G>],
) -> Result<(), CountedCoreFailure<SetLfpRuleError>> {
    let expected = tag.expected_signature();
    let actual = foundation.rule_signature(tag);
    if *actual != expected {
        return Err(CountedCoreFailure::OperationFailed(
            SetLfpRuleError::SignatureMismatch {
                tag,
                expected,
                actual: actual.clone(),
            },
        ));
    }
    if let Some((first, rest)) = arguments.split_first() {
        for arg in rest {
            require_context_opt(tag, budget, first, arg)?;
        }
        for prem in premises {
            require_context_opt(tag, budget, first, prem)?;
        }
    }
    for (index, (arg, exp_ty)) in arguments
        .iter()
        .zip(expected.parameter_types.iter())
        .enumerate()
    {
        if !require_type_eq_opt(budget, arg.core_type(), exp_ty)? {
            return Err(CountedCoreFailure::OperationFailed(
                SetLfpRuleError::ArgumentTypeMismatch {
                    tag,
                    index,
                    expected: exp_ty.clone(),
                    actual: arg.core_type().clone(),
                },
            ));
        }
        require_gt_for(tag, gt, budget, arg)?;
    }
    for (index, prem) in premises.iter().enumerate() {
        if *prem.core_type() != CoreType::Prop {
            return Err(CountedCoreFailure::OperationFailed(
                SetLfpRuleError::PremiseIsNotProposition {
                    tag,
                    index,
                    actual: prem.core_type().clone(),
                },
            ));
        }
        require_gt_for(tag, gt, budget, prem)?;
    }
    Ok(())
}

fn unwrap_unbudgeted<T>(
    res: Result<T, CountedCoreFailure<SetLfpRuleError>>,
) -> Result<T, SetLfpRuleError> {
    match res {
        Ok(v) => Ok(v),
        Err(CountedCoreFailure::OperationFailed(e)) => Err(e),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            unreachable!("unbudgeted set_lfp cannot exhaust structural work")
        }
    }
}

fn checked_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (res, after) = check_scoped_canonical_core_with_budget(gt, *rem, context, term);
        *rem = after;
        res.map_err(|e| e.map_error(|ce| SetLfpRuleError::ConstructionIllTyped(tag, ce)))
    } else {
        check_scoped_canonical_core(gt, context, term).map_err(|e| {
            CountedCoreFailure::OperationFailed(SetLfpRuleError::ConstructionIllTyped(tag, e))
        })
    }
}

fn weaken_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    binder_type: CoreType,
    scoped: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    if let Some(rem) = budget.as_deref_mut() {
        let (shifted_res, after_shift) = counted_shift_canonical(*rem, 1, 0, scoped.term());
        *rem = after_shift;
        let shifted = shifted_res.map_err(|e| e.widen())?;
        let weakened_ctx = scoped.context().push(binder_type);
        let (res, after_check) =
            check_scoped_canonical_core_with_budget(gt, *rem, &weakened_ctx, &shifted);
        *rem = after_check;
        res.map_err(|e| e.map_error(|ce| SetLfpRuleError::ConstructionIllTyped(tag, ce)))
    } else {
        weaken_scoped_core(gt, binder_type, scoped).map_err(|e| {
            CountedCoreFailure::OperationFailed(SetLfpRuleError::ConstructionIllTyped(tag, e))
        })
    }
}

fn apply_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    function: &ScopedCheckedCore<G>,
    argument: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    require_context_opt(tag, budget, function, argument)?;
    checked_for(
        tag,
        gt,
        budget,
        function.context(),
        &CanonicalTerm::app(function.term().clone(), argument.term().clone()),
    )
}

fn set_lfp_term_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    require_context_opt(tag, budget, domain, operator)?;
    checked_for(
        tag,
        gt,
        budget,
        domain.context(),
        &CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::ISetLfp),
                domain.term().clone(),
            ),
            operator.term().clone(),
        ),
    )
}

fn member_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    element: &ScopedCheckedCore<G>,
    set: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    require_context_opt(tag, budget, element, set)?;
    checked_for(
        tag,
        gt,
        budget,
        element.context(),
        &CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                element.term().clone(),
            ),
            set.term().clone(),
        ),
    )
}

fn subset_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    require_context_opt(tag, budget, left, right)?;
    let left_w = weaken_for(tag, gt, budget, CoreType::Set, left)?;
    let right_w = weaken_for(tag, gt, budget, CoreType::Set, right)?;
    let elem = checked_for(
        tag,
        gt,
        budget,
        &left.context().push(CoreType::Set),
        &CanonicalTerm::Bound(0),
    )?;
    let in_l = member_for(tag, gt, budget, &elem, &left_w)?;
    let in_r = member_for(tag, gt, budget, &elem, &right_w)?;
    checked_for(
        tag,
        gt,
        budget,
        left.context(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(in_l.term().clone(), in_r.term().clone()),
        ),
    )
}

fn close_forall_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    binder_type: CoreType,
    body: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    if let Some((actual, outer)) = body.context().uncons() {
        if require_type_eq_opt(budget, actual, &binder_type)? {
            return checked_for(
                tag,
                gt,
                budget,
                &outer,
                &CanonicalTerm::forall(binder_type, body.term().clone()),
            );
        }
    }
    let expected = body
        .context()
        .drop_prefix(1)
        .unwrap_or_else(CoreContext::empty)
        .push(binder_type);
    Err(CountedCoreFailure::OperationFailed(
        SetLfpRuleError::ContextMismatch {
            tag,
            expected,
            actual: body.context().clone(),
        },
    ))
}

fn bounded_mono_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    require_context_opt(tag, budget, domain, operator)?;
    let op_dom = apply_for(tag, gt, budget, operator, domain)?;
    let bounded = subset_for(tag, gt, budget, &op_dom, domain)?;

    let dom_x = weaken_for(tag, gt, budget, CoreType::Set, domain)?;
    let op_x = weaken_for(tag, gt, budget, CoreType::Set, operator)?;
    let dom_xy = weaken_for(tag, gt, budget, CoreType::Set, &dom_x)?;
    let op_xy = weaken_for(tag, gt, budget, CoreType::Set, &op_x)?;
    let xy_ctx = domain.context().push(CoreType::Set).push(CoreType::Set);
    let x = checked_for(tag, gt, budget, &xy_ctx, &CanonicalTerm::Bound(1))?;
    let y = checked_for(tag, gt, budget, &xy_ctx, &CanonicalTerm::Bound(0))?;
    let x_sub_y = subset_for(tag, gt, budget, &x, &y)?;
    let y_sub_dom = subset_for(tag, gt, budget, &y, &dom_xy)?;
    let antecedent = checked_for(
        tag,
        gt,
        budget,
        &xy_ctx,
        &CanonicalTerm::and(x_sub_y.term().clone(), y_sub_dom.term().clone()),
    )?;
    let op_x_val = apply_for(tag, gt, budget, &op_xy, &x)?;
    let op_y_val = apply_for(tag, gt, budget, &op_xy, &y)?;
    let img_sub = subset_for(tag, gt, budget, &op_x_val, &op_y_val)?;
    let mono_body = checked_for(
        tag,
        gt,
        budget,
        &xy_ctx,
        &CanonicalTerm::imp(antecedent.term().clone(), img_sub.term().clone()),
    )?;
    let quant_y = close_forall_for(tag, gt, budget, CoreType::Set, &mono_body)?;
    let quant_xy = close_forall_for(tag, gt, budget, CoreType::Set, &quant_y)?;
    checked_for(
        tag,
        gt,
        budget,
        domain.context(),
        &CanonicalTerm::and(bounded.term().clone(), quant_xy.term().clone()),
    )
}

fn induction_closure_for<G: Clone + Ord>(
    tag: KernelRuleTag,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    fixed_point: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    predicate: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    let fp_w = weaken_for(tag, gt, budget, CoreType::Set, fixed_point)?;
    let op_w = weaken_for(tag, gt, budget, CoreType::Set, operator)?;
    let pred_w = weaken_for(tag, gt, budget, CoreType::Set, predicate)?;
    let elem = checked_for(
        tag,
        gt,
        budget,
        &fixed_point.context().push(CoreType::Set),
        &CanonicalTerm::Bound(0),
    )?;
    let separated = checked_for(
        tag,
        gt,
        budget,
        fp_w.context(),
        &CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                fp_w.term().clone(),
            ),
            pred_w.term().clone(),
        ),
    )?;
    let unfolded = apply_for(tag, gt, budget, &op_w, &separated)?;
    let mem_unfolded = member_for(tag, gt, budget, &elem, &unfolded)?;
    let pred_elem = apply_for(tag, gt, budget, &pred_w, &elem)?;
    let body = checked_for(
        tag,
        gt,
        budget,
        fp_w.context(),
        &CanonicalTerm::imp(mem_unfolded.term().clone(), pred_elem.term().clone()),
    )?;
    close_forall_for(tag, gt, budget, CoreType::Set, &body)
}

pub fn set_lfp_term<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted((|| {
        require_gt_for(KernelRuleTag::SetLfpBound, gt, &mut None, domain)?;
        require_gt_for(KernelRuleTag::SetLfpBound, gt, &mut None, operator)?;
        let out = set_lfp_term_for(KernelRuleTag::SetLfpBound, gt, &mut None, domain, operator)?;
        merge_lfp_globals_opt(
            KernelRuleTag::SetLfpBound,
            &mut None,
            &out,
            &[domain, operator],
        )
    })())
}

pub fn member_proposition<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    element: &ScopedCheckedCore<G>,
    set: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted((|| {
        require_gt_for(KernelRuleTag::SetLfpInduct, gt, &mut None, element)?;
        require_gt_for(KernelRuleTag::SetLfpInduct, gt, &mut None, set)?;
        let out = member_for(KernelRuleTag::SetLfpInduct, gt, &mut None, element, set)?;
        merge_lfp_globals_opt(
            KernelRuleTag::SetLfpInduct,
            &mut None,
            &out,
            &[element, set],
        )
    })())
}

pub fn subset_proposition<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    left: &ScopedCheckedCore<G>,
    right: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted((|| {
        require_gt_for(KernelRuleTag::SetLfpBound, gt, &mut None, left)?;
        require_gt_for(KernelRuleTag::SetLfpBound, gt, &mut None, right)?;
        let out = subset_for(KernelRuleTag::SetLfpBound, gt, &mut None, left, right)?;
        merge_lfp_globals_opt(KernelRuleTag::SetLfpBound, &mut None, &out, &[left, right])
    })())
}

pub fn bounded_mono_proposition<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted((|| {
        require_gt_for(KernelRuleTag::SetLfpFixed, gt, &mut None, domain)?;
        require_gt_for(KernelRuleTag::SetLfpFixed, gt, &mut None, operator)?;
        let out = bounded_mono_for(KernelRuleTag::SetLfpFixed, gt, &mut None, domain, operator)?;
        merge_lfp_globals_opt(
            KernelRuleTag::SetLfpFixed,
            &mut None,
            &out,
            &[domain, operator],
        )
    })())
}

pub fn induction_closure_proposition<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    predicate: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted((|| {
        require_gt_for(KernelRuleTag::SetLfpInduct, gt, &mut None, domain)?;
        require_gt_for(KernelRuleTag::SetLfpInduct, gt, &mut None, operator)?;
        require_gt_for(KernelRuleTag::SetLfpInduct, gt, &mut None, predicate)?;
        let fp = set_lfp_term_for(KernelRuleTag::SetLfpInduct, gt, &mut None, domain, operator)?;
        let out = induction_closure_for(
            KernelRuleTag::SetLfpInduct,
            gt,
            &mut None,
            &fp,
            operator,
            predicate,
        )?;
        merge_lfp_globals_opt(
            KernelRuleTag::SetLfpInduct,
            &mut None,
            &out,
            &[domain, operator, predicate],
        )
    })())
}

pub(crate) fn set_lfp_bound_budgeted<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    validate_application(
        foundation,
        gt,
        budget,
        KernelRuleTag::SetLfpBound,
        &[domain, operator],
        &[],
    )?;
    let fp = set_lfp_term_for(KernelRuleTag::SetLfpBound, gt, budget, domain, operator)?;
    let concl = subset_for(KernelRuleTag::SetLfpBound, gt, budget, &fp, domain)?;
    merge_lfp_globals_opt(
        KernelRuleTag::SetLfpBound,
        budget,
        &concl,
        &[domain, operator],
    )
}

pub fn set_lfp_bound<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted(set_lfp_bound_budgeted(
        foundation, gt, &mut None, domain, operator,
    ))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn set_lfp_least_budgeted<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    candidate: &ScopedCheckedCore<G>,
    closed_premise: &ScopedCheckedCore<G>,
    bounded_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    validate_application(
        foundation,
        gt,
        budget,
        KernelRuleTag::SetLfpLeast,
        &[domain, operator, candidate],
        &[closed_premise, bounded_premise],
    )?;
    let op_cand = apply_for(KernelRuleTag::SetLfpLeast, gt, budget, operator, candidate)?;
    let exp_closed = subset_for(KernelRuleTag::SetLfpLeast, gt, budget, &op_cand, candidate)?;
    let exp_bounded = subset_for(KernelRuleTag::SetLfpLeast, gt, budget, candidate, domain)?;
    require_premise_eq(
        KernelRuleTag::SetLfpLeast,
        0,
        budget,
        closed_premise,
        &exp_closed,
    )?;
    require_premise_eq(
        KernelRuleTag::SetLfpLeast,
        1,
        budget,
        bounded_premise,
        &exp_bounded,
    )?;
    let fp = set_lfp_term_for(KernelRuleTag::SetLfpLeast, gt, budget, domain, operator)?;
    let concl = subset_for(KernelRuleTag::SetLfpLeast, gt, budget, &fp, candidate)?;
    merge_lfp_globals_opt(
        KernelRuleTag::SetLfpLeast,
        budget,
        &concl,
        &[domain, operator, candidate, closed_premise, bounded_premise],
    )
}

pub fn set_lfp_least<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    candidate: &ScopedCheckedCore<G>,
    closed_premise: &ScopedCheckedCore<G>,
    bounded_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted(set_lfp_least_budgeted(
        foundation,
        gt,
        &mut None,
        domain,
        operator,
        candidate,
        closed_premise,
        bounded_premise,
    ))
}

pub(crate) fn set_lfp_fixed_budgeted<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    monotone_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    validate_application(
        foundation,
        gt,
        budget,
        KernelRuleTag::SetLfpFixed,
        &[domain, operator],
        &[monotone_premise],
    )?;
    let exp_mono = bounded_mono_for(KernelRuleTag::SetLfpFixed, gt, budget, domain, operator)?;
    require_premise_eq(
        KernelRuleTag::SetLfpFixed,
        0,
        budget,
        monotone_premise,
        &exp_mono,
    )?;
    let fp = set_lfp_term_for(KernelRuleTag::SetLfpFixed, gt, budget, domain, operator)?;
    let unfolded = apply_for(KernelRuleTag::SetLfpFixed, gt, budget, operator, &fp)?;
    let concl = checked_for(
        KernelRuleTag::SetLfpFixed,
        gt,
        budget,
        domain.context(),
        &CanonicalTerm::eq_term(CoreType::Set, fp.term().clone(), unfolded.term().clone()),
    )?;
    merge_lfp_globals_opt(
        KernelRuleTag::SetLfpFixed,
        budget,
        &concl,
        &[domain, operator, monotone_premise],
    )
}

pub fn set_lfp_fixed<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    monotone_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted(set_lfp_fixed_budgeted(
        foundation,
        gt,
        &mut None,
        domain,
        operator,
        monotone_premise,
    ))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn set_lfp_induct_budgeted<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    budget: &mut Option<&mut u64>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    predicate: &ScopedCheckedCore<G>,
    element: &ScopedCheckedCore<G>,
    monotone_premise: &ScopedCheckedCore<G>,
    member_premise: &ScopedCheckedCore<G>,
    closure_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, CountedCoreFailure<SetLfpRuleError>> {
    validate_application(
        foundation,
        gt,
        budget,
        KernelRuleTag::SetLfpInduct,
        &[domain, operator, predicate, element],
        &[monotone_premise, member_premise, closure_premise],
    )?;
    let exp_mono = bounded_mono_for(KernelRuleTag::SetLfpInduct, gt, budget, domain, operator)?;
    require_premise_eq(
        KernelRuleTag::SetLfpInduct,
        0,
        budget,
        monotone_premise,
        &exp_mono,
    )?;
    let fp = set_lfp_term_for(KernelRuleTag::SetLfpInduct, gt, budget, domain, operator)?;
    let exp_mem = member_for(KernelRuleTag::SetLfpInduct, gt, budget, element, &fp)?;
    require_premise_eq(
        KernelRuleTag::SetLfpInduct,
        1,
        budget,
        member_premise,
        &exp_mem,
    )?;
    let exp_closure = induction_closure_for(
        KernelRuleTag::SetLfpInduct,
        gt,
        budget,
        &fp,
        operator,
        predicate,
    )?;
    require_premise_eq(
        KernelRuleTag::SetLfpInduct,
        2,
        budget,
        closure_premise,
        &exp_closure,
    )?;
    let concl = apply_for(KernelRuleTag::SetLfpInduct, gt, budget, predicate, element)?;
    merge_lfp_globals_opt(
        KernelRuleTag::SetLfpInduct,
        budget,
        &concl,
        &[
            domain,
            operator,
            predicate,
            element,
            monotone_premise,
            member_premise,
            closure_premise,
        ],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn set_lfp_induct<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    domain: &ScopedCheckedCore<G>,
    operator: &ScopedCheckedCore<G>,
    predicate: &ScopedCheckedCore<G>,
    element: &ScopedCheckedCore<G>,
    monotone_premise: &ScopedCheckedCore<G>,
    member_premise: &ScopedCheckedCore<G>,
    closure_premise: &ScopedCheckedCore<G>,
) -> Result<ScopedCheckedCore<G>, SetLfpRuleError> {
    unwrap_unbudgeted(set_lfp_induct_budgeted(
        foundation,
        gt,
        &mut None,
        domain,
        operator,
        predicate,
        element,
        monotone_premise,
        member_premise,
        closure_premise,
    ))
}
