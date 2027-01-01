//! Metered conversion operations against a caller-owned aggregate `ConversionPool`
//! (`Felix.Checking.Obvious.Conversion`), strictly reusing sealed `felix-kernel` primitives
//! with zero TCB expansion.

use felix_core::{CanonicalTerm, GlobalTyping, ScopedCheckedCore};
use felix_kernel::{
    conversion_proof_from_witness, convertible_checked, residualize_head_checked,
    witness_conversion_checked, BuiltProof, ConversionCost, ConversionDecision, ConversionFailure,
    ConversionLimit, ConversionPool, ConversionRecoveryTyping, ConversionReport,
    ConversionWitnessResult, ProofContext, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};

use crate::identity::GlobalId;
use crate::notion::contains_lambda;

use super::{ObviousError, ObviousLimit};

/// Exact Haskell `preparatoryConversionLimit = 512` slice (`Obvious/Conversion.hs`).
pub const PREPARATORY_CONVERSION_LIMIT: ConversionLimit = ConversionLimit::new(512);

/// Identifies whether conversion exhaustion belonged to the per-operation cap (`2,000,000`)
/// or the aggregate request conversion pool (`100,000,000`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ConversionLimitOwner {
    OperationOwner,
    PoolOwner,
}

/// Accounting invariant violation if a conversion report charged more than the remaining pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConversionAccountingError {
    pub cost: ConversionCost,
    pub pool: ConversionPool,
}

/// Outcome of running a conversion under the small `512`-unit preparatory slice.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparationResult<E, T> {
    Finished(Result<T, E>),
    NeedsMoreEffort(ConversionLimit),
}

/// Execute one kernel conversion operation under `min(pool, PRODUCTION_CONVERSION_OPERATION_LIMIT)`,
/// debiting its exact cost from `pool` (failed attempts retain their spent work).
pub fn run_obvious_conversion<T>(
    pool: ConversionPool,
    operation: impl FnOnce(ConversionLimit) -> ConversionReport<T>,
) -> Result<
    (
        ConversionLimitOwner,
        ConversionPool,
        Result<T, ConversionFailure>,
    ),
    ConversionAccountingError,
> {
    let limit = pool.cap_limit(PRODUCTION_CONVERSION_OPERATION_LIMIT);
    let owner = if pool.amount() <= PRODUCTION_CONVERSION_OPERATION_LIMIT.amount() {
        ConversionLimitOwner::PoolOwner
    } else {
        ConversionLimitOwner::OperationOwner
    };
    let report = operation(limit);
    let cost = report.cost();
    let remaining = pool
        .debit(cost)
        .ok_or(ConversionAccountingError { cost, pool })?;
    Ok((owner, remaining, report.into_result()))
}

/// Execute one preparatory conversion operation capped by `preparation` (typically `512`),
/// returning `NeedsMoreEffort(offered)` when only the preparatory slice ran out while the
/// caller's real pool still permits a larger retry (`Obvious/Conversion.hs:69-86`).
pub fn run_preparatory_conversion<T>(
    preparation: ConversionLimit,
    pool: ConversionPool,
    operation: impl FnOnce(ConversionLimit) -> ConversionReport<T>,
) -> Result<
    (
        ConversionLimitOwner,
        ConversionPool,
        PreparationResult<ConversionFailure, T>,
    ),
    ConversionAccountingError,
> {
    let full = pool.cap_limit(PRODUCTION_CONVERSION_OPERATION_LIMIT);
    let offered = ConversionLimit::new(preparation.amount().min(full.amount()));
    let owner = if pool.amount() <= PRODUCTION_CONVERSION_OPERATION_LIMIT.amount() {
        ConversionLimitOwner::PoolOwner
    } else {
        ConversionLimitOwner::OperationOwner
    };
    let report = operation(offered);
    let cost = report.cost();
    let remaining = pool
        .debit(cost)
        .ok_or(ConversionAccountingError { cost, pool })?;
    let outcome = match report.into_result() {
        Err(ConversionFailure::LimitExhausted(_)) if offered.amount() < full.amount() => {
            PreparationResult::NeedsMoreEffort(offered)
        }
        other => PreparationResult::Finished(other),
    };
    Ok((owner, remaining, outcome))
}

/// Map a `ConversionLimitOwner` to the structured `ObviousLimit` error variant.
#[inline]
pub fn limit_error_for_owner(owner: ConversionLimitOwner) -> ObviousError {
    match owner {
        ConversionLimitOwner::OperationOwner => {
            ObviousError::ResourceExhausted(ObviousLimit::ConversionOperationLimit)
        }
        ConversionLimitOwner::PoolOwner => {
            ObviousError::ResourceExhausted(ObviousLimit::ConversionPoolLimit)
        }
    }
}

/// Read the head and arity without building or reversing an argument vector.
#[inline]
fn head_and_arity(mut term: &CanonicalTerm<GlobalId>) -> (&CanonicalTerm<GlobalId>, usize) {
    let mut arity = 0;
    while let CanonicalTerm::App(f, _) = term {
        arity += 1;
        term = f;
    }
    (term, arity)
}

/// Is the outermost spine headed by an applied lambda?
#[inline]
pub fn needs_head_reduction(term: &CanonicalTerm<GlobalId>) -> bool {
    let (head, arity) = head_and_arity(term);
    arity != 0 && matches!(head, CanonicalTerm::Lam(_, _))
}

/// Residualize the head beta-redex of `term` if present, charging `pool`.
/// Returns `Ok(Some(reduced))` only when `reduced != *term`.
pub fn try_residualize_head(
    gt: &GlobalTyping<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    term: &ScopedCheckedCore<GlobalId>,
) -> Result<Option<ScopedCheckedCore<GlobalId>>, ObviousError> {
    if !needs_head_reduction(term.term()) {
        return Ok(None);
    }
    if pool.amount() == 0 {
        return Err(ObviousError::ResourceExhausted(
            ObviousLimit::ConversionPoolLimit,
        ));
    }
    let before = pool.amount();
    let typing = ConversionRecoveryTyping {
        operation_typing: gt.clone(),
        destination_typing: gt.clone(),
    };
    let (owner, next_pool, res) = run_obvious_conversion(*pool, |limit| {
        residualize_head_checked(&typing, limit, term)
    })
    .map_err(|_| ObviousError::ConversionAccountingInvariant)?;
    *conv_spent = conv_spent.saturating_add(before - next_pool.amount());
    *pool = next_pool;
    match res {
        Ok(residual) if residual != *term => Ok(Some(residual)),
        Ok(_) => Ok(None),
        Err(ConversionFailure::LimitExhausted(_)) => {
            if pool.amount() == 0 || owner == ConversionLimitOwner::OperationOwner {
                Err(limit_error_for_owner(owner))
            } else {
                Ok(None)
            }
        }
        Err(_) => Ok(None),
    }
}

/// Fast syntactic rejection when two terms cannot possibly be beta-eta convertible under
/// `felix-kernel` (which performs pure beta-eta conversion with NO delta-unfolding of globals):
/// if neither term is a `Lam` or head beta-redex, differing outer constructors or differing
/// rigid application-spine heads (`Global`/`Bound`/`Intrinsic`/`LogicalSelect`/`OpaqueInteger`)
/// immediately rule out convertibility at zero conversion-pool cost.
fn heads_incompatible_for_beta_eta(
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
) -> bool {
    let (ah, na) = head_and_arity(a);
    if matches!(ah, CanonicalTerm::Lam(_, _)) {
        return false;
    }
    let (bh, nb) = head_and_arity(b);
    if matches!(bh, CanonicalTerm::Lam(_, _)) {
        return false;
    }
    if na != 0 && nb != 0 {
        na != nb || ah != bh
    } else {
        std::mem::discriminant(a) != std::mem::discriminant(b)
    }
}

/// Check beta-eta convertibility between `a` and `b`, charging `pool`.
/// Short-circuits when equal, head-incompatible, or when neither term contains a `Lam`.
pub fn is_convertible_checked(
    gt: &GlobalTyping<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    a: &ScopedCheckedCore<GlobalId>,
    b: &ScopedCheckedCore<GlobalId>,
) -> Result<bool, ObviousError> {
    if a == b {
        return Ok(true);
    }
    if a.context() != b.context() || a.core_type() != b.core_type() {
        return Ok(false);
    }
    if heads_incompatible_for_beta_eta(a.term(), b.term()) {
        return Ok(false);
    }
    if !contains_lambda(a.term()) && !contains_lambda(b.term()) {
        return Ok(false);
    }
    if pool.amount() == 0 {
        return Err(ObviousError::ResourceExhausted(
            ObviousLimit::ConversionPoolLimit,
        ));
    }
    let before = pool.amount();
    let (owner, next_pool, res) =
        run_obvious_conversion(*pool, |limit| convertible_checked(gt, limit, a, b))
            .map_err(|_| ObviousError::ConversionAccountingInvariant)?;
    *conv_spent = conv_spent.saturating_add(before - next_pool.amount());
    *pool = next_pool;
    match res {
        Ok(ConversionDecision::Convertible) => Ok(true),
        Ok(ConversionDecision::NotConvertible) => Ok(false),
        Err(ConversionFailure::LimitExhausted(_)) => Err(limit_error_for_owner(owner)),
        Err(_) => Ok(false),
    }
}

/// Convert `proof` to `target` via a single counted `witness_conversion_checked` pass
/// followed by `conversion_proof_from_witness` (so conversion executes only once).
pub fn try_convert_proof(
    ctx: &ProofContext<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    proof: BuiltProof<GlobalId>,
    target: &ScopedCheckedCore<GlobalId>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if proof.statement() == target {
        return Ok(Some(proof));
    }
    if proof.statement().context() != target.context()
        || proof.statement().core_type() != target.core_type()
    {
        return Ok(None);
    }
    if heads_incompatible_for_beta_eta(proof.statement().term(), target.term()) {
        return Ok(None);
    }
    if !contains_lambda(proof.statement().term()) && !contains_lambda(target.term()) {
        return Ok(None);
    }
    if pool.amount() == 0 {
        return Err(ObviousError::ResourceExhausted(
            ObviousLimit::ConversionPoolLimit,
        ));
    }
    let before = pool.amount();
    let (owner, next_pool, res) = run_obvious_conversion(*pool, |limit| {
        witness_conversion_checked(ctx.global_typing(), limit, proof.statement(), target)
    })
    .map_err(|_| ObviousError::ConversionAccountingInvariant)?;
    *conv_spent = conv_spent.saturating_add(before - next_pool.amount());
    *pool = next_pool;
    match res {
        Ok(ConversionWitnessResult::Convertible(witness)) => {
            conversion_proof_from_witness(proof, &witness)
                .map(Some)
                .map_err(|_| ObviousError::IntegrityFailure)
        }
        Ok(ConversionWitnessResult::NotConvertible) => Ok(None),
        Err(ConversionFailure::LimitExhausted(_)) => Err(limit_error_for_owner(owner)),
        Err(ConversionFailure::InvariantFailure(_)) => Err(ObviousError::IntegrityFailure),
        Err(_) => Ok(None),
    }
}

/// Pool-metered equality transport (`a = b`, `P(a)` -> `P(b)`) debiting `pool` (`R15-G3-P3-2`).
fn eq_transport_metered(
    ctx: &ProofContext<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    eq_proof: BuiltProof<GlobalId>,
    pred: &CanonicalTerm<GlobalId>,
    proof: BuiltProof<GlobalId>,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let pred_sc = ctx
        .scoped_term(pred)
        .map_err(|_| ObviousError::IntegrityFailure)?;
    let pred_refl = felix_kernel::equality_reflexivity_proof(pred_sc)
        .map_err(|_| ObviousError::IntegrityFailure)?;
    let app_eq = felix_kernel::equality_congruence_application_proof(pred_refl, eq_proof)
        .map_err(|_| ObviousError::IntegrityFailure)?;
    let lhs_sc = match app_eq.statement().term() {
        CanonicalTerm::Eq(felix_core::CoreType::Prop, l, _) => ctx
            .scoped_term(l)
            .map_err(|_| ObviousError::IntegrityFailure)?,
        _ => return Err(ObviousError::IntegrityFailure),
    };
    let aligned = try_convert_proof(ctx, pool, conv_spent, proof, &lhs_sc)?
        .ok_or(ObviousError::IntegrityFailure)?;
    felix_kernel::equality_modus_ponens_proof(app_eq, aligned)
        .map_err(|_| ObviousError::IntegrityFailure)
}

/// Pool-metered `b = a` from `a = b` (`R15-G3-P3-2`).
pub fn eq_sym_metered(
    ctx: &ProofContext<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    eq_proof: BuiltProof<GlobalId>,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let (ty, lhs, rhs) = match eq_proof.statement().term() {
        CanonicalTerm::Eq(ty, l, r) => (ty.clone(), l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(ObviousError::IntegrityFailure),
    };
    let lhs_shifted = felix_core::shift_canonical(1, 0, &lhs);
    let pred = CanonicalTerm::lam(
        ty.clone(),
        CanonicalTerm::eq_term(ty.clone(), CanonicalTerm::Bound(0), lhs_shifted),
    );
    let lhs_sc = ctx
        .scoped_term(&lhs)
        .map_err(|_| ObviousError::IntegrityFailure)?;
    let base = felix_kernel::equality_reflexivity_proof(lhs_sc)
        .map_err(|_| ObviousError::IntegrityFailure)?;
    let transported = eq_transport_metered(ctx, pool, conv_spent, eq_proof, &pred, base)?;
    let target_sc = ctx
        .scoped_term(&CanonicalTerm::eq_term(ty, rhs, lhs))
        .map_err(|_| ObviousError::IntegrityFailure)?;
    try_convert_proof(ctx, pool, conv_spent, transported, &target_sc)?
        .ok_or(ObviousError::IntegrityFailure)
}

/// Pool-metered `a = c` from `a = b` and `b = c` (`R15-G3-P3-2`).
pub fn eq_trans_metered(
    ctx: &ProofContext<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    eq_ab: BuiltProof<GlobalId>,
    eq_bc: BuiltProof<GlobalId>,
) -> Result<BuiltProof<GlobalId>, ObviousError> {
    let (ty, a) = match eq_ab.statement().term() {
        CanonicalTerm::Eq(ty, l, _) => (ty.clone(), l.as_ref().clone()),
        _ => return Err(ObviousError::IntegrityFailure),
    };
    let c = match eq_bc.statement().term() {
        CanonicalTerm::Eq(_, _, r) => r.as_ref().clone(),
        _ => return Err(ObviousError::IntegrityFailure),
    };
    let a_shifted = felix_core::shift_canonical(1, 0, &a);
    let pred = CanonicalTerm::lam(
        ty.clone(),
        CanonicalTerm::eq_term(ty.clone(), a_shifted, CanonicalTerm::Bound(0)),
    );
    let transported = eq_transport_metered(ctx, pool, conv_spent, eq_bc, &pred, eq_ab)?;
    let target_sc = ctx
        .scoped_term(&CanonicalTerm::eq_term(ty, a, c))
        .map_err(|_| ObviousError::IntegrityFailure)?;
    try_convert_proof(ctx, pool, conv_spent, transported, &target_sc)?
        .ok_or(ObviousError::IntegrityFailure)
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{CoreIntrinsicTag, CoreType};

    #[test]
    fn head_filter_matches_materialized_spines() {
        use CanonicalTerm::*;
        let mut terms = Vec::new();
        for head in [
            Bound(1),
            Global(GlobalId(7)),
            Global(GlobalId(8)),
            Truth,
            Falsum,
            Intrinsic(CoreIntrinsicTag::Empty),
            LogicalSelect(CoreType::Prop),
            CanonicalTerm::lam(CoreType::Set, Bound(0)),
        ] {
            let mut t = head;
            for i in 0..4 {
                let (h, args) = t.application_spine();
                assert_eq!(needs_head_reduction(&t), i > 0 && matches!(h, Lam(_, _)));
                assert_eq!(head_and_arity(&t), (h, args.len()));
                terms.push(t.clone());
                t = CanonicalTerm::app(t, Bound(i));
            }
        }
        for a in &terms {
            for b in &terms {
                let (ah, ax) = a.application_spine();
                let (bh, bx) = b.application_spine();
                let expected = match (a, b) {
                    _ if matches!(ah, Lam(_, _)) || matches!(bh, Lam(_, _)) => false,
                    (App(_, _), App(_, _)) => ax.len() != bx.len() || ah != bh,
                    _ => std::mem::discriminant(a) != std::mem::discriminant(b),
                };
                assert_eq!(heads_incompatible_for_beta_eta(a, b), expected);
            }
        }
    }
}
