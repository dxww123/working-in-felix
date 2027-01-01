//! Admission boundary for proofs whose derivations may be discarded.
//! The expected statement and the environment always come from the caller.
use super::*;
use felix_kernel::{DerivationReplayError, KernelReplayLimits};

pub(super) fn replay_error(error: DerivationReplayError) -> CheckingError {
    match error {
        DerivationReplayError::NodeLimitExceeded { limit } => {
            CheckingError::KernelReplayLimitExceeded {
                resource: "node visits or admission work",
                limit,
            }
        }
        DerivationReplayError::DepthLimitExceeded { limit } => {
            CheckingError::KernelReplayLimitExceeded {
                resource: "depth",
                limit,
            }
        }
        other => CheckingError::KernelReplayFailed(format!("{other:?}")),
    }
}

pub(super) fn check_statement(
    ctx: &ProofContext<GlobalId>,
    statement: &ScopedCheckedCore<GlobalId>,
    expected: &ScopedCheckedCore<GlobalId>,
) -> Result<(), CheckingError> {
    // Charge structural comparisons independently of term sharing and reject
    // conflicting global type evidence even if the bare terms are identical.
    let limit = KernelReplayLimits::default().maximum_nodes();
    let exhausted = || replay_error(DerivationReplayError::NodeLimitExceeded { limit });
    let mut remaining = (limit as u64).saturating_mul(256);
    for term in [expected, statement] {
        let (result, rest) = felix_core::counted_scoped_compatible_with_global_typing(
            remaining,
            ctx.global_typing(),
            term,
        );
        remaining = rest;
        result.map_err(|e| match e {
            felix_core::CountedCoreFailure::StructuralWorkExhausted => exhausted(),
            felix_core::CountedCoreFailure::OperationFailed(err) => {
                replay_error(DerivationReplayError::TermAdmissionFailed(err))
            }
        })?;
    }
    match felix_core::counted_scoped_core_identity(remaining, statement, expected).0 {
        Ok(true) if *expected.core_type() == CoreType::Prop => Ok(()),
        Ok(_) => Err(replay_error(DerivationReplayError::GoalMismatch)),
        Err(_) => Err(exhausted()),
    }
}

pub(super) fn scoped(
    ctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    built: &BuiltProof<GlobalId>,
    expected: &ScopedCheckedCore<GlobalId>,
) -> Result<(), CheckingError> {
    scoped_solver(ctx, imports, built, expected)?;
    crate::proof_archive::record_scoped(ctx, imports, built, expected);
    Ok(())
}

// Solver witnesses are already archived with their search requests.
pub(crate) fn scoped_solver(
    ctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    built: &BuiltProof<GlobalId>,
    expected: &ScopedCheckedCore<GlobalId>,
) -> Result<(), CheckingError> {
    let actual = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        imports,
        ctx.types(),
        ctx.hypotheses(),
        built.derivation(),
    )
    .map_err(replay_error)?;
    check_statement(ctx, &actual, expected)?;
    check_statement(ctx, built.statement(), expected)
}

pub(super) fn closed(
    ctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    built: &BuiltProof<GlobalId>,
    expected: &FrozenCheckedCore<GlobalId>,
) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
    let proof = replay_closed_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        imports,
        built.derivation(),
        expected,
    )
    .map_err(replay_error)?;
    check_statement(
        ctx,
        built.statement(),
        &expected.embed_in_context(CoreContext::empty()),
    )?;
    Ok(proof)
}
