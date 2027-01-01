//! Classify typed errors before formatting. A resource or execution failure
//! must remain visible if independent modules also contain ordinary errors.
use felix_checking::{CheckingError, ElaborationError, ObviousError};
use felix_syntax::{GraphLexiconError, ParseChunkError, SourceGraphError, SyntaxAdaptError};
use std::process::ExitCode;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Rejected,
    Failed,
}

impl Failure {
    pub fn exit(self) -> ExitCode {
        ExitCode::from(match self {
            Self::Rejected => 1,
            Self::Failed => 2,
        })
    }

    pub fn accumulate(self, previous: &mut Option<Self>) {
        if self == Self::Failed || previous.is_none() {
            *previous = Some(self);
        }
    }

    pub fn graph(err: &SourceGraphError) -> Self {
        match err {
            SourceGraphError::Io { .. } | SourceGraphError::ResourceLimit(_) => Self::Failed,
            SourceGraphError::ImportCycle(_)
            | SourceGraphError::InvalidImport { .. }
            | SourceGraphError::Scan { .. } => Self::Rejected,
        }
    }

    pub fn lexicon(err: &GraphLexiconError) -> Self {
        match err {
            GraphLexiconError::Adapt { error, .. }
                if matches!(error.as_ref(), SyntaxAdaptError::ResourceLimit(_)) =>
            {
                Self::Failed
            }
            GraphLexiconError::Adapt { .. } | GraphLexiconError::Import { .. } => Self::Rejected,
        }
    }

    pub fn lexicon_code(self) -> &'static str {
        match self {
            Self::Failed => "LEXICON_LIMIT",
            Self::Rejected => "LEXICON",
        }
    }

    pub fn parse(err: &ParseChunkError) -> Self {
        match err {
            ParseChunkError::ResourceLimit(_) => Self::Failed,
            ParseChunkError::InvalidSyntax(_)
            | ParseChunkError::NoParse(_)
            | ParseChunkError::Ambiguous { .. } => Self::Rejected,
        }
    }

    pub fn checking_limit(error: &CheckingError) -> Option<&'static str> {
        match error {
            CheckingError::KernelReplayLimitExceeded { .. } => Some("KERNEL_REPLAY_LIMIT"),
            CheckingError::AtpLimitExceeded { .. } => Some("ATP_REQUEST_LIMIT"),
            CheckingError::ProofDepthLimitExceeded { .. } => Some("PROOF_DEPTH_LIMIT"),
            CheckingError::ObviousFailed(ObviousError::ResourceExhausted(_)) => {
                Some("INTERNAL_LIMIT")
            }
            CheckingError::Elaboration(ElaborationError::CoreCheck(
                felix_core::CoreCheckError::StructuralLimitExceeded,
            )) => Some("CORE_STRUCTURE_LIMIT"),
            _ => None,
        }
    }

    pub fn checking(error: &CheckingError) -> Self {
        if Self::checking_limit(error).is_some() {
            return Self::Failed;
        }
        match error {
            CheckingError::KernelReplayFailed(_)
            | CheckingError::ModuleArtifact(_)
            | CheckingError::IdentityMerge(_) => Self::Failed,
            _ => Self::Rejected,
        }
    }
}

#[test]
fn hard_checker_limits_retain_typed_codes_without_proof_traces() {
    use felix_checking::{obvious::ObviousLimit, ModuleDriver};
    let mut driver = ModuleDriver::new();
    driver.set_proof_diagnostics(false);
    for (error, expected) in [
        (
            CheckingError::KernelReplayLimitExceeded {
                resource: "nodes",
                limit: 1,
            },
            "KERNEL_REPLAY_LIMIT",
        ),
        (
            CheckingError::ProofDepthLimitExceeded { limit: 1 },
            "PROOF_DEPTH_LIMIT",
        ),
        (
            CheckingError::AtpLimitExceeded {
                resource: "bytes",
                requested: 2,
                limit: 1,
            },
            "ATP_REQUEST_LIMIT",
        ),
        (
            CheckingError::Elaboration(ElaborationError::CoreCheck(
                felix_core::CoreCheckError::StructuralLimitExceeded,
            )),
            "CORE_STRUCTURE_LIMIT",
        ),
        (
            CheckingError::ObviousFailed(ObviousError::ResourceExhausted(
                ObviousLimit::FocusedWorkLimit,
            )),
            "INTERNAL_LIMIT",
        ),
    ] {
        assert_eq!(Failure::checking(&error), Failure::Failed);
        assert_eq!(
            crate::diagnostics::Record::checking(&driver, &error, false, |_| None).code,
            expected
        );
    }
    let saturated = CheckingError::ObviousFailed(ObviousError::RefutationSaturated);
    assert_eq!(Failure::checking(&saturated), Failure::Rejected);
    assert_eq!(
        crate::diagnostics::Record::checking(&driver, &saturated, false, |_| None).code,
        "REFUTATION_SATURATED"
    );
}
