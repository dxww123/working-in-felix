//! Prepared TPTP verification request types shared by `felix-checking` and
//! `felix-cli` diagnostic dumps.

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum VerificationDialect {
    Fof,
    Th0,
}

impl VerificationDialect {
    pub fn as_tag(self) -> &'static str {
        match self {
            Self::Fof => "fof",
            Self::Th0 => "th0",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum VampireTaskMode {
    Theorem,
    Contradiction,
}

impl VampireTaskMode {
    pub fn as_tag(self) -> &'static str {
        match self {
            Self::Theorem => "theorem",
            Self::Contradiction => "contradiction",
        }
    }
}

#[derive(Clone, Debug)]
pub struct PreparedVerificationRequest {
    pub dialect: VerificationDialect,
    pub mode: VampireTaskMode,
    pub problem_text: String,
    /// Optional sound unpruned fallback request (e.g. full TH0 problem when
    /// fast FOF pruned non-FOF local hypotheses/premises).
    pub fallback: Option<VerificationFallback>,
}

impl PreparedVerificationRequest {
    /// Serialized input size in bytes, including every fallback tier.
    pub fn problem_bytes(&self) -> usize {
        std::iter::successors(Some(self), |r| r.fallback.as_deref())
            .fold(0usize, |n, r| n.saturating_add(r.problem_text.len()))
    }
}

#[derive(Clone, Debug)]
pub struct VerificationFallback {
    request: Box<PreparedVerificationRequest>,
    quick_attempt: bool,
}

impl VerificationFallback {
    /// Retry the complete task after a one-second speculative attempt.
    pub fn after_quick_attempt(request: PreparedVerificationRequest) -> Self {
        Self {
            request: Box::new(request),
            quick_attempt: true,
        }
    }

    /// Whether the preceding request uses the one-second speculative budget.
    pub fn follows_quick_attempt(&self) -> bool {
        self.quick_attempt
    }
}

impl From<PreparedVerificationRequest> for VerificationFallback {
    fn from(request: PreparedVerificationRequest) -> Self {
        Self {
            request: Box::new(request),
            quick_attempt: false,
        }
    }
}

impl std::ops::Deref for VerificationFallback {
    type Target = PreparedVerificationRequest;

    fn deref(&self) -> &Self::Target {
        &self.request
    }
}

impl std::ops::DerefMut for VerificationFallback {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.request
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dialect_and_mode_tags_are_stable() {
        assert_eq!(VerificationDialect::Fof.as_tag(), "fof");
        assert_eq!(VerificationDialect::Th0.as_tag(), "th0");
        assert_eq!(VampireTaskMode::Theorem.as_tag(), "theorem");
        assert_eq!(VampireTaskMode::Contradiction.as_tag(), "contradiction");
    }

    #[test]
    fn prepared_request_problem_bytes_and_fallback_metadata() {
        let th0 = PreparedVerificationRequest {
            dialect: VerificationDialect::Th0,
            mode: VampireTaskMode::Theorem,
            problem_text: "thf(g,conjecture,$true).".into(),
            fallback: None,
        };
        let enriched = PreparedVerificationRequest {
            dialect: VerificationDialect::Fof,
            mode: VampireTaskMode::Theorem,
            problem_text: "fof(g,conjecture,$true).".into(),
            fallback: Some(VerificationFallback::from(th0)),
        };
        let mut quick = PreparedVerificationRequest {
            dialect: VerificationDialect::Fof,
            mode: VampireTaskMode::Contradiction,
            problem_text: "fof(a,axiom,$false).".into(),
            fallback: Some(VerificationFallback::after_quick_attempt(enriched)),
        };

        assert_eq!(quick.problem_bytes(), 20 + 24 + 24);
        let fb1 = quick.fallback.as_mut().expect("first fallback");
        assert!(fb1.follows_quick_attempt());
        assert_eq!(fb1.dialect, VerificationDialect::Fof);
        fb1.problem_text.push('\n');
        let fb2 = fb1.fallback.as_ref().expect("second fallback");
        assert!(!fb2.follows_quick_attempt());
        assert_eq!(fb2.dialect, VerificationDialect::Th0);
        assert_eq!(quick.problem_bytes(), 20 + 25 + 24);
    }
}
