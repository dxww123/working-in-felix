//! Optional synchronous, advisory decisions. No callback receives a term handle,
//! kernel context, proof, mutable queue, import table or resource tracker.
mod features;
mod synthesis;

pub use crate::clause_features::Candidate;
pub use features::{
    GoalSymbolFeatures, PremiseFeatures, PremiseSymbolFeatures, ProblemFeatures, FEATURE_VERSION,
    MAX_CONTEXT_SYMBOLS, MAX_DEEP_DIRECT_PREMISES, MAX_FORMULA_SYMBOLS, MAX_PREMISES,
    MAX_SINE_RERANK_PREMISES, TERM_WIDTH,
};
pub use synthesis::{
    AstProgram, AstToken, SymbolInfo, SynthesisRequest, SynthesisTask, TypeToken,
    MAX_DECODE_DEPTH, MAX_DECODE_TOKENS, MAX_SYNTH_CANDIDATES, MAX_SYNTH_GOAL_TOKENS,
    MAX_SYNTH_HYPS, MAX_SYNTH_HYP_TOKENS, MAX_SYNTH_PREMISES, MAX_SYNTH_PREM_TOKENS,
    MAX_SYNTH_SYMBOLS, MAX_SYNTH_TYPE_TOKENS,
};
use std::{
    cell::RefCell,
    fmt,
    panic::{catch_unwind, AssertUnwindSafe},
    sync::Arc,
};

use crate::SolverBudget;

/// Content digests cover the adapter and model bytes, and all inference options
/// (including seeds and preprocessing). Version is the publisher's revision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelIdentity {
    pub model: [u8; 32],
    pub version: u64,
    pub configuration: [u8; 32],
}

/// A stable strategy key, never a numeric index into a fixed model head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Strategy {
    pub name: &'static str,
    pub cap: usize,
}

#[derive(Debug)]
pub struct ScheduleRequest<'a> {
    pub problem: &'a ProblemFeatures,
    /// Pre-encoded visible premises (empty when `problem.premises > MAX_PREMISES` or budget is tiny).
    pub premises: &'a [PremiseFeatures],
    pub strategies: &'a [Strategy],
    pub budget: SolverBudget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allocation {
    pub score: i32,
    /// Zero omits an optional pass. Positive caps cannot exceed the offer.
    pub work: usize,
}

#[derive(Debug)]
pub struct PremiseRequest<'a> {
    pub problem: &'a ProblemFeatures,
    pub candidates: &'a [PremiseFeatures],
}

/// Enriched premise ranking request with anonymous problem-local symbol IDs, symbol co-occurrence
/// and IDF overlap signals, solver tier (`1`, `2`, or `3`), and optional SInE coarse-filter state.
#[derive(Debug)]
pub struct RichPremiseRequest<'a> {
    pub tier: u8,
    pub problem: &'a ProblemFeatures,
    pub goal_symbols: &'a GoalSymbolFeatures,
    pub candidates: &'a [PremiseFeatures],
    pub candidate_symbols: &'a [PremiseSymbolFeatures],
    /// Total premise count in the full problem before any SInE coarse filter.
    pub total_premises: usize,
    /// `true` when SInE coarse filtering selected a candidate pool from a huge theory.
    pub prefiltered: bool,
}

#[derive(Debug)]
pub struct Ranking {
    pub scores: Vec<i32>,
    pub keep: usize,
}

/// Batch of newly enqueued passive clauses offered to [`Advisor::clauses`] for ENIGMA-style
/// global neural priority queue scoring (`queue == "neural"`). Inputs contain only pass-local
/// features available before selection.
#[derive(Debug)]
pub struct ClauseRequest<'a> {
    pub step: usize,
    pub queue: &'static str,
    pub active: usize,
    pub passive: usize,
    pub work_before: usize,
    pub candidates: &'a [Candidate],
}

/// The requests a backend can use. Declaring just the supported hooks keeps
/// unrelated encoders and speculative search paths out of the hot loop.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Hooks {
    pub schedule: bool,
    pub premises: bool,
    pub clauses: bool,
    pub synthesis: bool,
}

impl Hooks {
    pub const ALL: Self = Self {
        schedule: true,
        premises: true,
        clauses: true,
        synthesis: true,
    };

    fn mask(self) -> u8 {
        u8::from(self.schedule)
            | (u8::from(self.premises) << 1)
            | (u8::from(self.clauses) << 2)
            | (u8::from(self.synthesis) << 3)
    }
}

/// Implement pure, bounded decisions. A missing backend, failed inference or
/// abstention returns None. Scores are positional, higher wins, ties are stable.
/// Models may implement just one hook and leave all other decisions untouched.
pub trait Advisor: Send + Sync {
    /// Queried once at construction. The default preserves the behavior of
    /// backends that predate explicit hook declarations.
    fn hooks(&self) -> Hooks {
        Hooks::ALL
    }

    fn schedule(&self, _request: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        None
    }

    fn premises(&self, _request: &PremiseRequest<'_>) -> Option<Ranking> {
        None
    }

    /// Symbol-aware premise ranking across Tier-1, Tier-2, and Tier-3 (including >1024-premise
    /// theories and SInE-prefiltered reranking). Defaults to [`Advisor::premises`] for v1 models.
    fn premises_rich(&self, request: &RichPremiseRequest<'_>) -> Option<Ranking> {
        self.premises(&PremiseRequest {
            problem: request.problem,
            candidates: request.candidates,
        })
    }

    fn clauses(&self, _request: &ClauseRequest<'_>) -> Option<Vec<i32>> {
        None
    }

    /// Unified generative AST suggestion hook for existential witnesses (`Witness`),
    /// higher-order induction/comprehension predicates (`InductionPred`), and Tier-3
    /// intermediate cut lemmas (`CutLemma`). Returns preorder AST token programs over
    /// the request's 1-based anonymous symbol table; any malformed, out-of-range, or
    /// ill-typed candidate is silently discarded by `felix-solver`.
    fn synthesize(&self, _request: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
        None
    }
}

/// One immutable policy per verification snapshot. Clones share a backend.
#[derive(Clone)]
pub struct Guidance {
    identity: ModelIdentity,
    advisor: Arc<dyn Advisor>,
    hooks: Hooks,
    on_failure: bool,
}

impl fmt::Debug for Guidance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Guidance").field(&self.identity).finish()
    }
}

impl Guidance {
    pub fn new(identity: ModelIdentity, advisor: Arc<dyn Advisor>) -> Self {
        let hooks = catch_unwind(AssertUnwindSafe(|| advisor.hooks())).unwrap_or_default();
        Self {
            identity,
            advisor,
            hooks,
            on_failure: false,
        }
    }

    /// Keep the ordinary search first. Only after a resource limit or
    /// saturation, try a fresh guided search with the same configured limits.
    /// This explicitly allows two search budgets. Both attempts contribute to
    /// the returned work, generated clause count and elapsed time. A rejected
    /// request is terminal. This mode is never selected implicitly.
    #[must_use]
    pub fn on_failure(mut self) -> Self {
        self.on_failure = true;
        self
    }

    pub fn identity(&self) -> ModelIdentity {
        self.identity
    }

    /// Extend the normal verification policy only for explicitly guided runs.
    pub fn policy_bytes(&self) -> Vec<u8> {
        let mut bytes = b"felix-guidance-v1\0".to_vec();
        bytes.push(FEATURE_VERSION);
        bytes.extend_from_slice(&self.identity.model);
        bytes.extend_from_slice(&self.identity.version.to_be_bytes());
        bytes.extend_from_slice(&self.identity.configuration);
        if self.hooks != Hooks::ALL || self.on_failure {
            bytes.push(self.hooks.mask() | (u8::from(self.on_failure) << 7));
        }
        bytes
    }
}

thread_local! {
    static CURRENT: RefCell<Option<Guidance>> = const { RefCell::new(None) };
}

// A scope is propagated only to internal workers. Never hold a borrow over a
// callback. Temporarily detach on inference so nested ordinary solves are plain.
fn scoped<T>(policy: Option<Guidance>, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<Guidance>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.set(self.0.take());
        }
    }
    let _restore = Restore(CURRENT.replace(policy));
    run()
}

pub(crate) fn enter<T>(policy: &Guidance, run: impl FnOnce() -> T) -> T {
    scoped(Some(policy.clone()), run)
}

pub(crate) fn active() -> bool {
    CURRENT.with_borrow(Option::is_some)
}

#[inline]
fn hooks() -> Hooks {
    CURRENT.with_borrow(|policy| policy.as_ref().map_or_else(Hooks::default, |p| p.hooks))
}

pub(crate) fn search<T>(
    mut attempt: impl FnMut() -> Result<T, crate::IncompleteReason>,
) -> Result<T, crate::IncompleteReason> {
    use crate::IncompleteReason::*;
    let rescue = CURRENT.with_borrow(|p| p.as_ref().is_some_and(|p| p.on_failure));
    if !rescue {
        return attempt();
    }
    // Detach before spawning any portfolio workers. Restoration also
    // happens on unwind, before a possible second dispatch.
    match scoped(None, &mut attempt) {
        Err(BudgetExhausted | ClauseLimit | ReconstructionLimit | Saturated)
            if hooks() != Hooks::default() =>
        {
            attempt()
        }
        other => other,
    }
}

pub(crate) fn schedules() -> bool {
    hooks().schedule
}

pub(crate) fn ranks_premises() -> bool {
    hooks().premises
}

pub(crate) fn plans_search() -> bool {
    let h = hooks();
    h.schedule || h.premises
}

pub(crate) fn scores_clauses() -> bool {
    hooks().clauses
}

pub(crate) fn synthesizes() -> bool {
    hooks().synthesis
}

pub(crate) fn in_worker<T>(run: impl FnOnce() -> T) -> impl FnOnce() -> T {
    let policy = CURRENT.with_borrow(Clone::clone);
    move || scoped(policy, run)
}

fn ask<T>(infer: impl FnOnce(&dyn Advisor) -> Option<T>) -> Option<T> {
    let policy = CURRENT.with_borrow(Clone::clone)?;
    scoped(None, || {
        catch_unwind(AssertUnwindSafe(|| infer(policy.advisor.as_ref())))
            .ok()
            .flatten()
    })
}

pub(crate) fn schedule(request: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
    if !schedules() {
        return None;
    }
    let plan = ask(|advisor| advisor.schedule(request))?;
    (plan.len() == request.strategies.len()
        && plan.iter().any(|a| a.work > 0)
        && plan
            .iter()
            .zip(request.strategies)
            .all(|(a, s)| a.work <= s.cap))
    .then_some(plan)
}

pub(crate) use features::{encode_rich_premises_with_prems, problem};
pub(crate) use synthesis::{suggest_terms, suggest_terms_for_problem};

pub(crate) fn encode_premises<G: Clone + Ord>(
    premises: &[crate::SolverPremise<'_, G>],
) -> Vec<PremiseFeatures> {
    premises.iter().map(features::premise).collect()
}

pub(crate) fn rank_premises_v1(
    problem: &ProblemFeatures,
    candidates: &[PremiseFeatures],
) -> Option<Vec<usize>> {
    let n = candidates.len();
    if !ranks_premises() || n == 0 {
        return None;
    }
    let ranking = ask(|advisor| {
        advisor.premises(&PremiseRequest {
            problem,
            candidates,
        })
    })?;
    if ranking.scores.len() != n || ranking.keep > n {
        return None;
    }
    let mut order: Vec<_> = (0..n).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(ranking.scores[i]));
    order.truncate(ranking.keep);
    (!order.iter().copied().eq(0..n)).then_some(order)
}

pub(crate) fn rank_premises_rich(request: &RichPremiseRequest<'_>) -> Option<Vec<usize>> {
    let n = request.candidates.len();
    if !ranks_premises() || n == 0 || request.candidate_symbols.len() != n {
        return None;
    }
    let ranking = ask(|advisor| advisor.premises_rich(request))?;
    if ranking.scores.len() != n || ranking.keep > n {
        return None;
    }
    let mut order: Vec<_> = (0..n).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(ranking.scores[i]));
    order.truncate(ranking.keep);
    // For un-prefiltered calls, an exact identity ordering with `keep == n` is a no-op;
    // for SInE-prefiltered huge theories, even keeping all coarse candidates in order is a real
    // projection over `total_premises`.
    if !request.prefiltered && order.iter().copied().eq(0..n) {
        return None;
    }
    Some(order)
}

pub(crate) fn score_clauses(request: &ClauseRequest<'_>) -> Option<Vec<i32>> {
    if !scores_clauses() || request.candidates.is_empty() {
        return None;
    }
    let scores = ask(|advisor| advisor.clauses(request))?;
    (scores.len() == request.candidates.len()).then_some(scores)
}

pub(super) fn synthesize_raw(request: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
    if !synthesizes() {
        return None;
    }
    let programs = ask(|advisor| advisor.synthesize(request))?;
    (!programs.is_empty()).then_some(programs)
}
