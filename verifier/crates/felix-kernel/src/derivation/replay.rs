//! Bounded, iterative replay. A memo belongs to one invocation, whose foundation,
//! global typing snapshot and imports remain fixed. Entries are keyed by both
//! proof-node identity and the identity of the complete lexical/hypothesis
//! environment. A newly introduced binder or hypothesis gets a fresh environment
//! identity; structurally equal-looking contexts are never guessed equivalent.

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use felix_core::{
    counted_frozen_compatible_with_global_typing, counted_frozen_global_types_compatible,
    counted_shift_scoped_core_into, open_scoped_exists, CheckedFoundation, CoreCheckError,
    CoreContext, CoreType, CountedCoreFailure, FoundationAxiomTag, FrozenCheckedCore, GlobalTyping,
    ScopedCheckedCore,
};

use super::{DerivationNode, HypothesisIx, ImportIx, KernelDerivation};
use crate::conversion::{
    replay_stored_conversion_with_admission_budget, ConversionDecision, ConversionFailure,
    ReplayConversionFailure,
};
use crate::semantics::*;
use crate::set_lfp::{
    set_lfp_bound_budgeted, set_lfp_fixed_budgeted, set_lfp_induct_budgeted,
    set_lfp_least_budgeted, SetLfpRuleError,
};

thread_local! {
    static COUNTERS: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
}

/// Cumulative (finished replays, charged node visits) on this thread,
/// including failed attempts and memo hits. Diagnostic only.
pub fn replay_counters() -> (u64, u64) {
    COUNTERS.with(Cell::get)
}

// Publish a single delta on all return paths. No thread-local access occurs
// inside the proof traversal and no counter is consulted by proof checking.
struct ReplayMeter {
    initial: usize,
    remaining: usize,
}

impl Drop for ReplayMeter {
    fn drop(&mut self) {
        let visited = self.initial.saturating_sub(self.remaining) as u64;
        let _ = COUNTERS.try_with(|slot| {
            let (calls, nodes) = slot.get();
            slot.set((calls.saturating_add(1), nodes.saturating_add(visited)));
        });
    }
}

/// Resource limits for one replay. Every scheduled node visit, including a memo
/// hit, consumes one node. Depth counts nodes on the longest expanded proof path
/// (the root has depth one), including paths hidden behind a memo hit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelReplayLimits {
    maximum_nodes: usize,
    maximum_depth: usize,
}

impl KernelReplayLimits {
    pub const fn new(maximum_nodes: usize, maximum_depth: usize) -> Self {
        Self {
            maximum_nodes,
            maximum_depth,
        }
    }

    pub const fn maximum_nodes(self) -> usize {
        self.maximum_nodes
    }
    pub const fn maximum_depth(self) -> usize {
        self.maximum_depth
    }
}

impl Default for KernelReplayLimits {
    fn default() -> Self {
        Self::new(200_000, 2_048)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DerivationReplayError {
    ImportOutOfRange(ImportIx),
    HypothesisOutOfRange(HypothesisIx),
    ImportAdmissionFailed(CoreCheckError),
    TermAdmissionFailed(CoreCheckError),
    SemanticsError(KernelSemanticsError),
    SetLfpError(SetLfpRuleError),
    ConversionReplayFailed(ConversionFailure),
    NodeLimitExceeded { limit: usize },
    DepthLimitExceeded { limit: usize },
    GoalMismatch,
}

fn merge_replay_globals<G: Clone + Ord>(
    seen_globals: &mut BTreeMap<G, CoreType>,
    entries: &[(G, CoreType)],
    admission_remaining: &mut u64,
    node_limit: usize,
    is_import_err: bool,
) -> Result<(), DerivationReplayError> {
    for (g, ty) in entries {
        if *admission_remaining == 0 {
            return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
        }
        *admission_remaining -= 1;
        if let Some(prev) = seen_globals.get(g) {
            let mut charge = || -> Result<(), DerivationReplayError> {
                if *admission_remaining == 0 {
                    return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                }
                *admission_remaining -= 1;
                Ok(())
            };
            if !prev.counted_eq_with(ty, &mut charge)? {
                let err = CoreCheckError::InconsistentGlobalTyping {
                    expected: prev.clone(),
                    actual: ty.clone(),
                };
                return Err(if is_import_err {
                    DerivationReplayError::ImportAdmissionFailed(err)
                } else {
                    DerivationReplayError::TermAdmissionFailed(err)
                });
            }
        } else {
            seen_globals.insert(g.clone(), ty.clone());
        }
    }
    Ok(())
}

/// Maximum DAG-memoized term-admission work units allotted per permitted proof node.
const ADMISSION_WORK_PER_NODE: u64 = 256;

fn admission_budget_for_limits(limits: KernelReplayLimits) -> u64 {
    (limits.maximum_nodes as u64).saturating_mul(ADMISSION_WORK_PER_NODE)
}

fn admit_scoped_in_context<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    seen_globals: &mut BTreeMap<G, CoreType>,
    context: &CoreContext,
    term: &ScopedCheckedCore<G>,
    admission_remaining: &mut u64,
    node_limit: usize,
) -> Result<ScopedCheckedCore<G>, DerivationReplayError> {
    let (res, after) = term.admit_with_budget(gt, *admission_remaining);
    *admission_remaining = after;
    let admitted = match res {
        Ok(ok) => ok,
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
        }
        Err(CountedCoreFailure::OperationFailed(e)) => {
            return Err(DerivationReplayError::TermAdmissionFailed(e));
        }
    };
    merge_replay_globals(
        seen_globals,
        admitted.global_type_entries(),
        admission_remaining,
        node_limit,
        false,
    )?;
    let mut charge_ctx = || -> Result<(), DerivationReplayError> {
        if *admission_remaining == 0 {
            return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
        }
        *admission_remaining -= 1;
        Ok(())
    };
    if !admitted
        .context()
        .counted_eq_with(context, &mut charge_ctx)?
    {
        return Err(DerivationReplayError::SemanticsError(
            KernelSemanticsError::ContextMismatch(context.clone(), admitted.context().clone()),
        ));
    }
    Ok(admitted)
}

struct HypNode<G> {
    premise: ScopedCheckedCore<G>,
    context_len: usize,
    tail: Option<Arc<HypNode<G>>>,
}

#[derive(Clone)]
struct HypList<'a, G> {
    pushed: Option<Arc<HypNode<G>>>,
    root_context_len: usize,
    root: &'a [ScopedCheckedCore<G>],
}

impl<G> Drop for HypList<'_, G> {
    fn drop(&mut self) {
        let mut cur = self.pushed.take();
        while let Some(node) = cur {
            match Arc::try_unwrap(node) {
                Ok(mut inner) => cur = inner.tail.take(),
                Err(_) => break,
            }
        }
    }
}

impl<'a, G: Clone> HypList<'a, G> {
    fn from_slice(context_len: usize, hyps: &'a [ScopedCheckedCore<G>]) -> Self {
        Self {
            pushed: None,
            root_context_len: context_len,
            root: hyps,
        }
    }

    fn push(&self, premise: ScopedCheckedCore<G>, context_len: usize) -> Self {
        Self {
            pushed: Some(Arc::new(HypNode {
                premise,
                context_len,
                tail: self.pushed.clone(),
            })),
            root_context_len: self.root_context_len,
            root: self.root,
        }
    }

    fn get_budgeted(
        &self,
        mut index: usize,
        admission_remaining: &mut u64,
        node_limit: usize,
    ) -> Result<Option<(&ScopedCheckedCore<G>, usize)>, DerivationReplayError> {
        let mut cur = self.pushed.as_deref();
        while let Some(node) = cur {
            if *admission_remaining == 0 {
                return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
            }
            *admission_remaining -= 1;
            if index == 0 {
                return Ok(Some((&node.premise, node.context_len)));
            }
            index -= 1;
            cur = node.tail.as_deref();
        }
        if *admission_remaining == 0 {
            return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
        }
        *admission_remaining -= 1;
        Ok(self.root.get(index).map(|p| (p, self.root_context_len)))
    }
}

struct Environment<'a, G> {
    context: CoreContext,
    hypotheses: HypList<'a, G>,
}

impl<'a, G: Clone> Environment<'a, G> {
    fn with_binder(&self, ty: CoreType) -> Self {
        Self {
            context: self.context.push(ty),
            hypotheses: self.hypotheses.clone(),
        }
    }

    fn with_hypothesis(&self, premise: ScopedCheckedCore<G>) -> Self {
        Self {
            context: self.context.clone(),
            hypotheses: self.hypotheses.push(premise, self.context.len()),
        }
    }
}

#[derive(Clone)]
struct Replayed<G> {
    term: ScopedCheckedCore<G>,
    height: usize,
}

enum Task<'a, G> {
    Enter {
        proof: &'a KernelDerivation<G>,
        environment: usize,
        depth: usize,
    },
    Finish {
        proof: &'a KernelDerivation<G>,
        environment: usize,
        children: usize,
        /// Pre-admitted `premise` (`NegationIntroduction`/`ImplicationIntroduction`) or
        /// `result` (`ExistentialElimination`) so `replay_node` does not admit it twice.
        pre_admitted: Option<ScopedCheckedCore<G>>,
    },
    /// The existential's binder type is available only after its first child.
    ExistentialBody {
        proof: &'a KernelDerivation<G>,
        environment: usize,
        depth: usize,
    },
}

/// Replay with the production node/depth limits.
pub fn replay_derivation<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    imports: &[FrozenCheckedCore<G>],
    context: &CoreContext,
    hypotheses: &[ScopedCheckedCore<G>],
    derivation: &KernelDerivation<G>,
) -> Result<ScopedCheckedCore<G>, DerivationReplayError> {
    replay_derivation_with_limits(
        foundation,
        gt,
        imports,
        context,
        hypotheses,
        derivation,
        KernelReplayLimits::default(),
    )
}

/// Independently replay without using the native call stack for proof traversal.
/// Memoized conclusions never survive this invocation or cross environments.
pub fn replay_derivation_with_limits<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    imports: &[FrozenCheckedCore<G>],
    context: &CoreContext,
    hypotheses: &[ScopedCheckedCore<G>],
    derivation: &KernelDerivation<G>,
    limits: KernelReplayLimits,
) -> Result<ScopedCheckedCore<G>, DerivationReplayError> {
    use DerivationNode::*;
    let mut environments = vec![Environment {
        context: context.clone(),
        hypotheses: HypList::from_slice(context.len(), hypotheses),
    }];
    let mut seen_globals: BTreeMap<G, CoreType> = BTreeMap::new();
    let mut seen_global_slices: HashSet<(usize, usize)> = HashSet::new();
    let mut admitted_imports: HashMap<usize, FrozenCheckedCore<G>> = HashMap::new();
    let mut foundation_cache: HashMap<FoundationAxiomTag, FrozenCheckedCore<G>> = HashMap::new();
    let mut memo: HashMap<(*const DerivationNode<G>, usize), Replayed<G>> = HashMap::new();
    let mut values: Vec<Replayed<G>> = Vec::new();
    let mut tasks = vec![Task::Enter {
        proof: derivation,
        environment: 0,
        depth: 1,
    }];
    let mut meter = ReplayMeter {
        initial: limits.maximum_nodes,
        remaining: limits.maximum_nodes,
    };
    let mut admission_remaining = admission_budget_for_limits(limits);

    while let Some(task) = tasks.pop() {
        match task {
            Task::Enter {
                proof,
                environment,
                depth,
            } => {
                if depth > limits.maximum_depth {
                    return Err(DerivationReplayError::DepthLimitExceeded {
                        limit: limits.maximum_depth,
                    });
                }
                meter.remaining = meter.remaining.checked_sub(1).ok_or(
                    DerivationReplayError::NodeLimitExceeded {
                        limit: limits.maximum_nodes,
                    },
                )?;
                let key = (Arc::as_ptr(&proof.node), environment);
                if let Some(result) = memo.get(&key) {
                    if result.height > limits.maximum_depth - depth + 1 {
                        return Err(DerivationReplayError::DepthLimitExceeded {
                            limit: limits.maximum_depth,
                        });
                    }
                    values.push(result.clone());
                    continue;
                }

                let mut child_environment = environment;
                let mut pre_admitted: Option<ScopedCheckedCore<G>> = None;
                let mut child_buf: [Option<&KernelDerivation<G>>; 3] = [None, None, None];
                let child_len: usize = match proof.node() {
                    NegationIntroduction(p, body) | ImplicationIntroduction(p, body) => {
                        let env = &environments[environment];
                        let premise = admit_scoped_in_context(
                            gt,
                            &mut seen_globals,
                            &env.context,
                            p,
                            &mut admission_remaining,
                            limits.maximum_nodes,
                        )?;
                        let inner = env.with_hypothesis(premise.clone());
                        pre_admitted = Some(premise);
                        child_environment = environments.len();
                        environments.push(inner);
                        child_buf[0] = Some(body);
                        1
                    }
                    ForallIntroduction(ty, body) | EqualityCongruenceLambda(ty, body) => {
                        let inner = environments[environment].with_binder(ty.clone());
                        child_environment = environments.len();
                        environments.push(inner);
                        child_buf[0] = Some(body);
                        1
                    }
                    ExistentialElimination(exists, _, _) => {
                        tasks.push(Task::ExistentialBody {
                            proof,
                            environment,
                            depth,
                        });
                        tasks.push(Task::Enter {
                            proof: exists,
                            environment,
                            depth: depth + 1,
                        });
                        continue;
                    }
                    NegationElimination(a, b)
                    | ConjunctionIntroduction(a, b)
                    | ImplicationElimination(a, b)
                    | EqualityCongruenceApplication(a, b)
                    | EqualityModusPonens(a, b)
                    | ApplySetLfpLeast(_, _, _, a, b) => {
                        child_buf[0] = Some(a);
                        child_buf[1] = Some(b);
                        2
                    }
                    ConjunctionLeftElimination(p)
                    | ConjunctionRightElimination(p)
                    | DisjunctionLeftIntroduction(p, _)
                    | DisjunctionRightIntroduction(_, p)
                    | ExistentialIntroduction(_, _, p)
                    | ForallElimination(p, _)
                    | FalsumElimination(p, _)
                    | ConvertJudgement(p, _, _)
                    | ApplySetLfpFixed(_, _, p) => {
                        child_buf[0] = Some(p);
                        1
                    }
                    DisjunctionElimination(a, b, c) | ApplySetLfpInduct(_, _, _, _, a, b, c) => {
                        child_buf[0] = Some(a);
                        child_buf[1] = Some(b);
                        child_buf[2] = Some(c);
                        3
                    }
                    UseImportedFact(_)
                    | UseLocalHypothesis(_)
                    | UseFoundationFact(_)
                    | TruthIntroduction
                    | EqualityReflexivity(_)
                    | ApplySetLfpBound(_, _) => 0,
                };
                tasks.push(Task::Finish {
                    proof,
                    environment,
                    children: child_len,
                    pre_admitted,
                });
                for i in (0..child_len).rev() {
                    tasks.push(Task::Enter {
                        proof: child_buf[i].expect("scheduled child"),
                        environment: child_environment,
                        depth: depth + 1,
                    });
                }
            }
            Task::ExistentialBody {
                proof,
                environment,
                depth,
            } => {
                let ExistentialElimination(_, result, body) = proof.node() else {
                    unreachable!()
                };
                // The first child's value stays on the value stack for Finish.
                let exists = &values.last().expect("completed existential child").term;
                let admitted_result = admit_scoped_in_context(
                    gt,
                    &mut seen_globals,
                    &environments[environment].context,
                    result,
                    &mut admission_remaining,
                    limits.maximum_nodes,
                )?;
                let (ty, _) = open_scoped_exists(exists).ok_or(
                    DerivationReplayError::SemanticsError(KernelSemanticsError::ExpectedExists),
                )?;
                let inner = environments[environment].with_binder(ty);
                let child_environment = environments.len();
                environments.push(inner);
                tasks.push(Task::Finish {
                    proof,
                    environment,
                    children: 2,
                    pre_admitted: Some(admitted_result),
                });
                tasks.push(Task::Enter {
                    proof: body,
                    environment: child_environment,
                    depth: depth + 1,
                });
            }
            Task::Finish {
                proof,
                environment,
                children,
                pre_admitted,
            } => {
                let start = values.len() - children;
                let env = &environments[environment];
                let term = replay_node(
                    foundation,
                    gt,
                    &mut seen_globals,
                    imports,
                    &mut admitted_imports,
                    &mut foundation_cache,
                    &env.context,
                    &env.hypotheses,
                    proof,
                    &values[start..],
                    pre_admitted,
                    &mut admission_remaining,
                    limits.maximum_nodes,
                )?;
                let height = values[start..].iter().map(|c| c.height).max().unwrap_or(0) + 1;
                values.truncate(start);
                let entries = term.global_type_entries();
                let slice_key = (entries.as_ptr() as usize, entries.len());
                if !entries.is_empty() && !seen_global_slices.contains(&slice_key) {
                    merge_replay_globals(
                        &mut seen_globals,
                        entries,
                        &mut admission_remaining,
                        limits.maximum_nodes,
                        false,
                    )?;
                }
                let result = Replayed { term, height };
                memo.insert((Arc::as_ptr(&proof.node), environment), result.clone());
                // Safe against ABA because `result` (owning the `Arc` backing `slice_key`)
                // remains pinned inside `memo` for the entire lifetime of this replay.
                if slice_key.1 > 0 {
                    seen_global_slices.insert(slice_key);
                }
                values.push(result);
            }
        }
    }
    Ok(values.pop().expect("root replay result").term)
}

// Each rule is checked only after its children have independently replayed.
// This helper deliberately has no recursive proof calls.
#[allow(clippy::too_many_arguments)]
fn replay_node<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    seen_globals: &mut BTreeMap<G, CoreType>,
    imports: &[FrozenCheckedCore<G>],
    admitted_imports: &mut HashMap<usize, FrozenCheckedCore<G>>,
    foundation_cache: &mut HashMap<FoundationAxiomTag, FrozenCheckedCore<G>>,
    context: &CoreContext,
    hypotheses: &HypList<G>,
    derivation: &KernelDerivation<G>,
    children: &[Replayed<G>],
    pre_admitted: Option<ScopedCheckedCore<G>>,
    admission_remaining: &mut u64,
    node_limit: usize,
) -> Result<ScopedCheckedCore<G>, DerivationReplayError> {
    use DerivationNode::*;
    let at = |index: usize| &children[index].term;
    match derivation.node() {
        UseImportedFact(ix) => {
            let admitted = if let Some(cached) = admitted_imports.get(&ix.0) {
                // Re-verify distinct global bindings against `gt` (O(|globals|)) so a
                // non-deterministic `GlobalTyping` closure is still caught on repeat uses.
                let (res, after) =
                    counted_frozen_compatible_with_global_typing(*admission_remaining, gt, cached);
                *admission_remaining = after;
                match res {
                    Ok(()) => cached.clone(),
                    Err(CountedCoreFailure::StructuralWorkExhausted) => {
                        return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                    }
                    Err(CountedCoreFailure::OperationFailed(e)) => {
                        return Err(DerivationReplayError::ImportAdmissionFailed(e));
                    }
                }
            } else {
                let fact = imports
                    .get(ix.0)
                    .ok_or(DerivationReplayError::ImportOutOfRange(*ix))?;
                let (res, after) = fact.admit_with_budget(gt, *admission_remaining);
                *admission_remaining = after;
                let admitted = match res {
                    Ok(ok) => ok,
                    Err(CountedCoreFailure::StructuralWorkExhausted) => {
                        return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                    }
                    Err(CountedCoreFailure::OperationFailed(e)) => {
                        return Err(DerivationReplayError::ImportAdmissionFailed(e));
                    }
                };
                merge_replay_globals(
                    seen_globals,
                    admitted.global_type_entries(),
                    admission_remaining,
                    node_limit,
                    true,
                )?;
                admitted_imports.insert(ix.0, admitted.clone());
                admitted
            };
            if *admitted.core_type() != CoreType::Prop {
                return Err(DerivationReplayError::SemanticsError(
                    KernelSemanticsError::ExpectedProposition(admitted.core_type().clone()),
                ));
            }
            Ok(admitted.embed_in_context(context.clone()))
        }
        UseLocalHypothesis(ix) => {
            let (hyp, hyp_ctx_len) = hypotheses
                .get_budgeted(ix.0, admission_remaining, node_limit)?
                .ok_or(DerivationReplayError::HypothesisOutOfRange(*ix))?;
            let delta = context.len().saturating_sub(hyp_ctx_len);
            let admitted = if delta == 0 {
                admit_scoped_in_context(
                    gt,
                    seen_globals,
                    context,
                    hyp,
                    admission_remaining,
                    node_limit,
                )?
            } else {
                let mut tail_ctx = context.clone();
                for _ in 0..delta {
                    if *admission_remaining == 0 {
                        return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                    }
                    *admission_remaining -= 1;
                    let Some((_, rest)) = tail_ctx.uncons() else {
                        return Err(DerivationReplayError::SemanticsError(
                            KernelSemanticsError::ContextMismatch(
                                context.clone(),
                                hyp.context().clone(),
                            ),
                        ));
                    };
                    tail_ctx = rest;
                }
                let mut charge_ctx = || -> Result<(), DerivationReplayError> {
                    if *admission_remaining == 0 {
                        return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                    }
                    *admission_remaining -= 1;
                    Ok(())
                };
                if !tail_ctx.counted_eq_with(hyp.context(), &mut charge_ctx)? {
                    let prefix: Vec<CoreType> = context.iter().take(delta).cloned().collect();
                    let mut weakened_ctx = hyp.context().clone();
                    for ty in prefix.into_iter().rev() {
                        weakened_ctx = weakened_ctx.push(ty);
                    }
                    return Err(DerivationReplayError::SemanticsError(
                        KernelSemanticsError::ContextMismatch(context.clone(), weakened_ctx),
                    ));
                }
                // Meter & admit the original hypothesis DAG once, then weaken into
                // `context` via `counted_shift_scoped_core_into` without re-inferring
                // the shifted term (`R13-G7-P2-9`).
                let admitted_hyp = admit_scoped_in_context(
                    gt,
                    seen_globals,
                    hyp.context(),
                    hyp,
                    admission_remaining,
                    node_limit,
                )?;
                let (shifted_res, after_shift) =
                    counted_shift_scoped_core_into(*admission_remaining, context, &admitted_hyp);
                *admission_remaining = after_shift;
                let checked = match shifted_res {
                    Ok(Some(ok)) => ok,
                    Ok(None) => {
                        return Err(DerivationReplayError::SemanticsError(
                            KernelSemanticsError::ContextMismatch(
                                context.clone(),
                                hyp.context().clone(),
                            ),
                        ));
                    }
                    Err(CountedCoreFailure::StructuralWorkExhausted) => {
                        return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
                    }
                    Err(CountedCoreFailure::OperationFailed(never)) => match never {},
                };
                checked
            };
            if *admitted.core_type() != CoreType::Prop {
                return Err(DerivationReplayError::SemanticsError(
                    KernelSemanticsError::ExpectedProposition(admitted.core_type().clone()),
                ));
            }
            Ok(admitted)
        }
        UseFoundationFact(tag) => {
            let axiom = foundation_cache
                .entry(*tag)
                .or_insert_with(|| foundation.axiom_frozen(*tag).eliminate_void::<G>());
            Ok(axiom.clone().embed_in_context(context.clone()))
        }
        TruthIntroduction => {
            let (res, after) = counted_truth_introduction(gt, *admission_remaining, context);
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        NegationIntroduction(premise, _) => {
            let p = match pre_admitted {
                Some(p) => p,
                None => admit_scoped_in_context(
                    gt,
                    seen_globals,
                    context,
                    premise,
                    admission_remaining,
                    node_limit,
                )?,
            };
            map_counted_sem(
                negation_introduction_budgeted(gt, &mut Some(admission_remaining), &p, at(0)),
                node_limit,
            )
        }
        NegationElimination(_, _) => map_counted_sem(
            negation_elimination_budgeted(gt, &mut Some(admission_remaining), at(0), at(1)),
            node_limit,
        ),
        ConjunctionIntroduction(_, _) => {
            let (res, after) = counted_conjunction_introduction(*admission_remaining, at(0), at(1));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ConjunctionLeftElimination(_) => {
            conjunction_left_elimination(at(0)).map_err(DerivationReplayError::SemanticsError)
        }
        ConjunctionRightElimination(_) => {
            conjunction_right_elimination(at(0)).map_err(DerivationReplayError::SemanticsError)
        }
        DisjunctionLeftIntroduction(_, right) => {
            let r = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                right,
                admission_remaining,
                node_limit,
            )?;
            map_counted_sem(
                disjunction_left_introduction_budgeted(
                    gt,
                    &mut Some(admission_remaining),
                    at(0),
                    &r,
                ),
                node_limit,
            )
        }
        DisjunctionRightIntroduction(left, _) => {
            let l = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                left,
                admission_remaining,
                node_limit,
            )?;
            map_counted_sem(
                disjunction_right_introduction_budgeted(
                    gt,
                    &mut Some(admission_remaining),
                    &l,
                    at(0),
                ),
                node_limit,
            )
        }
        DisjunctionElimination(_, _, _) => map_counted_sem(
            disjunction_elimination_budgeted(
                gt,
                &mut Some(admission_remaining),
                at(0),
                at(1),
                at(2),
            ),
            node_limit,
        ),
        ExistentialIntroduction(witness, body, _) => {
            let w = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                witness,
                admission_remaining,
                node_limit,
            )?;
            let b = admit_scoped_in_context(
                gt,
                seen_globals,
                &context.push(w.core_type().clone()),
                body,
                admission_remaining,
                node_limit,
            )?;
            let (res, after) =
                counted_existential_introduction(gt, *admission_remaining, &w, &b, at(0));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ExistentialElimination(_, result, _) => {
            let r = match pre_admitted {
                Some(r) => r,
                None => admit_scoped_in_context(
                    gt,
                    seen_globals,
                    context,
                    result,
                    admission_remaining,
                    node_limit,
                )?,
            };
            let (res, after) =
                counted_existential_elimination(gt, *admission_remaining, at(0), &r, at(1));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ImplicationElimination(_, _) => {
            let (res, after) = counted_implication_elimination(*admission_remaining, at(0), at(1));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ForallElimination(_, argument) => {
            let a = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                argument,
                admission_remaining,
                node_limit,
            )?;
            let (res, after) = counted_forall_elimination(*admission_remaining, at(0), &a);
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        FalsumElimination(_, goal) => {
            let g = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                goal,
                admission_remaining,
                node_limit,
            )?;
            let (res, after) = counted_falsum_elimination(*admission_remaining, at(0), &g);
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ImplicationIntroduction(premise, _) => {
            let p = match pre_admitted {
                Some(p) => p,
                None => admit_scoped_in_context(
                    gt,
                    seen_globals,
                    context,
                    premise,
                    admission_remaining,
                    node_limit,
                )?,
            };
            let (res, after) = counted_implication_introduction(*admission_remaining, &p, at(0));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ForallIntroduction(ty, _) => map_counted_sem(
            forall_introduction_budgeted(gt, &mut Some(admission_remaining), ty.clone(), at(0)),
            node_limit,
        ),
        ConvertJudgement(_, target, cost) => {
            let target = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                target,
                admission_remaining,
                node_limit,
            )?;
            let cost_units = cost.amount();
            if cost_units > *admission_remaining {
                return Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit });
            }
            *admission_remaining -= cost_units;
            match replay_stored_conversion_with_admission_budget(
                gt,
                *cost,
                at(0),
                &target,
                admission_remaining,
            ) {
                Ok(ConversionDecision::Convertible) => {
                    let (merged_res, after) = felix_core::counted_scoped_with_merged_globals(
                        *admission_remaining,
                        &target,
                        &[at(0)],
                    );
                    *admission_remaining = after;
                    match merged_res {
                        Ok(merged) => Ok(merged),
                        Err(CountedCoreFailure::StructuralWorkExhausted) => {
                            Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit })
                        }
                        Err(CountedCoreFailure::OperationFailed(e)) => {
                            Err(DerivationReplayError::TermAdmissionFailed(e))
                        }
                    }
                }
                Ok(ConversionDecision::NotConvertible) => {
                    Err(DerivationReplayError::ConversionReplayFailed(
                        ConversionFailure::InvariantFailure(
                            crate::conversion::ConversionInternalError::WitnessReplayMismatch,
                        ),
                    ))
                }
                Err(ReplayConversionFailure::AdmissionBudgetExhausted) => {
                    Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit })
                }
                Err(ReplayConversionFailure::Conversion(e)) => {
                    Err(DerivationReplayError::ConversionReplayFailed(e))
                }
            }
        }
        EqualityReflexivity(term) => {
            let t = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                term,
                admission_remaining,
                node_limit,
            )?;
            let (res, after) = counted_equality_reflexivity(*admission_remaining, &t);
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        EqualityCongruenceApplication(_, _) => {
            let (res, after) =
                counted_equality_congruence_application(*admission_remaining, at(0), at(1));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        EqualityCongruenceLambda(ty, _) => {
            let (res, after) =
                counted_equality_congruence_lambda(*admission_remaining, ty.clone(), at(0));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        EqualityModusPonens(_, _) => {
            let (res, after) = counted_equality_modus_ponens(*admission_remaining, at(0), at(1));
            *admission_remaining = after;
            map_counted_sem(res, node_limit)
        }
        ApplySetLfpBound(domain, operator) => {
            let d = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                domain,
                admission_remaining,
                node_limit,
            )?;
            let o = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                operator,
                admission_remaining,
                node_limit,
            )?;
            map_counted_lfp(
                set_lfp_bound_budgeted(foundation, gt, &mut Some(admission_remaining), &d, &o),
                node_limit,
            )
        }
        ApplySetLfpLeast(domain, operator, candidate, _, _) => {
            let d = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                domain,
                admission_remaining,
                node_limit,
            )?;
            let o = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                operator,
                admission_remaining,
                node_limit,
            )?;
            let c = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                candidate,
                admission_remaining,
                node_limit,
            )?;
            map_counted_lfp(
                set_lfp_least_budgeted(
                    foundation,
                    gt,
                    &mut Some(admission_remaining),
                    &d,
                    &o,
                    &c,
                    at(0),
                    at(1),
                ),
                node_limit,
            )
        }
        ApplySetLfpFixed(domain, operator, _) => {
            let d = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                domain,
                admission_remaining,
                node_limit,
            )?;
            let o = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                operator,
                admission_remaining,
                node_limit,
            )?;
            map_counted_lfp(
                set_lfp_fixed_budgeted(
                    foundation,
                    gt,
                    &mut Some(admission_remaining),
                    &d,
                    &o,
                    at(0),
                ),
                node_limit,
            )
        }
        ApplySetLfpInduct(domain, operator, predicate, element, _, _, _) => {
            let d = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                domain,
                admission_remaining,
                node_limit,
            )?;
            let o = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                operator,
                admission_remaining,
                node_limit,
            )?;
            let p = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                predicate,
                admission_remaining,
                node_limit,
            )?;
            let e = admit_scoped_in_context(
                gt,
                seen_globals,
                context,
                element,
                admission_remaining,
                node_limit,
            )?;
            map_counted_lfp(
                set_lfp_induct_budgeted(
                    foundation,
                    gt,
                    &mut Some(admission_remaining),
                    &d,
                    &o,
                    &p,
                    &e,
                    at(0),
                    at(1),
                    at(2),
                ),
                node_limit,
            )
        }
    }
}

fn map_counted_sem<T>(
    res: Result<T, CountedCoreFailure<KernelSemanticsError>>,
    node_limit: usize,
) -> Result<T, DerivationReplayError> {
    match res {
        Ok(v) => Ok(v),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit })
        }
        Err(CountedCoreFailure::OperationFailed(e)) => {
            Err(DerivationReplayError::SemanticsError(e))
        }
    }
}

fn map_counted_lfp<T>(
    res: Result<T, CountedCoreFailure<SetLfpRuleError>>,
    node_limit: usize,
) -> Result<T, DerivationReplayError> {
    match res {
        Ok(v) => Ok(v),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            Err(DerivationReplayError::NodeLimitExceeded { limit: node_limit })
        }
        Err(CountedCoreFailure::OperationFailed(e)) => Err(DerivationReplayError::SetLfpError(e)),
    }
}

/// Replay a closed proof with production resource limits and check its goal.
pub fn replay_closed_derivation<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    imports: &[FrozenCheckedCore<G>],
    derivation: &KernelDerivation<G>,
    expected_goal: &FrozenCheckedCore<G>,
) -> Result<FrozenCheckedCore<G>, DerivationReplayError> {
    replay_closed_derivation_with_limits(
        foundation,
        gt,
        imports,
        derivation,
        expected_goal,
        KernelReplayLimits::default(),
    )
}

pub fn replay_closed_derivation_with_limits<G: Clone + Ord>(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<G>,
    imports: &[FrozenCheckedCore<G>],
    derivation: &KernelDerivation<G>,
    expected_goal: &FrozenCheckedCore<G>,
    limits: KernelReplayLimits,
) -> Result<FrozenCheckedCore<G>, DerivationReplayError> {
    let scoped = replay_derivation_with_limits(
        foundation,
        gt,
        imports,
        &CoreContext::empty(),
        &[],
        derivation,
        limits,
    )?;
    let closed = scoped.close().ok_or(DerivationReplayError::GoalMismatch)?;
    let mut goal_budget = admission_budget_for_limits(limits);
    let mut charge_goal = || -> Result<(), DerivationReplayError> {
        if goal_budget == 0 {
            return Err(DerivationReplayError::NodeLimitExceeded {
                limit: limits.maximum_nodes,
            });
        }
        goal_budget -= 1;
        Ok(())
    };
    let same_goal = closed
        .core_type()
        .counted_eq_with(expected_goal.core_type(), &mut charge_goal)?
        && closed
            .term()
            .counted_eq_with(expected_goal.term(), &mut charge_goal)?;
    if same_goal {
        let (compat_res, after_compat) =
            counted_frozen_compatible_with_global_typing(goal_budget, gt, expected_goal);
        goal_budget = after_compat;
        match compat_res {
            Ok(()) => {}
            Err(CountedCoreFailure::StructuralWorkExhausted) => {
                return Err(DerivationReplayError::NodeLimitExceeded {
                    limit: limits.maximum_nodes,
                });
            }
            Err(CountedCoreFailure::OperationFailed(e)) => {
                return Err(DerivationReplayError::TermAdmissionFailed(e));
            }
        }
        let (pair_res, _) =
            counted_frozen_global_types_compatible(goal_budget, &closed, expected_goal);
        match pair_res {
            Ok(()) => return Ok(closed),
            Err(CountedCoreFailure::StructuralWorkExhausted) => {
                return Err(DerivationReplayError::NodeLimitExceeded {
                    limit: limits.maximum_nodes,
                });
            }
            Err(CountedCoreFailure::OperationFailed(e)) => {
                return Err(DerivationReplayError::TermAdmissionFailed(e));
            }
        }
    }
    // Check `expected_goal` under `gt` only after bounded replay completes (and using
    // budgeted DAG-memoized inference) so ill-typed forged goals still report
    // `TermAdmissionFailed` while oversized goals cannot bypass `limits`.
    let (res, _) = expected_goal.admit_with_budget(gt, goal_budget);
    match res {
        Ok(_) => Err(DerivationReplayError::GoalMismatch),
        Err(CountedCoreFailure::StructuralWorkExhausted) => {
            Err(DerivationReplayError::NodeLimitExceeded {
                limit: limits.maximum_nodes,
            })
        }
        Err(CountedCoreFailure::OperationFailed(e)) => {
            Err(DerivationReplayError::TermAdmissionFailed(e))
        }
    }
}
