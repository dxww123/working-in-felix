//! Kernel proof reconstruction helpers (`felix-solver` -> `felix-kernel`).
//!
//! Every proof produced by `felix-solver` must pass through `felix-kernel`
//! constructors here. A bug in any search engine can only cause reconstruction
//! to return `Err(ReconstructError)` and leave a goal unresolved, never
//! admit an unsound theorem.

mod classical;
#[cfg(test)]
mod tests;

use std::cell::Cell;
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use felix_core::{CanonicalTerm, CoreCheckError, CoreType, FoundationAxiomTag, ScopedCheckedCore};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    conversion_proof, disjunction_elimination_proof, disjunction_left_proof,
    disjunction_right_proof, double_negation_elimination_proof,
    equality_congruence_application_proof, equality_congruence_lambda_proof,
    equality_modus_ponens_proof, equality_reflexivity_proof, existential_elimination_proof,
    existential_introduction_proof, falsum_elimination_proof, forall_elimination_proof,
    forall_introduction_proof, foundation_proof, hypothesis_proof, implication_elimination_proof,
    implication_introduction_proof, imported_proof, negation_elimination_proof,
    negation_introduction_proof, truth_introduction_proof, BuiltProof, ConversionFailure,
    HypothesisIx, ImportIx, KernelReplayLimits, KernelSemanticsError, ProofBuildError,
    ProofContext,
};

use crate::{IncompleteReason, PremiseSource, RejectionReason, SolverPremise};

/// Failure during kernel proof reconstruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReconstructError {
    ProofNodeLimitExceeded,
    PremiseOutOfRange(usize),
    CoreCheck,
    Kernel(ProofBuildError),
    /// A nested engine has already classified this integrity failure.
    Rejected(RejectionReason),
}

impl ReconstructError {
    /// Losing a candidate to a local limit allows another attempt. Invalid
    /// evidence must terminate the request even if another proof is available.
    pub const fn reason(&self) -> IncompleteReason {
        match self {
            Self::ProofNodeLimitExceeded | Self::CoreCheck => IncompleteReason::ReconstructionLimit,
            Self::PremiseOutOfRange(_) => IncompleteReason::Rejected(RejectionReason::Premise),
            Self::Kernel(
                ProofBuildError::ConversionFailed(
                    ConversionFailure::LimitExhausted(_)
                    | ConversionFailure::CheckedRecoveryFailure(
                        CoreCheckError::StructuralLimitExceeded,
                    ),
                )
                | ProofBuildError::Semantics(KernelSemanticsError::ConclusionIllTyped(
                    CoreCheckError::StructuralLimitExceeded,
                )),
            ) => IncompleteReason::ReconstructionLimit,
            Self::Kernel(_) => IncompleteReason::Rejected(RejectionReason::Kernel),
            Self::Rejected(reason) => IncompleteReason::Rejected(*reason),
        }
    }
}

impl From<ProofBuildError> for ReconstructError {
    fn from(err: ProofBuildError) -> Self {
        Self::Kernel(err)
    }
}

/// A speculative branch owns exactly the suffix after its checkpoint.
/// Work is tracked separately and is never refunded.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Checkpoint {
    imports: usize,
    nodes: usize,
}

#[derive(Clone, Copy, Debug)]
struct VerifiedReplay {
    at_nodes: usize,
    max_extra_nodes: usize,
}

/// Bounded kernel-proof builder that tracks premise imports on demand.
///
/// Only premises actually referenced in the reconstructed derivation are
/// assigned an `ImportIx` (starting from `import_base`), keeping the caller's
/// `auto_imports` minimal and preserving exact dependency/escape provenance.
#[derive(Clone, Debug)]
pub struct ProofReconstructor<'a, G> {
    ctx: &'a ProofContext<G>,
    premises: &'a [SolverPremise<'a, G>],
    import_base: usize,
    max_proof_nodes: usize,
    proof_nodes: usize,
    /// Maps caller premise index -> assigned local offset in `used_premises`.
    assigned_imports: HashMap<usize, usize>,
    /// Ordered caller premise indices that must be pushed to `auto_imports`.
    used_premises: Vec<usize>,
    /// Optional projection from local view premise indices -> root `premises` indices
    /// (for nested subgoals evaluated over a filtered premise subset).
    premise_map: Option<Arc<Vec<usize>>>,
    /// Optional local view premise slice corresponding 1-to-1 with `premise_map`, so
    /// engines that inspect `rec.premises()` see the filtered view while `use_premise_in`
    /// and replay verification stay rooted at `self.premises`.
    view_premises: Option<&'a [SolverPremise<'a, G>]>,
    /// Exact-context leaf sharing for `self.ctx` so repeated references share one
    /// `Arc<DerivationNode>` and hit `felix-kernel` `(Arc::as_ptr, env)` replay memoization.
    cached_root_premises: HashMap<usize, BuiltProof<G>>,
    cached_root_foundations: HashMap<FoundationAxiomTag, BuiltProof<G>>,
    cached_root_truth: Option<BuiltProof<G>>,
    /// Tracks whether `verify_replay_limits_in` already verified the derivation with
    /// known headroom, avoiding a redundant second full kernel replay in `Pass::try_proof`.
    verified_replay: Cell<Option<VerifiedReplay>>,
    /// An integrity failure belongs to the entire reconstruction attempt.
    /// Clones share it, even when a speculative branch rolls back its nodes.
    rejected: Arc<OnceLock<RejectionReason>>,
}

impl<'a, G: Clone + Ord> ProofReconstructor<'a, G> {
    pub fn new(
        ctx: &'a ProofContext<G>,
        premises: &'a [SolverPremise<'a, G>],
        import_base: usize,
        max_proof_nodes: usize,
    ) -> Self {
        Self {
            ctx,
            premises,
            import_base,
            max_proof_nodes,
            proof_nodes: 0,
            assigned_imports: HashMap::new(),
            used_premises: Vec::new(),
            premise_map: None,
            view_premises: None,
            cached_root_premises: HashMap::new(),
            cached_root_foundations: HashMap::new(),
            cached_root_truth: None,
            verified_replay: Cell::new(None),
            rejected: Arc::new(OnceLock::new()),
        }
    }

    fn is_exact_root_ctx(&self, sub_ctx: &ProofContext<G>) -> bool {
        std::ptr::eq(sub_ctx, self.ctx)
            || (sub_ctx.types() == self.ctx.types()
                && sub_ctx.hypotheses().len() == self.ctx.hypotheses().len()
                && sub_ctx.hypotheses() == self.ctx.hypotheses())
    }

    pub(crate) fn assigned_imports(&self) -> &HashMap<usize, usize> {
        &self.assigned_imports
    }

    pub(crate) fn used_premises_slice(&self) -> &[usize] {
        &self.used_premises
    }

    pub(crate) fn matches_root_premises(&self, prems_addr: usize, prems_len: usize) -> bool {
        self.premises.as_ptr() as usize == prems_addr && self.premises.len() == prems_len
    }

    /// Seed a fresh root reconstructor (or subset reconstructor rooted at the same
    /// `premises` slice) from a shared monotonic import table.
    pub(crate) fn seed_imports(
        &mut self,
        assigned_imports: HashMap<usize, usize>,
        used_premises: Vec<usize>,
    ) {
        debug_assert!(self.used_premises.is_empty());
        self.assigned_imports = assigned_imports;
        self.used_premises = used_premises;
        self.cached_root_premises.clear();
        self.verified_replay.set(None);
    }

    /// Account for nodes of a cached root subproof whose imports are already present in `self`.
    pub(crate) fn charge_cached_nodes(&mut self, nodes: usize) -> Result<(), ReconstructError> {
        if let Some(&why) = self.rejected.get() {
            return Err(ReconstructError::Rejected(why));
        }
        let next = self.proof_nodes.saturating_add(nodes);
        if next > self.max_proof_nodes {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        self.proof_nodes = next;
        self.verified_replay.set(None);
        Ok(())
    }

    pub(crate) fn replay_already_verified(&self) -> bool {
        let Some(v) = self.verified_replay.get() else {
            return false;
        };
        if v.max_extra_nodes == 0 {
            self.proof_nodes == v.at_nodes
        } else {
            self.proof_nodes <= 120_000
                && self.proof_nodes >= v.at_nodes
                && self.proof_nodes - v.at_nodes <= v.max_extra_nodes
        }
    }

    pub fn ctx(&self) -> &'a ProofContext<G> {
        self.ctx
    }

    pub fn premises(&self) -> &'a [SolverPremise<'a, G>] {
        if let Some(view) = self.view_premises {
            return view;
        }
        debug_assert!(
            self.premise_map.is_none(),
            "ProofReconstructor::premises() cannot be indexed directly under with_premise_subset"
        );
        self.premises
    }

    pub(crate) fn import_base(&self) -> usize {
        self.import_base
    }

    /// New imports are assigned consecutively. A failed branch can discard
    /// its suffix without copying a whole premise map or refunding any work.
    pub(crate) fn import_mark(&self) -> usize {
        self.used_premises.len()
    }

    pub(crate) fn rollback_imports(&mut self, mark: usize) {
        for i in self.used_premises.drain(mark..) {
            self.assigned_imports.remove(&i);
            self.cached_root_premises.remove(&i);
        }
    }

    pub(crate) fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            imports: self.import_mark(),
            nodes: self.proof_nodes,
        }
    }

    pub(crate) fn rollback(&mut self, mark: Checkpoint) {
        self.rollback_imports(mark.imports);
        self.proof_nodes = mark.nodes;
        self.verified_replay.set(None);
    }

    pub fn proof_nodes(&self) -> usize {
        self.proof_nodes
    }

    pub fn remaining_nodes(&self) -> usize {
        self.max_proof_nodes.saturating_sub(self.proof_nodes)
    }

    pub fn into_used_premises(self) -> Vec<usize> {
        self.used_premises
    }

    /// Fork a reconstructor scoped to an extended sub-context while preserving
    /// exact `assigned_imports`, `used_premises`, `proof_nodes`, and the shared
    /// `rejected` latch.
    pub(crate) fn with_context<'b>(&self, ctx: &'b ProofContext<G>) -> ProofReconstructor<'b, G>
    where
        'a: 'b,
    {
        ProofReconstructor {
            ctx,
            premises: self.premises,
            import_base: self.import_base,
            max_proof_nodes: self.max_proof_nodes,
            proof_nodes: self.proof_nodes,
            assigned_imports: self.assigned_imports.clone(),
            used_premises: self.used_premises.clone(),
            premise_map: self.premise_map.clone(),
            view_premises: self.view_premises,
            cached_root_premises: HashMap::new(),
            cached_root_foundations: HashMap::new(),
            cached_root_truth: None,
            verified_replay: Cell::new(None),
            rejected: Arc::clone(&self.rejected),
        }
    }

    /// Fork a reconstructor whose `use_premise_in` translates local subset indices through
    /// `subset_indices` directly into root `premises` / `used_premises` numbering.
    pub(crate) fn with_premise_subset(
        &self,
        subset_indices: &[usize],
    ) -> Result<ProofReconstructor<'a, G>, ReconstructError> {
        let mut mapped = Vec::with_capacity(subset_indices.len());
        for &local_ix in subset_indices {
            let orig_ix = match &self.premise_map {
                Some(parent) => *parent
                    .get(local_ix)
                    .ok_or_else(|| self.remember(ReconstructError::PremiseOutOfRange(local_ix)))?,
                None => {
                    if local_ix >= self.premises.len() {
                        return Err(self.remember(ReconstructError::PremiseOutOfRange(local_ix)));
                    }
                    local_ix
                }
            };
            mapped.push(orig_ix);
        }
        Ok(ProofReconstructor {
            ctx: self.ctx,
            premises: self.premises,
            import_base: self.import_base,
            max_proof_nodes: self.max_proof_nodes,
            proof_nodes: self.proof_nodes,
            assigned_imports: self.assigned_imports.clone(),
            used_premises: self.used_premises.clone(),
            premise_map: Some(Arc::new(mapped)),
            view_premises: None,
            cached_root_premises: HashMap::new(),
            cached_root_foundations: HashMap::new(),
            cached_root_truth: None,
            verified_replay: Cell::new(None),
            rejected: Arc::clone(&self.rejected),
        })
    }

    /// Like [`Self::with_premise_subset`], additionally binding `view_premises` so
    /// [`Self::premises`] exposes the filtered slice safely while imports and replay
    /// verification remain rooted at `self.premises`.
    pub(crate) fn with_premise_subset_view<'b>(
        &self,
        subset_indices: &[usize],
        view_premises: &'b [SolverPremise<'b, G>],
    ) -> Result<ProofReconstructor<'b, G>, ReconstructError>
    where
        'a: 'b,
    {
        if subset_indices.len() != view_premises.len() {
            return Err(self.remember(ReconstructError::PremiseOutOfRange(subset_indices.len())));
        }
        let mut mapped = Vec::with_capacity(subset_indices.len());
        for &local_ix in subset_indices {
            let orig_ix = match &self.premise_map {
                Some(parent) => *parent
                    .get(local_ix)
                    .ok_or_else(|| self.remember(ReconstructError::PremiseOutOfRange(local_ix)))?,
                None => {
                    if local_ix >= self.premises.len() {
                        return Err(self.remember(ReconstructError::PremiseOutOfRange(local_ix)));
                    }
                    local_ix
                }
            };
            mapped.push(orig_ix);
        }
        Ok(ProofReconstructor {
            ctx: self.ctx,
            premises: self.premises,
            import_base: self.import_base,
            max_proof_nodes: self.max_proof_nodes,
            proof_nodes: self.proof_nodes,
            assigned_imports: self.assigned_imports.clone(),
            used_premises: self.used_premises.clone(),
            premise_map: Some(Arc::new(mapped)),
            view_premises: Some(view_premises),
            cached_root_premises: HashMap::new(),
            cached_root_foundations: HashMap::new(),
            cached_root_truth: None,
            verified_replay: Cell::new(None),
            rejected: Arc::clone(&self.rejected),
        })
    }

    /// Commit proof nodes and lazily allocated imports from a [`Self::with_context`]
    /// or [`Self::with_premise_subset`] child back into the parent reconstructor.
    ///
    /// Precondition: the parent reconstructor must not have been mutated (no new imports
    /// or proof nodes allocated) between forking the child and committing it.
    pub(crate) fn commit_context_child(&mut self, child: ProofReconstructor<'_, G>) {
        self.proof_nodes = child.proof_nodes;
        self.assigned_imports = child.assigned_imports;
        self.used_premises = child.used_premises;
        self.cached_root_premises.clear();
        if self.verified_replay.get().is_none() && self.is_exact_root_ctx(child.ctx) {
            self.verified_replay.set(child.verified_replay.get());
        } else {
            self.verified_replay.set(None);
        }
    }

    pub(crate) fn verify_replay_limits_in(
        &self,
        target_ctx: &ProofContext<G>,
        proof: &BuiltProof<G>,
    ) -> Result<(), IncompleteReason> {
        if self.proof_nodes <= REPLAY_VERIFY_THRESHOLD {
            return Ok(());
        }
        let exact_root = self.is_exact_root_ctx(target_ctx);
        if exact_root && self.replay_already_verified() {
            return Ok(());
        }
        let headroom = verify_proof_replay_limits_inner(
            target_ctx,
            self.premises,
            self.import_base,
            &self.used_premises,
            proof,
            self.proof_nodes,
            !exact_root && self.proof_nodes <= 120_000,
        )?;
        if exact_root {
            self.verified_replay.set(Some(VerifiedReplay {
                at_nodes: self.proof_nodes,
                max_extra_nodes: 0,
            }));
        } else if headroom {
            self.verified_replay.set(Some(VerifiedReplay {
                at_nodes: self.proof_nodes,
                max_extra_nodes: 32,
            }));
        } else {
            self.verified_replay.set(None);
        }
        Ok(())
    }

    pub fn rejection(&self) -> Option<IncompleteReason> {
        self.rejected.get().copied().map(IncompleteReason::Rejected)
    }

    fn remember(&self, error: ReconstructError) -> ReconstructError {
        if let IncompleteReason::Rejected(why) = error.reason() {
            self.rejected.get_or_init(|| why);
        }
        error
    }

    fn kernel<T>(&self, result: Result<T, ProofBuildError>) -> Result<T, ReconstructError> {
        result.map_err(|error| self.remember(ReconstructError::Kernel(error)))
    }

    fn charge_node(&mut self) -> Result<(), ReconstructError> {
        if let Some(&why) = self.rejected.get() {
            return Err(ReconstructError::Rejected(why));
        }
        if self.proof_nodes >= self.max_proof_nodes {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        self.proof_nodes += 1;
        Ok(())
    }

    /// Reference local hypothesis `ix` in `self.ctx`.
    pub fn use_hypothesis(&mut self, ix: usize) -> Result<BuiltProof<G>, ReconstructError> {
        self.use_hypothesis_in(self.ctx, ix)
    }

    /// Reference local hypothesis `ix` in an arbitrary extended `sub_ctx`.
    pub fn use_hypothesis_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        ix: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(hypothesis_proof(sub_ctx, HypothesisIx(ix)))
    }

    /// Reference premise `premise_ix` from `problem.premises` in `self.ctx`.
    pub fn use_premise(&mut self, premise_ix: usize) -> Result<BuiltProof<G>, ReconstructError> {
        self.use_premise_in(self.ctx, premise_ix)
    }

    /// Reference premise `premise_ix` from `problem.premises` in `sub_ctx`.
    ///
    /// Foundation axioms are emitted directly via `foundation_proof` without
    /// consuming an `ImportIx`; ordinary facts allocate an `ImportIx` lazily.
    pub fn use_premise_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        premise_ix: usize,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        let orig_ix = match &self.premise_map {
            Some(map) => *map
                .get(premise_ix)
                .ok_or_else(|| self.remember(ReconstructError::PremiseOutOfRange(premise_ix)))?,
            None => premise_ix,
        };
        let prem = self
            .premises
            .get(orig_ix)
            .ok_or_else(|| self.remember(ReconstructError::PremiseOutOfRange(orig_ix)))?;
        let exact_root = self.is_exact_root_ctx(sub_ctx);
        match prem.source {
            PremiseSource::Foundation(tag) => {
                if exact_root {
                    Ok(self
                        .cached_root_foundations
                        .entry(tag)
                        .or_insert_with(|| foundation_proof(sub_ctx, tag))
                        .clone())
                } else {
                    Ok(foundation_proof(sub_ctx, tag))
                }
            }
            PremiseSource::Imported => {
                let slot = self
                    .assigned_imports
                    .get(&orig_ix)
                    .copied()
                    .unwrap_or(self.used_premises.len());
                let absolute = self
                    .import_base
                    .checked_add(slot)
                    .filter(|&ix| ix < usize::MAX)
                    .ok_or_else(|| {
                        self.remember(ReconstructError::PremiseOutOfRange(orig_ix))
                    })?;
                if slot == self.used_premises.len() {
                    self.used_premises.push(orig_ix);
                    self.assigned_imports.insert(orig_ix, slot);
                }
                if exact_root {
                    if let Some(cached) = self.cached_root_premises.get(&orig_ix) {
                        return Ok(cached.clone());
                    }
                    let pf = imported_proof(sub_ctx, ImportIx(absolute), prem.fact);
                    self.cached_root_premises.insert(orig_ix, pf.clone());
                    Ok(pf)
                } else {
                    Ok(imported_proof(sub_ctx, ImportIx(absolute), prem.fact))
                }
            }
        }
    }

    /// Reference an arbitrary foundation axiom directly via `felix-kernel`.
    pub fn use_foundation(
        &mut self,
        tag: FoundationAxiomTag,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.use_foundation_in(self.ctx, tag)
    }

    /// Reference an arbitrary foundation axiom in `sub_ctx`.
    pub fn use_foundation_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        tag: FoundationAxiomTag,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        if self.is_exact_root_ctx(sub_ctx) {
            Ok(self
                .cached_root_foundations
                .entry(tag)
                .or_insert_with(|| foundation_proof(sub_ctx, tag))
                .clone())
        } else {
            Ok(foundation_proof(sub_ctx, tag))
        }
    }

    /// Prove `True` in `self.ctx`.
    pub fn prove_truth(&mut self) -> Result<BuiltProof<G>, ReconstructError> {
        self.prove_truth_in(self.ctx)
    }

    /// Prove `True` in `sub_ctx`.
    pub fn prove_truth_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        if self.is_exact_root_ctx(sub_ctx) {
            if let Some(cached) = &self.cached_root_truth {
                return Ok(cached.clone());
            }
            let pf = self.kernel(truth_introduction_proof(sub_ctx))?;
            self.cached_root_truth = Some(pf.clone());
            Ok(pf)
        } else {
            self.kernel(truth_introduction_proof(sub_ctx))
        }
    }

    /// Prove `t = t` for a scoped term `t`.
    pub fn prove_refl(
        &mut self,
        term: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(equality_reflexivity_proof(term.clone()))
    }

    /// Derive `f a = g b` from `f = g` and `a = b`.
    pub fn prove_cong_app(
        &mut self,
        f_eq: BuiltProof<G>,
        a_eq: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(equality_congruence_application_proof(f_eq, a_eq))
    }

    /// Derive `Q` from `P =_Prop Q` and `P`.
    pub fn prove_eq_mp(
        &mut self,
        eq_proof: BuiltProof<G>,
        premise: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(equality_modus_ponens_proof(eq_proof, premise))
    }

    /// Derive `rhs = lhs` from `lhs = rhs` in `self.ctx`.
    pub fn prove_symm(
        &mut self,
        eq_proof: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.prove_symm_in(self.ctx, eq_proof)
    }

    /// Derive `rhs = lhs` from `lhs = rhs` in `sub_ctx`.
    pub fn prove_symm_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        eq_proof: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let (ty, lhs, rhs) = match eq_proof.statement().term() {
            CanonicalTerm::Eq(ty, lhs, rhs) => {
                (ty.clone(), lhs.as_ref().clone(), rhs.as_ref().clone())
            }
            _ => return Err(ReconstructError::CoreCheck),
        };
        if lhs == rhs {
            return Ok(eq_proof);
        }
        let lhs_scoped = sub_ctx
            .scoped_term(&lhs)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let shifted_lhs = felix_core::shift_canonical(1, 0, &lhs);
        let pred_body = CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(CanonicalTerm::Bound(0)),
            Arc::new(shifted_lhs),
        );
        let lhs_refl = self.prove_refl(&lhs_scoped)?;
        let target = CanonicalTerm::Eq(ty, Arc::new(rhs), Arc::new(lhs));
        self.prove_subst_eq_in(sub_ctx, lhs_refl, eq_proof, &pred_body, &target)
    }

    /// Derive `a = c` from `a = b` and `b = c` in `self.ctx`.
    pub fn prove_trans(
        &mut self,
        ab: BuiltProof<G>,
        bc: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.prove_trans_in(self.ctx, ab, bc)
    }

    /// Derive `a = c` from `a = b` and `b = c` in `sub_ctx`.
    pub fn prove_trans_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        ab: BuiltProof<G>,
        bc: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let (ty, a, b, c) = match (ab.statement().term(), bc.statement().term()) {
            (CanonicalTerm::Eq(ty1, a, b1), CanonicalTerm::Eq(ty2, b2, c))
                if ty1 == ty2 && b1 == b2 =>
            {
                (
                    ty1.clone(),
                    a.as_ref().clone(),
                    b1.as_ref().clone(),
                    c.as_ref().clone(),
                )
            }
            _ => return Err(ReconstructError::CoreCheck),
        };
        if a == b {
            return Ok(bc);
        }
        if b == c {
            return Ok(ab);
        }
        let shifted_a = felix_core::shift_canonical(1, 0, &a);
        let pred_body = CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(shifted_a),
            Arc::new(CanonicalTerm::Bound(0)),
        );
        let target = CanonicalTerm::Eq(ty, Arc::new(a), Arc::new(c));
        self.prove_subst_eq_in(sub_ctx, ab, bc, &pred_body, &target)
    }

    /// Derive `(λx:ty. lhs) = (λx:ty. rhs)` from `body_eq : lhs = rhs` proved under `extend_binder(ty)`.
    pub fn prove_cong_lam(
        &mut self,
        binder_type: CoreType,
        body_eq: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(equality_congruence_lambda_proof(binder_type, body_eq))
    }

    /// Derive `lhs =_{fun_ty} rhs` in `sub_ctx` from `pointwise_eq : (shift(lhs) @ Bound(0)) = (shift(rhs) @ Bound(0))`
    /// proved in `sub_ctx.extend_binder(dom_ty)`, using `EqualityCongruenceLambda` + native βη conversion.
    pub fn prove_fun_ext_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        dom_ty: CoreType,
        fun_ty: CoreType,
        lhs: &CanonicalTerm<G>,
        rhs: &CanonicalTerm<G>,
        pointwise_eq: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let lam_eq = self.prove_cong_lam(dom_ty, pointwise_eq)?;
        let target_eq = CanonicalTerm::Eq(fun_ty, Arc::new(lhs.clone()), Arc::new(rhs.clone()));
        let target_sc = sub_ctx
            .scoped_term(&target_eq)
            .map_err(|_| ReconstructError::CoreCheck)?;
        self.prove_convert_in(sub_ctx, lam_eq, &target_sc)
    }

    /// Universal Leibniz equality substitution in `sub_ctx`.
    ///
    /// Given:
    /// - `prop_proof`: proof of `P[lhs]`
    /// - `eq_proof`: proof of `lhs =_{ty} rhs`
    /// - `pred_body_with_b0`: body `P[Bound(0)]` with outer indices shifted by `+1`
    /// - `target_prop`: `P[rhs]`
    ///
    /// Returns a kernel proof of `P[rhs]`.
    pub fn prove_subst_eq_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        prop_proof: BuiltProof<G>,
        eq_proof: BuiltProof<G>,
        pred_body_with_b0: &CanonicalTerm<G>,
        target_prop: &CanonicalTerm<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if prop_proof.statement().term() == target_prop {
            return Ok(prop_proof);
        }
        let (ty, lhs) = match eq_proof.statement().term() {
            CanonicalTerm::Eq(ty, lhs, _) => (ty.clone(), lhs.as_ref().clone()),
            _ => return Err(ReconstructError::CoreCheck),
        };
        let pred_term = CanonicalTerm::Lam(ty, Arc::new(pred_body_with_b0.clone()));
        let pred_scoped = sub_ctx
            .scoped_term(&pred_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let pred_refl = self.prove_refl(&pred_scoped)?;
        let cong = self.prove_cong_app(pred_refl, eq_proof)?;
        let pred_lhs_scoped = sub_ctx
            .scoped_term(&CanonicalTerm::App(Arc::new(pred_term), Arc::new(lhs)))
            .map_err(|_| ReconstructError::CoreCheck)?;
        let converted_lhs = self.prove_convert_in(sub_ctx, prop_proof, &pred_lhs_scoped)?;
        let pred_rhs_proof = self.prove_eq_mp(cong, converted_lhs)?;
        let target_scoped = sub_ctx
            .scoped_term(target_prop)
            .map_err(|_| ReconstructError::CoreCheck)?;
        self.prove_convert_in(sub_ctx, pred_rhs_proof, &target_scoped)
    }

    /// Derive `goal` from contradictory proofs `p` and `¬p` in `self.ctx`.
    pub fn prove_from_contradiction(
        &mut self,
        pos: BuiltProof<G>,
        neg: BuiltProof<G>,
        goal: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.prove_from_contradiction_in(self.ctx, pos, neg, goal)
    }

    /// Derive `goal` from contradictory proofs `p` and `¬p` in `sub_ctx`.
    pub fn prove_from_contradiction_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        pos: BuiltProof<G>,
        neg: BuiltProof<G>,
        goal: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let falsum = self.prove_not_elim_in(sub_ctx, pos, neg)?;
        if *goal.term() == CanonicalTerm::Falsum {
            return Ok(falsum);
        }
        self.prove_ex_falso(falsum, goal)
    }

    /// Derive `goal` from a proof of `False`.
    pub fn prove_ex_falso(
        &mut self,
        falsum: BuiltProof<G>,
        goal: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if *goal.term() == CanonicalTerm::Falsum {
            return Ok(falsum);
        }
        self.charge_node()?;
        self.kernel(falsum_elimination_proof(falsum, goal.clone()))
    }

    /// Derive `False` from `pos : P` and `neg : ¬P` in `sub_ctx`.
    pub fn prove_not_elim_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        pos: BuiltProof<G>,
        neg: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(negation_elimination_proof(sub_ctx, pos, neg))
    }

    /// Derive `¬premise` in `sub_ctx` from `falsum_proof` derived in `sub_ctx.extend_hypothesis(premise)`.
    pub fn prove_not_intro_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        premise: ScopedCheckedCore<G>,
        falsum_proof: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(negation_introduction_proof(sub_ctx, premise, falsum_proof))
    }

    /// Derive `prop` from `¬¬prop` in `sub_ctx`.
    pub fn prove_dne_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        prop: ScopedCheckedCore<G>,
        double_neg: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.charge_node()?;
        self.charge_node()?;
        self.kernel(double_negation_elimination_proof(sub_ctx, prop, double_neg))
    }

    /// Classical proof by contradiction in `sub_ctx`:
    /// given `falsum_under_not_goal` proved in `sub_ctx.extend_hypothesis(¬goal)`,
    /// returns a proof of `goal` in `sub_ctx`.
    pub fn prove_by_contradiction_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        falsum_under_not_goal: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let not_goal = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(goal.term().clone())))
            .map_err(|_| ReconstructError::CoreCheck)?;
        if *goal.term() == CanonicalTerm::Falsum {
            let ctx_bot = sub_ctx.extend_hypothesis(goal.clone());
            let h_bot = self.use_hypothesis_in(&ctx_bot, 0)?;
            let not_bot = self.prove_not_intro_in(sub_ctx, goal.clone(), h_bot)?;
            let imp = self.prove_imp_intro(not_goal, falsum_under_not_goal)?;
            return self.prove_imp_elim(imp, not_bot);
        }
        let double_neg = self.prove_not_intro_in(sub_ctx, not_goal, falsum_under_not_goal)?;
        self.prove_dne_in(sub_ctx, goal.clone(), double_neg)
    }

    /// Derive `A ∧ B` from `left : A` and `right : B`.
    pub fn prove_and_intro(
        &mut self,
        left: BuiltProof<G>,
        right: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(conjunction_introduction_proof(left, right))
    }

    /// Derive `A` from `A ∧ B`.
    pub fn prove_and_left(
        &mut self,
        conj: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(conjunction_left_proof(conj))
    }

    /// Derive `B` from `A ∧ B`.
    pub fn prove_and_right(
        &mut self,
        conj: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(conjunction_right_proof(conj))
    }

    /// Derive `A ∨ B` from `left : A` and `right : B` (term).
    pub fn prove_or_left_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        left: BuiltProof<G>,
        right: ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(disjunction_left_proof(sub_ctx, left, right))
    }

    /// Derive `A ∨ B` from `left : A` (term) and `right : B`.
    pub fn prove_or_right_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        left: ScopedCheckedCore<G>,
        right: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(disjunction_right_proof(sub_ctx, left, right))
    }

    /// Derive `C` from `disj : A ∨ B`, `left_branch : A → C`, `right_branch : B → C`.
    pub fn prove_or_elim_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        disj: BuiltProof<G>,
        left_branch: BuiltProof<G>,
        right_branch: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(disjunction_elimination_proof(
            sub_ctx,
            disj,
            left_branch,
            right_branch,
        ))
    }

    /// Derive `A → B` from `conclusion : B` proved in `ctx.extend_hypothesis(A)`.
    pub fn prove_imp_intro(
        &mut self,
        premise: ScopedCheckedCore<G>,
        conclusion: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(implication_introduction_proof(premise, conclusion))
    }

    /// Derive `B` from `imp : A → B` and `premise : A`.
    pub fn prove_imp_elim(
        &mut self,
        imp: BuiltProof<G>,
        premise: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(implication_elimination_proof(imp, premise))
    }

    /// Like [`Self::prove_imp_elim`], for unwinding a bounded `CutLemma` whose node
    /// budget is already known to fit inside replay headroom.
    pub(crate) fn prove_cut_lemma_elim(
        &mut self,
        imp: BuiltProof<G>,
        cut_pf: BuiltProof<G>,
        preserve_verified: bool,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if !preserve_verified {
            self.verified_replay.set(None);
        }
        self.charge_node()?;
        self.kernel(implication_elimination_proof(imp, cut_pf))
    }

    /// Derive `∀x:ty. body` from `body_proof` proved in `sub_ctx.extend_binder(ty)`.
    pub fn prove_forall_intro_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        binder_type: CoreType,
        body_proof: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(forall_introduction_proof(sub_ctx, binder_type, body_proof))
    }

    /// Derive `body[arg]` from `universal : ∀x:ty. body` and `arg : ty`.
    pub fn prove_forall_elim(
        &mut self,
        universal: BuiltProof<G>,
        argument: ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(forall_elimination_proof(universal, argument))
    }

    /// Derive `∃x:ty. body` from `witness : ty`, `body` (in `sub_ctx.extend_binder(ty)`),
    /// and `instantiated : body[witness]`.
    pub fn prove_exists_intro_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        witness: ScopedCheckedCore<G>,
        body: ScopedCheckedCore<G>,
        instantiated: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.charge_node()?;
        self.kernel(existential_introduction_proof(
            sub_ctx,
            witness,
            body,
            instantiated,
        ))
    }

    /// Derive `result` from `existential : ∃x:ty. body` and `body_imp : body → shift(result)`
    /// proved in `sub_ctx.extend_binder(ty)`.
    pub fn prove_exists_elim_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        existential: BuiltProof<G>,
        result: ScopedCheckedCore<G>,
        body_imp: BuiltProof<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.verified_replay.set(None);
        self.charge_node()?;
        self.kernel(existential_elimination_proof(
            sub_ctx,
            existential,
            result,
            body_imp,
        ))
    }

    /// Convert a proof to `target` in `self.ctx` if they are βη-convertible.
    pub fn convert(
        &mut self,
        proof: BuiltProof<G>,
        target: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        self.prove_convert_in(self.ctx, proof, target)
    }

    /// Convert a proof to `target` in `sub_ctx` if they are βη-convertible.
    pub fn prove_convert_in(
        &mut self,
        sub_ctx: &ProofContext<G>,
        proof: BuiltProof<G>,
        target: &ScopedCheckedCore<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if proof.statement().term() == target.term() {
            return Ok(proof);
        }
        self.charge_node()?;
        self.kernel(conversion_proof(sub_ctx, proof, target.clone()))
    }
}

/// Minimum reconstructed proof-node count that triggers an exact `felix-kernel`
/// replay check before publishing a proof. Keeps fast Tier-1 proofs (`<= 2048` nodes)
/// at zero overhead while catching 200k visit, 2048 depth, and structural admission
/// limit overflows on large/shared Tier-2/Tier-3 derivations cleanly as
/// `IncompleteReason::ReconstructionLimit`.
pub(crate) const REPLAY_VERIFY_THRESHOLD: usize = 2_048;

const MAX_REPLAY_IMPORT_PAD: usize = 65_536;

pub(crate) fn verify_proof_replay_limits<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    import_base: usize,
    used_premises: &[usize],
    proof: &BuiltProof<G>,
    proof_nodes: usize,
) -> Result<(), IncompleteReason> {
    verify_proof_replay_limits_inner(
        ctx,
        premises,
        import_base,
        used_premises,
        proof,
        proof_nodes,
        false,
    )
    .map(|_| ())
}

fn verify_proof_replay_limits_inner<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    import_base: usize,
    used_premises: &[usize],
    proof: &BuiltProof<G>,
    proof_nodes: usize,
    try_headroom: bool,
) -> Result<bool, IncompleteReason> {
    if proof_nodes <= REPLAY_VERIFY_THRESHOLD {
        return Ok(false);
    }
    if import_base <= MAX_REPLAY_IMPORT_PAD {
        let mut imports = Vec::with_capacity(import_base.saturating_add(used_premises.len()));
        if import_base > 0 {
            let pad =
                felix_core::check_canonical_core(ctx.global_typing(), &CanonicalTerm::Truth)
                    .map_err(|_| IncompleteReason::Rejected(RejectionReason::Kernel))?;
            imports.resize(import_base, pad);
        }
        for &ix in used_premises {
            let prem = premises
                .get(ix)
                .ok_or(IncompleteReason::Rejected(RejectionReason::Premise))?;
            imports.push(prem.fact.clone());
        }
        if try_headroom {
            match felix_kernel::replay_derivation_with_limits(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                proof.derivation(),
                KernelReplayLimits::new(160_000, 1_900),
            ) {
                Ok(stmt) => {
                    return if stmt.term() == proof.statement().term() {
                        Ok(true)
                    } else {
                        Err(IncompleteReason::Rejected(RejectionReason::Kernel))
                    };
                }
                Err(
                    felix_kernel::DerivationReplayError::NodeLimitExceeded { .. }
                    | felix_kernel::DerivationReplayError::DepthLimitExceeded { .. },
                ) => {
                    // Fall through to exact default limits (`200k / 2048`) without granting headroom.
                }
                Err(_) => return Err(IncompleteReason::Rejected(RejectionReason::Kernel)),
            }
        }
        match felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        ) {
            Ok(stmt) => {
                if stmt.term() == proof.statement().term() {
                    Ok(false)
                } else {
                    Err(IncompleteReason::Rejected(RejectionReason::Kernel))
                }
            }
            Err(
                felix_kernel::DerivationReplayError::NodeLimitExceeded { .. }
                | felix_kernel::DerivationReplayError::DepthLimitExceeded { .. },
            ) => Err(IncompleteReason::ReconstructionLimit),
            Err(_) => Err(IncompleteReason::Rejected(RejectionReason::Kernel)),
        }
    } else {
        felix_kernel::certificate::inspect_dependencies(proof.derivation())
            .map(|_| false)
            .map_err(|_| IncompleteReason::ReconstructionLimit)
    }
}
