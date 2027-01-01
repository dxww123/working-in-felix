//! Optional compression of an already replayed proof. A local assumption
//! contributes both a hypothesis leaf and an implication elimination. Only
//! the latter adds a level to the path from the imported closed statement.
use super::*;

fn shrinks_within_limits(original: usize, binders: usize, assumptions: usize) -> bool {
    const THRESHOLD: usize = 32;
    let limits = felix_kernel::KernelReplayLimits::default();
    let depth = 1usize.saturating_add(binders).saturating_add(assumptions);
    let nodes = depth.saturating_add(assumptions);
    original > THRESHOLD
        && nodes < original
        && nodes <= limits.maximum_nodes()
        && depth <= limits.maximum_depth()
}

impl ModuleDriver {
    /// A verified proof may be replaced with its closure over the actual
    /// external hypotheses and binders. The threshold only controls compression.
    pub(super) fn try_seal_internal_solver_proof(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        usage: &felix_kernel::certificate::ProofDependencies,
        auto_imports: &mut Vec<FrozenCheckedCore<GlobalId>>,
        orig_import_len: usize,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        let binder_count = ctx.types().len();
        if !shrinks_within_limits(usage.nodes, binder_count, usage.hypotheses.len())
            || orig_import_len >= crate::certificates::MAX_SLOTS
        {
            return Ok(None);
        }

        let mut closure = goal.clone();
        for &HypothesisIx(h_ix) in &usage.hypotheses {
            let hyp = ctx
                .hypotheses()
                .get(h_ix)
                .ok_or_else(|| invalid("sealing references an unknown hypothesis"))?;
            closure = felix_core::imply_scoped_core(hyp, &closure)
                .ok_or_else(|| invalid("could not close over a local hypothesis"))?;
        }
        for _ in 0..binder_count {
            closure = felix_core::close_scoped_forall(&closure)
                .ok_or_else(|| invalid("could not close over a local binder"))?;
        }
        let closed_goal = closure
            .close()
            .ok_or_else(|| invalid("sealed lemma still has local binders"))?;

        // Never seal into a closed formula that collides with a visible tainted/ATP
        // fact, so outer `note_used_imports_safety` cannot inherit unrelated taint.
        let closed_goal_clean = self
            .imports_safety(std::slice::from_ref(&closed_goal))
            .is_clean()
            && !self
                .requests_by_fact
                .get(&closed_goal)
                .is_some_and(|by_owner| {
                    by_owner
                        .iter()
                        .any(|(owner, ids)| !ids.is_empty() && self.is_module_visible(*owner))
                });
        if !closed_goal_clean {
            return Ok(None);
        }

        // Specialize the lemma in the reverse order of closure.
        let ix = felix_kernel::ImportIx(orig_import_len);
        let mut sealed = felix_kernel::imported_proof(ctx, ix, &closed_goal);
        for idx in (0..binder_count).rev() {
            let var = ctx
                .scoped_term(&CanonicalTerm::Bound(idx))
                .map_err(|_| invalid("unknown binder in sealed proof"))?;
            sealed = felix_kernel::forall_elimination_proof(sealed, var)
                .map_err(|_| invalid("could not instantiate sealed binder"))?;
        }
        for &HypothesisIx(h_ix) in usage.hypotheses.iter().rev() {
            let hp = hypothesis_proof(ctx, HypothesisIx(h_ix))
                .map_err(|_| invalid("unknown hypothesis in sealed proof"))?;
            sealed = implication_elimination_proof(sealed, hp)
                .map_err(|_| invalid("could not apply sealed hypothesis"))?;
        }
        auto_imports.truncate(orig_import_len);
        auto_imports.push(closed_goal);
        replay::scoped(ctx, auto_imports, &sealed, goal)?;
        Ok(Some(sealed))
    }
}

#[test]
fn compression_includes_hypothesis_leaves_and_the_full_instantiation_depth() {
    let depth = felix_kernel::KernelReplayLimits::default().maximum_depth();
    assert!(!shrinks_within_limits(63, 0, 32));
    assert!(!shrinks_within_limits(65, 0, 32));
    assert!(shrinks_within_limits(66, 0, 32));
    assert!(shrinks_within_limits(3 * depth, 1, depth - 2));
    assert!(!shrinks_within_limits(3 * depth, 1, depth - 1));
    assert!(!shrinks_within_limits(usize::MAX, usize::MAX, usize::MAX));
}
