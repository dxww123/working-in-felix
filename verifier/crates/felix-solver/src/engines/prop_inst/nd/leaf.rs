//! Close the current goal with a known fact, contradiction or congruence proof.
use super::*;
impl<G: Clone + Ord> Search<'_, '_, '_, G> {
    pub(super) fn try_close_leaf(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        pool: &mut FactPool<G>,
        last_cc_extras: &mut Option<usize>,
    ) -> Option<BuiltProof<G>> {
        if let Some(id) = pool.find(&CanonicalTerm::Falsum) {
            if let Some(pf) = self.attempt_in(pool, |s, p| {
                let f = p.materialize(id, sub_ctx, s.rec).ok()?;
                s.rec.prove_ex_falso(f, goal).ok()
            }) {
                return Some(pf);
            }
            self.searching()?;
        }
        if let Some(id) = pool.find(goal.term()) {
            if let Some(pf) = self.attempt_in(pool, |s, p| p.materialize(id, sub_ctx, s.rec).ok()) {
                return Some(pf);
            }
            self.searching()?;
        }
        for id in 0..pool.facts.len() {
            let (inner, is_imp) = match &pool.facts[id].term {
                CanonicalTerm::Not(inner) => (inner, false),
                CanonicalTerm::Imp(inner, rhs) if **rhs == CanonicalTerm::Falsum => (inner, true),
                _ => continue,
            };
            let Some(pos) = pool.find(inner) else {
                continue;
            };
            if let Some(proof) = self.attempt_in(pool, |s, p| {
                let a = p.materialize(pos, sub_ctx, s.rec).ok()?;
                let b = p.materialize(id, sub_ctx, s.rec).ok()?;
                if is_imp {
                    let f = s.rec.prove_imp_elim(b, a).ok()?;
                    s.rec.prove_ex_falso(f, goal).ok()
                } else {
                    s.rec.prove_from_contradiction_in(sub_ctx, a, b, goal).ok()
                }
            }) {
                return Some(proof);
            }
            self.searching()?;
        }
        self.attempt_in(pool, |s, p| s.congruence(sub_ctx, goal, p, last_cc_extras))
    }

    fn congruence(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        pool: &mut FactPool<G>,
        last_cc_extras: &mut Option<usize>,
    ) -> Option<BuiltProof<G>> {
        let goal_term = goal.term();
        // 5. Phase 1 Congruence Closure over `sub_ctx` + all pool-derived facts (lazily materialized!)
        // Skip CC entirely when no equality exists anywhere in `pool` or `goal`, since steps 1-4
        // already handled exact propositional/atom closure.
        let goal_needs_cc = matches!(goal_term, CanonicalTerm::Eq(_, _, _))
            || matches!(
                goal_term,
                CanonicalTerm::Not(inner) if matches!(inner.as_ref(), CanonicalTerm::Eq(_, _, _))
            )
            || matches!(
                goal_term,
                CanonicalTerm::Imp(inner, rhs)
                    if *rhs.as_ref() == CanonicalTerm::Falsum
                        && matches!(inner.as_ref(), CanonicalTerm::Eq(_, _, _))
            );
        let pool_has_eq = goal_needs_cc
            || pool
                .facts
                .iter()
                .any(|f| matches!(f.term, CanonicalTerm::Eq(_, _, _)));
        if !pool_has_eq {
            return None;
        }

        let extra_ids: Vec<usize> = pool
            .facts
            .iter()
            .enumerate()
            .filter(|(_, f)| !matches!(f.origin, FactOrigin::Hyp(_) | FactOrigin::Premise(_)))
            .filter(|(_, f)| {
                !matches!(
                    f.term,
                    CanonicalTerm::Forall(_, _) | CanonicalTerm::Exists(_, _)
                )
            })
            .map(|(i, _)| i)
            .collect();
        // Skip redundant CC invocations on later waves when zero new derived ground facts appeared!
        if *last_cc_extras == Some(extra_ids.len()) {
            return None;
        }
        *last_cc_extras = Some(extra_ids.len());
        let extra_terms: Vec<CanonicalTerm<G>> = extra_ids
            .iter()
            .map(|&i| pool.facts[i].term.clone())
            .collect();
        let mut mat_extra =
            |extra_ix: usize, ctx_arg: &ProofContext<G>, rec: &mut ProofReconstructor<'_, G>| {
                // Congruence can roll a failed candidate back and continue
                // within this call. Only its own branch cache may retain
                // proofs that reference the candidate's new import slots.
                let mark = pool.cache_mark();
                let result = pool.materialize(extra_ids[extra_ix], ctx_arg, rec);
                pool.rollback_cache(mark);
                result
            };
        if let EngineResult::Proved { proof, .. } = congruence::solve_with_lazy_extras(
            sub_ctx,
            goal,
            self.premises,
            &extra_terms,
            &mut mat_extra,
            self.budget,
            self.rec,
        ) {
            return Some(proof);
        }

        None
    }
}
