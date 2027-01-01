use super::*;
use std::collections::HashMap;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn try_witness(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        search: &mut Search<'_, '_, G>,
    ) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        let CanonicalTerm::Exists(ty, body) = self.work_goal.term() else {
            return Ok(None);
        };
        if depth.witness >= 4 {
            return Ok(None);
        }
        let ctx = &self.work_ctx;
        #[cfg(feature = "guidance")]
        let advised: Vec<CanonicalTerm<G>> = if crate::guidance::synthesizes() {
            let tier = if search.budget.is_tier3() {
                3
            } else if search.budget.is_tier2() {
                2
            } else {
                1
            };
            crate::guidance::suggest_terms_for_problem(
                crate::guidance::SynthesisTask::Witness,
                tier,
                ctx,
                &self.work_goal,
                problem.premises,
                ty,
            )
            .into_iter()
            .take(4)
            .map(|sc| sc.term().clone())
            .collect()
        } else {
            Vec::new()
        };
        #[cfg(not(feature = "guidance"))]
        let advised: Vec<CanonicalTerm<G>> = Vec::new();
        if *ty == CoreType::Set && advised.is_empty() {
            return Ok(None);
        }
        let candidates = if *ty == CoreType::Set {
            advised
        } else {
            let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
            let gather_cap = (search.remaining() / 4)
                .clamp(256, 4096)
                .min(search.remaining());
            let gathered = {
                let mut sub_budget = search.budget.with_work_cap(gather_cap);
                let allowance = sub_budget.remaining_work();
                let res = gather(
                    ctx,
                    &self.work_goal,
                    problem,
                    ty,
                    body,
                    taut_flags,
                    &mut sub_budget,
                );
                search.budget.settle(allowance, &sub_budget);
                match res {
                    Ok(cands) => cands,
                    Err(IncompleteReason::BudgetExhausted) if search.remaining() > 0 => {
                        Vec::new()
                    }
                    Err(e) => return Err(e),
                }
            };
            if advised.is_empty() {
                gathered
            } else {
                let mut merged = advised;
                for c in gathered {
                    if !merged.contains(&c) {
                        merged.push(c);
                    }
                }
                merged
            }
        };
        if candidates.is_empty() {
            return Ok(None);
        }
        let n = candidates.len().min(if depth.witness >= 2 {
            6
        } else {
            witness_candidates::MAX_CANDIDATES
        });
        let set_only_advised = *ty == CoreType::Set;
        let max_total = if set_only_advised {
            (search.remaining() / 4).min(2048)
        } else {
            search.remaining()
        };
        let Some(share) = max_total.checked_div(n) else {
            return Ok(None);
        };
        let alt_cap = if set_only_advised {
            share.min(512)
        } else {
            share.clamp(128, 2048)
        };
        if alt_cap == 0 {
            return Ok(None);
        }
        let body_sc = check(ctx.extend_binder(ty.clone()).scoped_term(body))?;
        for witness in candidates.into_iter().take(n) {
            search.ready()?;
            if let Some(pf) = search.alternative(alt_cap, |s| {
                let w_sc = check(ctx.scoped_term(&witness))?;
                if w_sc.core_type() != ty {
                    return Err(IncompleteReason::UnsupportedFragment);
                }
                let raw = felix_core::instantiate_canonical(&witness, body);
                let normal = beta_norm(&raw, s.budget);
                let mut pf = witness_goal(ctx, &normal, problem, depth.next_witness(), s)?;
                if normal != raw {
                    let target = check(ctx.scoped_term(&raw))?;
                    pf = s.rec.prove_convert_in(ctx, pf, &target).map_err(failure)?;
                }
                s.rec
                    .prove_exists_intro_in(ctx, w_sc, body_sc.clone(), pf)
                    .map_err(failure)
            })? {
                return Ok(Some(pf));
            }
        }
        Ok(None)
    }
}

/// Split nested conjunctions in one fixed context. Each distinct goal is
/// proved only once. Sharing the proof does not bypass its construction.
fn witness_goal<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
    depth: Depth,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    let mut proofs = HashMap::<*const CanonicalTerm<G>, BuiltProof<G>>::new();
    let mut stack = vec![(goal, false)];
    while let Some((term, join)) = stack.pop() {
        let key = std::ptr::from_ref(term);
        if proofs.contains_key(&key) {
            continue;
        }
        let proof = if let CanonicalTerm::And(l, r) = term {
            if !join {
                if !search.budget.consume_work(1) {
                    return Err(IncompleteReason::BudgetExhausted);
                }
                stack.extend([(term, true), (r, false), (l, false)]);
                continue;
            }
            let a = proofs[&Arc::as_ptr(l)].clone();
            let b = proofs[&Arc::as_ptr(r)].clone();
            search.rec.prove_and_intro(a, b).map_err(failure)?
        } else {
            let scoped = check(ctx.scoped_term(term))?;
            search.direct_or_descend(problem, ctx, &scoped, depth)?
        };
        proofs.insert(key, proof);
    }
    proofs
        .remove(&std::ptr::from_ref(goal))
        .ok_or(IncompleteReason::ReconstructionLimit)
}
