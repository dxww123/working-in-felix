use super::*;
use std::collections::{BTreeMap, HashMap};

/// Cross-pass cache of proved root-level conjuncts backed by a shared monotonic
/// premise-import assignment (`assigned_imports` / `used_premises`).
///
/// 0-TCB invariant: every cached `BuiltProof<G>` was built in `base_ctx` against
/// the exact root `problem.premises` slice with `import_base == problem.import_base`,
/// using only `ImportIx` slots present in `(assigned_imports, used_premises)`.
pub(crate) struct RootConjCache<G> {
    root_ctx_addr: usize,
    root_prems_addr: usize,
    root_prems_len: usize,
    import_base: usize,
    base_ctx: Option<ProofContext<G>>,
    assigned_imports: HashMap<usize, usize>,
    used_premises: Vec<usize>,
    proved: BTreeMap<CanonicalTerm<G>, (BuiltProof<G>, usize)>,
}

impl<G: Clone + Ord> RootConjCache<G> {
    pub(crate) fn new(problem: &SolverProblem<'_, G>) -> Self {
        Self {
            root_ctx_addr: std::ptr::from_ref(problem.ctx) as usize,
            root_prems_addr: problem.premises.as_ptr() as usize,
            root_prems_len: problem.premises.len(),
            import_base: problem.import_base,
            base_ctx: None,
            assigned_imports: HashMap::new(),
            used_premises: Vec::new(),
            proved: BTreeMap::new(),
        }
    }

    pub(crate) fn matches_rec_at(
        &self,
        root_ctx_addr: usize,
        import_base: usize,
        rec: &ProofReconstructor<'_, G>,
    ) -> bool {
        self.root_ctx_addr == root_ctx_addr
            && self.import_base == import_base
            && rec.matches_root_premises(self.root_prems_addr, self.root_prems_len)
    }

    pub(crate) fn seed_into(&self, rec: &mut ProofReconstructor<'_, G>) {
        if !self.used_premises.is_empty() {
            rec.seed_imports(self.assigned_imports.clone(), self.used_premises.clone());
        }
    }

    /// Bind `work_ctx` to this cache if compatible, returning `Some(weaken)` where
    /// `weaken` is the number of hypotheses prepended onto `base_ctx` (`&w_hyps[weaken..] == b_hyps`).
    /// Cached proofs remain 0-TCB valid in `work_ctx` via O(1) `weaken_hypotheses(weaken)`.
    fn bind_base_ctx(&mut self, work_ctx: &ProofContext<G>) -> Option<usize> {
        if self.proved.is_empty() {
            self.base_ctx = Some(work_ctx.clone());
            return Some(0);
        }
        match &self.base_ctx {
            None => {
                self.base_ctx = Some(work_ctx.clone());
                Some(0)
            }
            Some(bctx) => {
                if bctx.types() != work_ctx.types() {
                    return None;
                }
                let b_hyps = bctx.hypotheses();
                let w_hyps = work_ctx.hypotheses();
                let weaken = w_hyps.len().checked_sub(b_hyps.len())?;
                (w_hyps[weaken..] == b_hyps[..]).then_some(weaken)
            }
        }
    }

    fn sync_imports_from(&mut self, rec: &ProofReconstructor<'_, G>) {
        debug_assert!(rec.used_premises_slice().starts_with(&self.used_premises));
        self.assigned_imports = rec.assigned_imports().clone();
        self.used_premises = rec.used_premises_slice().to_vec();
    }

    #[cfg(test)]
    pub(crate) fn cached_len(&self) -> usize {
        self.proved.len()
    }
}

// Case A: Conjunction goal `A ∧ B` or classical `((A → (B → ⊥)) → ⊥)` -> flatten the full
// conjunction tree (up to 128 leaves) WITHOUT burning `MAX_SPLIT_DEPTH`, giving fair
// rollover budget per leaf (fixes 25-way `KRS133+1`, `SYN938+1`, and multi-conjunct records!).
pub(super) enum ConjTree<G> {
    Leaf(CanonicalTerm<G>),
    Pair {
        is_classical: bool,
        left: Box<ConjTree<G>>,
        right: Box<ConjTree<G>>,
    },
}
fn build_conj_tree<G: Clone>(term: &CanonicalTerm<G>, leaves_left: &mut usize) -> ConjTree<G> {
    if *leaves_left > 1 {
        if let Some((is_classical, a, b)) = extract_conj(term) {
            *leaves_left -= 1;
            let left = build_conj_tree(a, leaves_left);
            let right = build_conj_tree(b, leaves_left);
            return ConjTree::Pair {
                is_classical,
                left: Box::new(left),
                right: Box::new(right),
            };
        }
    }
    ConjTree::Leaf(term.clone())
}
fn collect_conj_leaves<'a, G>(t: &'a ConjTree<G>, out: &mut Vec<&'a CanonicalTerm<G>>) {
    match t {
        ConjTree::Leaf(leaf) => out.push(leaf),
        ConjTree::Pair { left, right, .. } => {
            collect_conj_leaves(left, out);
            collect_conj_leaves(right, out);
        }
    }
}

struct ConjMemo<'a, G> {
    base_hyps_len: usize,
    root_cache_weaken: usize,
    forwarded: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)>,
    local_proved: BTreeMap<CanonicalTerm<G>, (BuiltProof<G>, usize)>,
    root_cache: Option<&'a mut RootConjCache<G>>,
}

impl<G: Clone + Ord> ConjMemo<'_, G> {
    fn get(&self, leaf_t: &CanonicalTerm<G>) -> Option<(&(BuiltProof<G>, usize), usize)> {
        if let Some(hit) = self.local_proved.get(leaf_t) {
            return Some((hit, 0));
        }
        if let Some(rc) = self.root_cache.as_deref() {
            if let Some(hit) = rc.proved.get(leaf_t) {
                return Some((hit, self.root_cache_weaken));
            }
        }
        None
    }

    fn record_leaf(
        &mut self,
        leaf_t: &CanonicalTerm<G>,
        pf: &BuiltProof<G>,
        leaf_nodes: usize,
        extra_hyps: usize,
        rec: &ProofReconstructor<'_, G>,
    ) {
        if rec.rejection().is_some() {
            return;
        }
        let lifted = if extra_hyps == 0 {
            Some((pf.clone(), leaf_nodes))
        } else if self.forwarded.len() == extra_hyps && self.forwarded.len() <= 8 {
            let mut lift_rec = rec.clone();
            let mut cur = Some(pf.clone());
            for (a_sc, pf_a) in self.forwarded.iter().rev() {
                let Some(inner) = cur.take() else {
                    break;
                };
                match lift_rec
                    .prove_imp_intro(a_sc.clone(), inner)
                    .and_then(|imp| lift_rec.prove_imp_elim(imp, pf_a.clone()))
                {
                    Ok(next) => cur = Some(next),
                    Err(_) => break,
                }
            }
            cur.filter(|_| lift_rec.rejection().is_none())
                .map(|root_pf| (root_pf, leaf_nodes.saturating_add(self.forwarded.len() * 2)))
        } else {
            None
        };
        if let Some((root_pf, root_nodes)) = lifted {
            if self.root_cache_weaken == 0 {
                if let Some(rc) = self.root_cache.as_deref_mut() {
                    rc.sync_imports_from(rec);
                    rc.proved
                        .entry(leaf_t.clone())
                        .or_insert_with(|| (root_pf.clone(), root_nodes));
                }
            }
            self.local_proved
                .entry(leaf_t.clone())
                .or_insert((root_pf, root_nodes));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_conj_tree<G: Clone + Ord>(
    tree: &ConjTree<G>,
    rem_leaves: &mut usize,
    work_ctx: &ProofContext<G>,
    root_problem: &SolverProblem<'_, G>,
    depth: usize,
    goal_unfolds: usize,
    unpacked_ex_hyps: &BTreeSet<usize>,
    unfolded_hyps: &BTreeSet<usize>,
    memo: &mut ConjMemo<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    match tree {
        ConjTree::Leaf(leaf_t) => {
            let extra_hyps = work_ctx.hypotheses().len().saturating_sub(memo.base_hyps_len);
            if let Some(((cached_pf, cached_nodes), base_weaken)) =
                memo.get(leaf_t).map(|(hit, w)| (hit.clone(), w))
            {
                if let Err(err) = reconstructor.charge_cached_nodes(cached_nodes) {
                    return EngineResult::Incomplete {
                        reason: err.reason(),
                        work_used: 0,
                        clauses_generated: 0,
                    };
                }
                let total_weaken = base_weaken.saturating_add(extra_hyps);
                let pf = if total_weaken > 0 {
                    cached_pf.weaken_hypotheses(total_weaken)
                } else {
                    cached_pf
                };
                return EngineResult::Proved {
                    proof: pf,
                    work_used: 0,
                    clauses_generated: 0,
                };
            }
            let Ok(leaf_sc) = work_ctx.scoped_term(leaf_t) else {
                return EngineResult::Incomplete {
                    reason: IncompleteReason::UnsupportedFragment,
                    work_used: 0,
                    clauses_generated: 0,
                };
            };
            let n_rem = (*rem_leaves).max(1);
            *rem_leaves = rem_leaves.saturating_sub(1);
            let leaf_cap = if n_rem == 1 {
                budget.remaining_work()
            } else {
                // Fair rollover slice with 1.5x headroom so slightly harder early
                // conjuncts succeed while later leaves inherit all unused budget!
                crate::engines::share(budget.remaining_work(), 3, n_rem as u128 * 2)
                    .max(256)
                    .min(budget.remaining_work())
            };
            let allow_leaf_backchain =
                depth == 0 && work_ctx.types().is_empty() && work_ctx.hypotheses().is_empty();
            let nodes_before = reconstructor.proof_nodes();
            let mut leaf_rec = reconstructor.clone();
            let outcome = budget.run_capped(leaf_cap, |b_leaf| {
                solve_decomposed_with_backchain(
                    work_ctx,
                    &leaf_sc,
                    root_problem,
                    std::ptr::from_ref(root_problem.ctx) as usize,
                    depth + 1,
                    goal_unfolds,
                    unpacked_ex_hyps,
                    unfolded_hyps,
                    allow_leaf_backchain,
                    None,
                    false,
                    b_leaf,
                    &mut leaf_rec,
                )
            });
            match outcome {
                EngineResult::Proved {
                    proof,
                    work_used,
                    clauses_generated,
                } => {
                    let delta = leaf_rec.proof_nodes().saturating_sub(nodes_before);
                    *reconstructor = leaf_rec;
                    memo.record_leaf(leaf_t, &proof, delta, extra_hyps, reconstructor);
                    EngineResult::Proved {
                        proof,
                        work_used,
                        clauses_generated,
                    }
                }
                incomplete => incomplete,
            }
        }
        ConjTree::Pair {
            is_classical,
            left,
            right,
        } => {
            match solve_conj_tree(
                left,
                rem_leaves,
                work_ctx,
                root_problem,
                depth,
                goal_unfolds,
                unpacked_ex_hyps,
                unfolded_hyps,
                memo,
                budget,
                reconstructor,
            ) {
                EngineResult::Proved {
                    proof: pf_a,
                    work_used: w1,
                    clauses_generated: c1,
                } => {
                    // Sequential conjunct hypothesis forwarding (Tier-1 and Tier-2): forward
                    // proved left conjunct `A` as a local hypothesis into right conjunct `B`,
                    // lifting `work_ctx, A ⊢ B` back via `ImpIntro + ImpElim` (2 proof nodes)!
                    let a_sc = pf_a.statement().clone();
                    let forward_a = gs_term_size(a_sc.term()) <= 96
                        && !work_ctx
                            .hypotheses()
                            .iter()
                            .any(|h| h.term() == a_sc.term());
                    let ctx_b_owned = if forward_a {
                        memo.forwarded.push((a_sc.clone(), pf_a.clone()));
                        Some(work_ctx.extend_hypothesis(a_sc.clone()))
                    } else {
                        None
                    };
                    let ctx_b = ctx_b_owned.as_ref().unwrap_or(work_ctx);
                    let right_res = solve_conj_tree(
                        right,
                        rem_leaves,
                        ctx_b,
                        root_problem,
                        depth,
                        goal_unfolds,
                        unpacked_ex_hyps,
                        unfolded_hyps,
                        memo,
                        budget,
                        reconstructor,
                    );
                    if forward_a {
                        memo.forwarded.pop();
                    }
                    match right_res {
                        EngineResult::Proved {
                            proof: pf_b_raw,
                            work_used: w2,
                            clauses_generated: c2,
                        } => {
                            let lifted = if forward_a {
                                reconstructor
                                    .prove_imp_intro(a_sc, pf_b_raw)
                                    .and_then(|imp| reconstructor.prove_imp_elim(imp, pf_a.clone()))
                            } else {
                                Ok(pf_b_raw)
                            };
                            let comb = lifted.and_then(|pf_b| {
                                if *is_classical {
                                    reconstructor.prove_classical_and_intro_in(work_ctx, pf_a, pf_b)
                                } else {
                                    reconstructor.prove_and_intro(pf_a, pf_b)
                                }
                            });
                            match comb {
                                Ok(pf_and) => EngineResult::Proved {
                                    proof: pf_and,
                                    work_used: w1.saturating_add(w2),
                                    clauses_generated: c1.saturating_add(c2),
                                },
                                Err(err) => EngineResult::Incomplete {
                                    reason: err.reason(),
                                    work_used: w1.saturating_add(w2),
                                    clauses_generated: c1.saturating_add(c2),
                                },
                            }
                        }
                        EngineResult::Incomplete {
                            reason,
                            work_used: w2,
                            clauses_generated: c2,
                        } => EngineResult::Incomplete {
                            reason,
                            work_used: w1.saturating_add(w2),
                            clauses_generated: c1.saturating_add(c2),
                        },
                    }
                }
                EngineResult::Incomplete {
                    reason,
                    work_used: w1,
                    clauses_generated: c1,
                } => EngineResult::Incomplete {
                    reason,
                    work_used: w1,
                    clauses_generated: c1,
                },
            }
        }
    }
}
impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn split_conjunction(
        &self,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
        mut root_cache: Option<&mut RootConjCache<G>>,
    ) -> EngineResult<G> {
        let mut max_leaves = 128usize;
        let tree = build_conj_tree(self.work_goal.term(), &mut max_leaves);
        let mut leaf_terms = Vec::new();
        collect_conj_leaves(&tree, &mut leaf_terms);

        let rec_imports_compatible = reconstructor.used_premises_slice().is_empty()
            || root_cache
                .as_deref()
                .is_some_and(|c| reconstructor.used_premises_slice().starts_with(&c.used_premises));
        let cache_weaken = if self.depth == 0 && rec_imports_compatible {
            root_cache.as_deref_mut().and_then(|c| {
                c.matches_rec_at(
                    self.root_ctx_addr,
                    self.root_problem.import_base,
                    reconstructor,
                )
                .then(|| c.bind_base_ctx(&self.work_ctx))
                .flatten()
            })
        } else {
            None
        };
        let mut conj_rec = reconstructor.clone();
        if cache_weaken.is_some() && conj_rec.used_premises_slice().is_empty() {
            root_cache.as_deref().unwrap().seed_into(&mut conj_rec);
        }

        let mut memo = ConjMemo {
            base_hyps_len: self.work_ctx.hypotheses().len(),
            root_cache_weaken: cache_weaken.unwrap_or(0),
            forwarded: Vec::new(),
            local_proved: BTreeMap::new(),
            root_cache: if cache_weaken.is_some() {
                root_cache
            } else {
                None
            },
        };

        // Intra-pass constant-work `direct` pre-sweep on `N >= 2` leaf conjunctions so
        // trivial leaves close immediately and rollover budget focuses strictly on hard leaves.
        let mut pre_work = 0usize;
        let mut pre_clauses = 0usize;
        if leaf_terms.len() >= 2 && budget.profile != crate::engines::SearchProfile::Ground {
            for &leaf_t in &leaf_terms {
                if memo.get(leaf_t).is_some() {
                    continue;
                }
                if budget.remaining_work() < 64 {
                    break;
                }
                let Ok(leaf_sc) = self.work_ctx.scoped_term(leaf_t) else {
                    continue;
                };
                let leaf_prob = SolverProblem {
                    ctx: &self.work_ctx,
                    goal: &leaf_sc,
                    premises: self.root_problem.premises,
                    task_mode: self.root_problem.task_mode,
                    import_base: self.root_problem.import_base,
                };
                let nodes_before = conj_rec.proof_nodes();
                let mut trial_rec = conj_rec.clone();
                match budget.run_capped(64, |b| {
                    crate::engines::direct::run(&leaf_prob, b, &mut trial_rec)
                }) {
                    EngineResult::Proved {
                        proof,
                        work_used,
                        clauses_generated,
                    } => {
                        pre_work = pre_work.saturating_add(work_used);
                        pre_clauses = pre_clauses.saturating_add(clauses_generated);
                        if let Some(rej) = trial_rec.rejection() {
                            return EngineResult::Incomplete {
                                reason: rej,
                                work_used: pre_work,
                                clauses_generated: pre_clauses,
                            };
                        }
                        let delta = trial_rec.proof_nodes().saturating_sub(nodes_before);
                        conj_rec = trial_rec;
                        memo.record_leaf(leaf_t, &proof, delta, 0, &conj_rec);
                    }
                    EngineResult::Incomplete {
                        reason,
                        work_used,
                        clauses_generated,
                    } => {
                        pre_work = pre_work.saturating_add(work_used);
                        pre_clauses = pre_clauses.saturating_add(clauses_generated);
                        if let Some(rej) = trial_rec.rejection() {
                            return EngineResult::Incomplete {
                                reason: rej,
                                work_used: pre_work,
                                clauses_generated: pre_clauses,
                            };
                        }
                        if reason.is_rejected() {
                            return EngineResult::Incomplete {
                                reason,
                                work_used: pre_work,
                                clauses_generated: pre_clauses,
                            };
                        }
                    }
                }
            }
        }

        let mut rem_leaves = leaf_terms
            .iter()
            .filter(|t| memo.get(t).is_none())
            .count();
        let outcome = solve_conj_tree(
            &tree,
            &mut rem_leaves,
            &self.work_ctx,
            self.root_problem,
            self.depth,
            self.goal_unfolds,
            &self.unpacked_ex_hyps,
            &self.unfolded_hyps,
            &mut memo,
            budget,
            &mut conj_rec,
        )
        .with_prior(pre_work, pre_clauses);
        if matches!(outcome, EngineResult::Proved { .. }) {
            *reconstructor = conj_rec;
        }
        outcome
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    #[test]
    fn root_conj_cache_reuses_conjuncts_across_passes_with_consistent_imports() {
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let p0 = ctx
            .scoped_term(&CanonicalTerm::Global(1))
            .unwrap()
            .close()
            .unwrap();
        let p1 = ctx
            .scoped_term(&CanonicalTerm::Global(2))
            .unwrap()
            .close()
            .unwrap();
        let p2 = ctx
            .scoped_term(&CanonicalTerm::imp(
                CanonicalTerm::Global(3),
                CanonicalTerm::Global(4),
            ))
            .unwrap()
            .close()
            .unwrap();
        let p3 = ctx
            .scoped_term(&CanonicalTerm::Global(3))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "p0",
                fact: &p0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "p1",
                fact: &p1,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "p2",
                fact: &p2,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "p3",
                fact: &p3,
                source: PremiseSource::Imported,
            },
        ];
        // Goal: p0 ∧ (p1 ∧ Global(4)), with non-zero import_base = 2!
        let goal_term = CanonicalTerm::and(
            CanonicalTerm::Global(1),
            CanonicalTerm::and(CanonicalTerm::Global(2), CanonicalTerm::Global(4)),
        );
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 2,
        };

        let mut cache = RootConjCache::new(&problem);

        // Pass 1: tiny budget enough for `direct` pre-sweep to cache p0 & p1, but fail on Global(4).
        let mut rec1 = ProofReconstructor::new(&ctx, &prems, 2, 1024);
        let mut budget1 = BudgetTracker::new(SolverBudget {
            max_work: 16,
            ..Default::default()
        });
        let res1 = run_with_cache(&problem, &mut budget1, &mut rec1, Some(&mut cache));
        assert!(
            matches!(res1, EngineResult::Incomplete { .. }),
            "pass 1 should fail on third conjunct under tiny budget"
        );
        assert!(
            cache.cached_len() >= 1,
            "pass 1 must cache proved conjuncts in RootConjCache"
        );
        assert!(
            rec1.used_premises_slice().is_empty(),
            "failed split_conjunction must leave caller reconstructor imports clean"
        );

        // Pass 2: Tier-2 budget with fresh reconstructor reuses cached conjuncts & proves Global(4).
        let mut rec2 = ProofReconstructor::new(&ctx, &prems, 2, 4096);
        let mut budget2 = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4096,
            ..Default::default()
        });
        let EngineResult::Proved { proof, .. } =
            run_with_cache(&problem, &mut budget2, &mut rec2, Some(&mut cache))
        else {
            panic!("pass 2 must prove conjunction using cached leaves");
        };
        let used = rec2.into_used_premises();
        let pad = felix_core::check_canonical_core(ctx.global_typing(), &CanonicalTerm::Truth)
            .unwrap();
        let mut imports = vec![pad.clone(), pad];
        for &ix in &used {
            imports.push(prems[ix].fact.clone());
        }
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay of RootConjCache proof with import_base=2 must succeed");
        assert_eq!(replayed.term(), goal.term());
    }

    #[test]
    fn root_conj_cache_shares_across_declared_subset_and_full_views_with_replay() {
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let p0 = ctx
            .scoped_term(&CanonicalTerm::Global(10))
            .unwrap()
            .close()
            .unwrap();
        let p1 = ctx
            .scoped_term(&CanonicalTerm::Global(11))
            .unwrap()
            .close()
            .unwrap();
        let p2 = ctx
            .scoped_term(&CanonicalTerm::imp(
                CanonicalTerm::Global(12),
                CanonicalTerm::Global(13),
            ))
            .unwrap()
            .close()
            .unwrap();
        let p3 = ctx
            .scoped_term(&CanonicalTerm::Global(12))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "decl0",
                fact: &p0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "extra1",
                fact: &p1,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "decl2",
                fact: &p2,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "decl3",
                fact: &p3,
                source: PremiseSource::Imported,
            },
        ];
        // Goal: p0 ∧ (p1 ∧ Global(13)), import_base = 2.
        let goal_term = CanonicalTerm::and(
            CanonicalTerm::Global(10),
            CanonicalTerm::and(CanonicalTerm::Global(11), CanonicalTerm::Global(13)),
        );
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let root_problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 2,
        };
        let mut cache = RootConjCache::new(&root_problem);

        // Pass 1: run on `declared` subset `[0, 2, 3]` (omitting `extra1` at root index 1!).
        // Conjunct 0 (`Global(10)`) is proved & cached; Conjunct 1 (`Global(11)`) cannot be proved in subset.
        let declared_ixs = [0usize, 2, 3];
        let chosen: Vec<_> = declared_ixs.iter().map(|&i| prems[i].clone()).collect();
        let focused = SolverProblem {
            premises: &chosen,
            ..root_problem.clone()
        };
        let root_rec1 = ProofReconstructor::new(&ctx, &prems, 2, 2_048);
        let mut sub_rec1 = root_rec1
            .with_premise_subset_view(&declared_ixs, &chosen)
            .unwrap();
        let mut b1 = BudgetTracker::new(SolverBudget {
            max_work: 256,
            ..Default::default()
        });
        let res1 = run_with_cache(&focused, &mut b1, &mut sub_rec1, Some(&mut cache));
        assert!(matches!(res1, EngineResult::Incomplete { .. }));
        assert!(
            cache.cached_len() >= 1,
            "subset pass must populate RootConjCache using root premise slots"
        );

        // Pass 2: run on full `root_problem`; must reuse cached Conjunct 0 at 0 work and prove all 3.
        let mut rec2 = ProofReconstructor::new(&ctx, &prems, 2, 4_096);
        let mut b2 = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let EngineResult::Proved { proof, .. } =
            run_with_cache(&root_problem, &mut b2, &mut rec2, Some(&mut cache))
        else {
            panic!("full pass must prove conjunction reusing declared-subset cache");
        };
        let used = rec2.into_used_premises();
        let pad = felix_core::check_canonical_core(ctx.global_typing(), &CanonicalTerm::Truth)
            .unwrap();
        let mut imports = vec![pad.clone(), pad];
        for &ix in &used {
            imports.push(prems[ix].fact.clone());
        }
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay of cross-view RootConjCache proof must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r42a_suffix_compatible_root_conj_cache_weakens_and_tier1_forwards_conjuncts() {
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let h_base = root.scoped_term(&CanonicalTerm::Global(1)).unwrap();
        let base_ctx = root.extend_hypothesis(h_base);
        let p0 = base_ctx
            .scoped_term(&CanonicalTerm::imp(
                CanonicalTerm::Global(1),
                CanonicalTerm::Global(2),
            ))
            .unwrap()
            .close()
            .unwrap();
        let p1 = base_ctx
            .scoped_term(&CanonicalTerm::imp(
                CanonicalTerm::Global(2),
                CanonicalTerm::Global(3),
            ))
            .unwrap()
            .close()
            .unwrap();
        let p2 = base_ctx
            .scoped_term(&CanonicalTerm::Global(4))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "g1_to_g2",
                fact: &p0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "g2_to_g3",
                fact: &p1,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "g4",
                fact: &p2,
                source: PremiseSource::Imported,
            },
        ];

        // Part A: Suffix-compatible `RootConjCache`: populate cache in `base_ctx`, then reuse
        // cached proofs inside an extended context with 2 prepended hypotheses via O(1) weakening.
        let goal_a = base_ctx
            .scoped_term(&CanonicalTerm::and(
                CanonicalTerm::Global(1),
                CanonicalTerm::Global(4),
            ))
            .unwrap();
        let prob_a = SolverProblem {
            ctx: &base_ctx,
            goal: &goal_a,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut cache = RootConjCache::new(&prob_a);
        // Pass 1 on subset `[0]` caches `Global(1)` (proved from `base_ctx`), misses `Global(4)`.
        let decl = [0usize];
        let chosen = vec![prems[0].clone()];
        let sub_prob = SolverProblem {
            premises: &chosen,
            ..prob_a.clone()
        };
        let root_rec1 = ProofReconstructor::new(&base_ctx, &prems, 0, 2_048);
        let mut sub_rec1 = root_rec1
            .with_premise_subset_view(&decl, &chosen)
            .unwrap();
        let mut b1 = BudgetTracker::new(SolverBudget {
            max_work: 128,
            ..Default::default()
        });
        assert!(matches!(
            run_with_cache(&sub_prob, &mut b1, &mut sub_rec1, Some(&mut cache)),
            EngineResult::Incomplete { .. }
        ));
        assert_eq!(cache.cached_len(), 1);

        // Extend `base_ctx` with 2 prepended hypotheses (`extra_0`, `extra_1`) and check `bind_base_ctx`.
        let h_ex0 = base_ctx.scoped_term(&CanonicalTerm::Global(50)).unwrap();
        let ext_ctx = base_ctx.extend_hypothesis(h_ex0);
        let h_ex1 = ext_ctx.scoped_term(&CanonicalTerm::Global(51)).unwrap();
        let ext_ctx = ext_ctx.extend_hypothesis(h_ex1);
        assert_eq!(cache.bind_base_ctx(&ext_ctx), Some(2));
        // Build a branch directly on `ext_ctx` sharing `prob_a`'s root_ctx_addr and verify replay!
        let goal_ext = ext_ctx.scoped_term(goal_a.term()).unwrap();
        let branch = Branch {
            root_problem: &prob_a,
            root_ctx_addr: std::ptr::from_ref(prob_a.ctx) as usize,
            depth: 0,
            goal_unfolds: 0,
            max_goal_unfolds: MAX_GOAL_UNFOLDS,
            work_ctx: ext_ctx.clone(),
            work_goal: goal_ext.clone(),
            unpacked_ex_hyps: BTreeSet::new(),
            unfolded_hyps: BTreeSet::new(),
            skip_direct: false,
            skip_front: false,
        };
        let mut rec_ext = ProofReconstructor::new(&ext_ctx, &prems, 0, 4_096);
        let mut b_ext = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        let EngineResult::Proved { proof: pf_ext, .. } =
            branch.split_conjunction(&mut b_ext, &mut rec_ext, Some(&mut cache))
        else {
            panic!("suffix-compatible RootConjCache must weaken cached leaves and prove");
        };
        // Cache must remain at 1 (leaves proved with `k > 0` extra hyps must NOT be written back).
        assert_eq!(cache.cached_len(), 1);
        let used_ext = rec_ext.into_used_premises();
        let imports_ext: Vec<_> = used_ext.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep_ext = replay_derivation(
            ext_ctx.foundation(),
            ext_ctx.global_typing(),
            &imports_ext,
            ext_ctx.types(),
            ext_ctx.hypotheses(),
            pf_ext.derivation(),
        )
        .expect("kernel replay of weakened RootConjCache proof must succeed");
        assert_eq!(rep_ext.term(), goal_ext.term());

        // Part B: Tier-1 sequential conjunct hypothesis forwarding (`forward_a`):
        // Goal `Global(2) ∧ Global(3)` under Tier-1 where `Global(2)` is forwarded to prove `Global(3)`.
        let goal_b = base_ctx
            .scoped_term(&CanonicalTerm::and(
                CanonicalTerm::Global(2),
                CanonicalTerm::Global(3),
            ))
            .unwrap();
        let prob_b = SolverProblem {
            ctx: &base_ctx,
            goal: &goal_b,
            premises: &prems[..2],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec_b = ProofReconstructor::new(&base_ctx, &prems[..2], 0, 2_048);
        let mut b_t1 = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        let EngineResult::Proved {
            proof: pf_b,
            clauses_generated,
            ..
        } = run(&prob_b, &mut b_t1, &mut rec_b)
        else {
            panic!("Tier-1 sequential conjunct forwarding must prove Global(2) ∧ Global(3)");
        };
        assert_eq!(clauses_generated, 0);
        let used_b = rec_b.into_used_premises();
        let imports_b: Vec<_> = used_b.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep_b = replay_derivation(
            base_ctx.foundation(),
            base_ctx.global_typing(),
            &imports_b,
            base_ctx.types(),
            base_ctx.hypotheses(),
            pf_b.derivation(),
        )
        .expect("kernel replay of Tier-1 forwarded conjunction must succeed");
        assert_eq!(rep_b.term(), goal_b.term());
    }
}
