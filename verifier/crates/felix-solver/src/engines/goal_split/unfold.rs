use super::*;

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn unfold_predicate(
        &self,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        if self.goal_unfolds < self.max_goal_unfolds {
            if let Some(pdef) = find_best_goal_pred_def(
                &self.work_ctx,
                self.work_goal.term(),
                self.root_problem,
                budget.is_tier2(),
            ) {
                let mut rec_unf = reconstructor.clone();
                type InstUnfoldRes<T> = Result<
                    (
                        BuiltProof<T>,
                        Option<BuiltProof<T>>,
                        Vec<usize>,
                        ScopedCheckedCore<T>,
                    ),
                    ReconstructError,
                >;
                let inst_res = (|| -> InstUnfoldRes<G> {
                    let mut pf = match pdef.source {
                        ExtSource::Premise(ix) => rec_unf.use_premise_in(&self.work_ctx, ix)?,
                        ExtSource::Hyp(ix) => rec_unf.use_hypothesis_in(&self.work_ctx, ix)?,
                    };
                    for a in &pdef.args {
                        let a_sc = self
                            .work_ctx
                            .scoped_term(a)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = rec_unf.prove_forall_elim(pf, a_sc)?;
                    }
                    let mut aux_pf: Option<BuiltProof<G>> = None;
                    let mut guard_order: Vec<usize> = Vec::new();
                    let sub_t = match &pdef.kind {
                        GoalRuleKind::UnguardedIff => {
                            pf = if pdef.flipped {
                                pf
                            } else {
                                rec_unf.prove_symm_in(&self.work_ctx, pf)?
                            };
                            match pf.statement().term() {
                                CanonicalTerm::Eq(CoreType::Prop, u, g)
                                    if g.as_ref() == self.work_goal.term() =>
                                {
                                    u.as_ref().clone()
                                }
                                _ => return Err(ReconstructError::CoreCheck),
                            }
                        }
                        GoalRuleKind::GuardedIff { num_guards } => {
                            let mut cur = pf.statement().term();
                            let mut guards: Vec<CanonicalTerm<G>> = Vec::with_capacity(*num_guards);
                            for _ in 0..*num_guards {
                                if let CanonicalTerm::Imp(h, rest) = cur {
                                    guards.push(h.as_ref().clone());
                                    cur = rest.as_ref();
                                } else {
                                    return Err(ReconstructError::CoreCheck);
                                }
                            }
                            let rhs_t = match cur {
                                CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                                    if pdef.flipped {
                                        if r.as_ref() != self.work_goal.term() {
                                            return Err(ReconstructError::CoreCheck);
                                        }
                                        l.as_ref().clone()
                                    } else {
                                        if l.as_ref() != self.work_goal.term() {
                                            return Err(ReconstructError::CoreCheck);
                                        }
                                        r.as_ref().clone()
                                    }
                                }
                                _ => return Err(ReconstructError::CoreCheck),
                            };
                            let mut acc = rhs_t;
                            for g in guards.into_iter().rev() {
                                acc = CanonicalTerm::And(Arc::new(g), Arc::new(acc));
                            }
                            acc
                        }
                        GoalRuleKind::GuardedHorn { num_guards } => {
                            let mut cur = pf.statement().term();
                            let mut guards: Vec<CanonicalTerm<G>> = Vec::with_capacity(*num_guards);
                            for _ in 0..*num_guards {
                                if let CanonicalTerm::Imp(h, rest) = cur {
                                    guards.push(h.as_ref().clone());
                                    cur = rest.as_ref();
                                } else {
                                    return Err(ReconstructError::CoreCheck);
                                }
                            }
                            if cur != self.work_goal.term() || guards.is_empty() {
                                return Err(ReconstructError::CoreCheck);
                            }
                            // Prove quantifier-free/atomic guards (e.g. `A = dom(f)`) before
                            // quantified guards (`∀x ∈ dom(f). ...`) so sequential conjunct
                            // forwarding (`forward_a`) makes proved equalities available inside
                            // later quantified guards.
                            guard_order = (0..guards.len()).collect();
                            guard_order.sort_by_key(|&i| (has_quantifier(&guards[i]), i));
                            let mut iter = guard_order.iter().rev();
                            let last_ix = *iter.next().ok_or(ReconstructError::CoreCheck)?;
                            let mut acc = guards[last_ix].clone();
                            for &ix in iter {
                                acc = CanonicalTerm::And(Arc::new(guards[ix].clone()), Arc::new(acc));
                            }
                            acc
                        }
                        GoalRuleKind::ComprehensionInduction {
                            take_right,
                            ind_source,
                            ind_args,
                            num_guards,
                            ..
                        } => {
                            let (atom_t, conj_t) = match pf.statement().term() {
                                CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                                    if pdef.flipped {
                                        (r.as_ref().clone(), l.as_ref().clone())
                                    } else {
                                        (l.as_ref().clone(), r.as_ref().clone())
                                    }
                                }
                                _ => return Err(ReconstructError::CoreCheck),
                            };
                            let Some((_, b0, b1)) = extract_conj(&conj_t) else {
                                return Err(ReconstructError::CoreCheck);
                            };
                            if (if *take_right { b1 } else { b0 }) != self.work_goal.term() {
                                return Err(ReconstructError::CoreCheck);
                            }
                            let mut ind_pf = match *ind_source {
                                ExtSource::Premise(ix) => {
                                    rec_unf.use_premise_in(&self.work_ctx, ix)?
                                }
                                ExtSource::Hyp(ix) => {
                                    rec_unf.use_hypothesis_in(&self.work_ctx, ix)?
                                }
                            };
                            for a in ind_args {
                                let a_sc = self
                                    .work_ctx
                                    .scoped_term(a)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                ind_pf = rec_unf.prove_forall_elim(ind_pf, a_sc)?;
                            }
                            let mut cur = ind_pf.statement().term();
                            let mut guards: Vec<CanonicalTerm<G>> = Vec::with_capacity(*num_guards);
                            for _ in 0..*num_guards {
                                if let CanonicalTerm::Imp(h, rest) = cur {
                                    guards.push(h.as_ref().clone());
                                    cur = rest.as_ref();
                                } else {
                                    return Err(ReconstructError::CoreCheck);
                                }
                            }
                            if cur != &atom_t || guards.is_empty() {
                                return Err(ReconstructError::CoreCheck);
                            }
                            aux_pf = Some(ind_pf);
                            let mut iter = guards.into_iter().rev();
                            let mut acc = iter.next().ok_or(ReconstructError::CoreCheck)?;
                            for g in iter {
                                acc = CanonicalTerm::And(Arc::new(g), Arc::new(acc));
                            }
                            acc
                        }
                    };
                    let sub_sc = self
                        .work_ctx
                        .scoped_term(&sub_t)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    Ok((pf, aux_pf, guard_order, sub_sc))
                })();

                if let Ok((inst_pf, aux_ind_pf, guard_order, unfolded_sc)) = inst_res {
                    let dead_end_unfold = pdef.is_dead_end;
                    let mut prior_leaf_w = 0usize;
                    let mut prior_leaf_c = 0usize;
                    if dead_end_unfold {
                        let cap_leaf =
                            crate::engines::percent(budget.remaining_work(), 75).max(1);
                        let mut leaf_rec = reconstructor.clone();
                        match budget.run_capped(cap_leaf, |child| {
                            self.solve_leaf(child, &mut leaf_rec)
                        }) {
                            EngineResult::Proved {
                                proof,
                                work_used,
                                clauses_generated,
                            } => {
                                *reconstructor = leaf_rec;
                                return EngineResult::Proved {
                                    proof,
                                    work_used,
                                    clauses_generated,
                                };
                            }
                            EngineResult::Incomplete {
                                reason,
                                work_used,
                                clauses_generated,
                            } => {
                                if reason.is_rejected()
                                    || leaf_rec.rejection().is_some()
                                    || budget.remaining_work() == 0
                                {
                                    return EngineResult::Incomplete {
                                        reason: leaf_rec.rejection().unwrap_or(reason),
                                        work_used,
                                        clauses_generated,
                                    };
                                }
                                prior_leaf_w = work_used;
                                prior_leaf_c = clauses_generated;
                            }
                        }
                    }
                    let cap_unf = if dead_end_unfold {
                        budget.remaining_work()
                    } else {
                        let cap_pct = if budget.is_tier2() { 80 } else { 65 };
                        crate::engines::percent(budget.remaining_work(), cap_pct).max(1)
                    };
                    match budget.run_capped(cap_unf, |child| {
                        solve_decomposed(
                            &self.work_ctx,
                            &unfolded_sc,
                            self.root_problem,
                            self.depth,
                            self.goal_unfolds + 1,
                            &self.unpacked_ex_hyps,
                            &self.unfolded_hyps,
                            child,
                            &mut rec_unf,
                        )
                    }) {
                        EngineResult::Proved {
                            proof: pf_unf,
                            work_used: w1,
                            clauses_generated: c1,
                        } => {
                            let w_tot = prior_leaf_w.saturating_add(w1);
                            let c_tot = prior_leaf_c.saturating_add(c1);
                            let rebuilt = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                match &pdef.kind {
                                    GoalRuleKind::UnguardedIff => {
                                        rec_unf.prove_eq_mp(inst_pf, pf_unf)
                                    }
                                    GoalRuleKind::GuardedIff { num_guards } => {
                                        let mut rule_pf = inst_pf;
                                        let mut cur_conj = pf_unf;
                                        for _ in 0..*num_guards {
                                            let pf_h = rec_unf.prove_and_left(cur_conj.clone())?;
                                            cur_conj = rec_unf.prove_and_right(cur_conj)?;
                                            rule_pf = rec_unf.prove_imp_elim(rule_pf, pf_h)?;
                                        }
                                        let bwd_eq = if pdef.flipped {
                                            rule_pf
                                        } else {
                                            rec_unf.prove_symm_in(&self.work_ctx, rule_pf)?
                                        };
                                        rec_unf.prove_eq_mp(bwd_eq, cur_conj)
                                    }
                                    GoalRuleKind::GuardedHorn { num_guards } => {
                                        let mut proved_guards: Vec<Option<BuiltProof<G>>> =
                                            vec![None; *num_guards];
                                        let mut cur_conj = pf_unf;
                                        for (pos, &orig_ix) in guard_order.iter().enumerate() {
                                            let pf_h = if pos + 1 < *num_guards {
                                                let left =
                                                    rec_unf.prove_and_left(cur_conj.clone())?;
                                                cur_conj = rec_unf.prove_and_right(cur_conj)?;
                                                left
                                            } else {
                                                cur_conj.clone()
                                            };
                                            proved_guards[orig_ix] = Some(pf_h);
                                        }
                                        let mut rule_pf = inst_pf;
                                        for pf_h in proved_guards {
                                            let pf_h = pf_h.ok_or(ReconstructError::CoreCheck)?;
                                            rule_pf = rec_unf.prove_imp_elim(rule_pf, pf_h)?;
                                        }
                                        Ok(rule_pf)
                                    }
                                    GoalRuleKind::ComprehensionInduction {
                                        take_right,
                                        is_classical,
                                        num_guards,
                                        ..
                                    } => {
                                        let mut ind_pf =
                                            aux_ind_pf.ok_or(ReconstructError::CoreCheck)?;
                                        let mut cur_conj = pf_unf;
                                        for _ in 0..(*num_guards - 1) {
                                            let pf_h = rec_unf.prove_and_left(cur_conj.clone())?;
                                            cur_conj = rec_unf.prove_and_right(cur_conj)?;
                                            ind_pf = rec_unf.prove_imp_elim(ind_pf, pf_h)?;
                                        }
                                        let pf_atom = rec_unf.prove_imp_elim(ind_pf, cur_conj)?;
                                        let fwd_eq = if pdef.flipped {
                                            rec_unf.prove_symm_in(&self.work_ctx, inst_pf)?
                                        } else {
                                            inst_pf
                                        };
                                        let pf_and = rec_unf.prove_eq_mp(fwd_eq, pf_atom)?;
                                        if *is_classical {
                                            let conj_term = pf_and.statement().term().clone();
                                            let Some((_, b0, b1)) = extract_conj(&conj_term) else {
                                                return Err(ReconstructError::CoreCheck);
                                            };
                                            if *take_right {
                                                let b1_sc = self
                                                    .work_ctx
                                                    .scoped_term(b1)
                                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                                rec_unf.prove_classical_and_right_in(
                                                    &self.work_ctx,
                                                    b0,
                                                    b1_sc,
                                                    pf_and,
                                                )
                                            } else {
                                                let b0_sc = self
                                                    .work_ctx
                                                    .scoped_term(b0)
                                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                                rec_unf.prove_classical_and_left_in(
                                                    &self.work_ctx,
                                                    b0_sc,
                                                    b1,
                                                    pf_and,
                                                )
                                            }
                                        } else if *take_right {
                                            rec_unf.prove_and_right(pf_and)
                                        } else {
                                            rec_unf.prove_and_left(pf_and)
                                        }
                                    }
                                }
                            })();
                            match rebuilt {
                                Ok(pf_goal) => {
                                    *reconstructor = rec_unf;
                                    EngineResult::Proved {
                                        proof: pf_goal,
                                        work_used: w_tot,
                                        clauses_generated: c_tot,
                                    }
                                }
                                Err(_) => EngineResult::Incomplete {
                                    reason: IncompleteReason::ReconstructionLimit,
                                    work_used: w_tot,
                                    clauses_generated: c_tot,
                                },
                            }
                        }
                        EngineResult::Incomplete {
                            reason,
                            work_used: w1,
                            clauses_generated: c1,
                        } => {
                            let w_tot = prior_leaf_w.saturating_add(w1);
                            let c_tot = prior_leaf_c.saturating_add(c1);
                            if dead_end_unfold {
                                EngineResult::Incomplete {
                                    reason,
                                    work_used: w_tot,
                                    clauses_generated: c_tot,
                                }
                            } else {
                                self.solve_leaf(budget, reconstructor)
                                    .with_prior(w_tot, c_tot)
                            }
                        }
                    }
                } else {
                    self.solve_leaf(budget, reconstructor)
                }
            } else {
                self.solve_leaf(budget, reconstructor)
            }
        } else {
            self.solve_leaf(budget, reconstructor)
        }
    }
}

/// Detect a dead-end `UnguardedIff` unfolding: if any positive conjunct of `unfolded`
/// introduces a `Global(g)` that never occurs in any hypothesis of `ctx` nor in any
/// premise of `root_problem` other than `def_source`, unfolding that predicate cannot
/// close that conjunct on its own and should yield priority to `solve_leaf`.
pub(super) fn unfold_introduces_dead_end_global<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    root_problem: &SolverProblem<'_, G>,
    def_source: ExtSource,
    unfolded: &CanonicalTerm<G>,
) -> bool {
    if root_problem.premises.len() > 128 || ctx.hypotheses().len() > 128 {
        return false;
    }
    let mut conjuncts: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut stack: Vec<(&CanonicalTerm<G>, usize)> = vec![(unfolded, 0)];
    while let Some((node, d)) = stack.pop() {
        if d < 8 {
            if let Some((_, a, b)) = extract_conj(node) {
                stack.push((b, d + 1));
                stack.push((a, d + 1));
                continue;
            }
        }
        conjuncts.push(node);
        if conjuncts.len() >= 16 {
            break;
        }
    }
    if conjuncts.len() < 2 {
        return false;
    }
    let mut cand_globals: BTreeSet<&G> = BTreeSet::new();
    let mut nodes = 0usize;
    for c in &conjuncts {
        // Skip negative/implicative conjuncts where a fresh global might be an antecedent.
        if matches!(c, CanonicalTerm::Not(_) | CanonicalTerm::Imp(_, _)) {
            continue;
        }
        crate::dag::any([*c], |t| {
            nodes += 1;
            if nodes > 256 {
                return true;
            }
            if let CanonicalTerm::Global(g) = t {
                cand_globals.insert(g);
            }
            false
        });
        if nodes > 256 {
            break;
        }
    }
    if cand_globals.is_empty() {
        return false;
    }
    let mut remaining = cand_globals;
    let mut scan_term = |root: &CanonicalTerm<G>| -> bool {
        if remaining.is_empty() {
            return true;
        }
        crate::dag::any([root], |t| {
            if let CanonicalTerm::Global(g) = t {
                remaining.remove(g);
                if remaining.is_empty() {
                    return true;
                }
            }
            false
        });
        remaining.is_empty()
    };
    match def_source {
        ExtSource::Premise(def_ix) => {
            // For an imported premise definition, scan the original root context, root goal,
            // and other premises rather than `ctx` so synthetic hypotheses already unfolded
            // from `def_source` by `strip::HypUnfoldDef` cannot mask a dead-end global.
            for h in root_problem.ctx.hypotheses() {
                if scan_term(h.term()) {
                    return false;
                }
            }
            if scan_term(root_problem.goal.term()) {
                return false;
            }
            for (ix, p) in root_problem.premises.iter().enumerate() {
                if ix == def_ix {
                    continue;
                }
                if scan_term(p.fact.term()) {
                    return false;
                }
            }
        }
        ExtSource::Hyp(def_ix) => {
            for (ix, h) in ctx.hypotheses().iter().enumerate() {
                if ix == def_ix {
                    continue;
                }
                if scan_term(h.term()) {
                    return false;
                }
            }
            for p in root_problem.premises {
                if scan_term(p.fact.term()) {
                    return false;
                }
            }
        }
    }
    !remaining.is_empty()
}

fn has_quantifier<G>(term: &CanonicalTerm<G>) -> bool {
    crate::dag::any([term], |t| {
        matches!(t, CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..))
    })
}
