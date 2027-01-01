use super::*;

type Assignment<G> = (usize, Vec<Option<CanonicalTerm<G>>>);
type Instance<G> = (usize, Vec<CanonicalTerm<G>>);

mod concrete;
mod matches;
mod projections;

#[cfg(test)]
pub(super) use concrete::join_matches;
#[cfg(test)]
pub(super) use matches::goal_connected_bounds;

pub(super) struct Matches<G> {
    ordered: Vec<Assignment<G>>,
    local: BTreeSet<Assignment<G>>,
    goal: BTreeSet<Assignment<G>>,
    relevant_premise: BTreeSet<Assignment<G>>,
    connected: bool,
    trigger_head_present: bool,
    pub(super) complete_ground: bool,
}

impl<G: Clone + Ord> Reduction<G> {
    /// Report whether any individual universal filled its instance
    /// quota this round. Duplicate and failed attempts consume no slots.
    pub(super) fn instantiate(
        &mut self,
        round: &Round<G>,
        rules: &Rules<G>,
        cands: &Candidates<G>,
        index: Option<&occurrences::Index<'_, G, usize>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> bool {
        let max_total = max_ho_instances_total(budget);
        let mut at_quota = false;
        let goal_globals = matches::goal_globals(self.work_goal.term());
        let goal_bounds = matches::goal_connected_bounds(&self.work_ctx, self.work_goal.term());
        let mut ho_only_total = 0usize;
        let mut guard_index: Option<guarded::GuardIndex<G>> = None;
        let mut guard_credit = 0usize;
        for ax in &rules.ho_axioms {
            if self.total_ho_instances >= max_total || reconstructor.rejection().is_some() {
                break;
            }
            let Some(matches) = self.trigger_matches(
                ax,
                round,
                cands,
                &goal_globals,
                &goal_bounds,
                index,
                budget,
            ) else {
                return false;
            };
            let mut ax_inst_count = 0;
            let mut ho_only_covered = false;
            let mut has_grounded_proj = false;
            const MAX_HO_ONLY_TOTAL: usize = 32;
            if ho_only_total < MAX_HO_ONLY_TOTAL {
                let ho_proj_tuples = matches.projections(ax, cands, budget);
                // On a local retry, leave room for other cited schemas instead
                // of exhausting the shared quota on one trigger's projections.
                let proj_cap = if budget.local_retry
                    || ax.triggers.is_empty()
                    || budget.limit_expansion()
                    || budget.profile == crate::engines::SearchProfile::Opaque
                {
                    4
                } else if budget.is_tier2() {
                    12
                } else {
                    6
                };
                let mut proj_here = 0usize;
                for (proj_env_d, proj) in ho_proj_tuples {
                    if proj_here >= proj_cap
                        || ho_only_total >= MAX_HO_ONLY_TOTAL
                        || self.total_ho_instances >= max_total
                        || reconstructor.rejection().is_some()
                    {
                        break;
                    }
                    if !budget.consume_work(2) {
                        break;
                    }
                    let has_grounded_set = proj
                        .iter()
                        .zip(ax.prefix_types.iter())
                        .any(|(slot, ty)| *ty == CoreType::Set && slot.is_some());
                    let mut trial_rec = reconstructor.clone();
                    let Ok(inst_pf) = prove_ho_only_instance(
                        &self.work_ctx,
                        ax,
                        proj_env_d,
                        &proj,
                        &mut trial_rec,
                        budget,
                    ) else {
                        continue;
                    };
                    let extra_w = term_size_bounded(inst_pf.statement().term(), 512) / 64;
                    if extra_w > 0 && !budget.consume_work(extra_w) {
                        break;
                    }
                    if !ax.triggers.is_empty() && has_grounded_set {
                        has_grounded_proj = true;
                    }
                    if budget.is_tier2() {
                        let mut inner_b = inst_pf.statement().term();
                        while let CanonicalTerm::Forall(_, b) = inner_b {
                            inner_b = b.as_ref();
                        }
                        if matches!(inner_b, CanonicalTerm::Eq(CoreType::Prop, _, _)) {
                            ho_only_covered = true;
                        }
                    }
                    if !self.install_instance_from(ax.source, inst_pf) {
                        continue;
                    }
                    *reconstructor = trial_rec;
                    ho_only_total += 1;
                    proj_here += 1;
                    ax_inst_count += 1;
                }
            }
            let already_tried = self.tried_ho_insts.get(&ax.source);
            let mut partial_ho_insts: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
            let mut exact_concrete = 0usize;
            let concrete_insts = matches.concrete(
                ax,
                cands,
                ho_only_covered,
                has_grounded_proj,
                already_tried,
                &mut partial_ho_insts,
                &mut exact_concrete,
                budget,
            );
            // High-arity partial HO instantiation + inline `HO-DER` (`k >= 5`, `bound >= 4`,
            // `1..=8` unbound): instantiate the matched slots, run inline `HO-DER` to eliminate
            // remaining definitionally-bound HO variables, and install ONLY when every unbound
            // HO binder is eliminated (`rem_ho_foralls == 0`) so un-eliminated HO bloat can never
            // pollute `work_ctx` or `superposition`!
            if ax.prefix_types.len() >= 5 && !partial_ho_insts.is_empty() {
                let partial_limit = if exact_concrete == 0 { 3 } else { 2 };
                for partial_slots in partial_ho_insts.iter().take(partial_limit) {
                    if self.total_ho_instances >= max_total
                        || ax_inst_count >= MAX_HO_INSTANCES_PER_AXIOM
                        || reconstructor.rejection().is_some()
                    {
                        break;
                    }
                    if !budget.consume_work(2) {
                        break;
                    }
                    let mut trial_rec = reconstructor.clone();
                    let Ok(mut inst_pf) = prove_partial_ho_instance(
                        &self.work_ctx,
                        ax,
                        partial_slots,
                        &mut trial_rec,
                        budget,
                    ) else {
                        continue;
                    };
                    match ho_der::eliminate_inline(
                        &self.work_ctx,
                        inst_pf.clone(),
                        budget,
                        &mut trial_rec,
                    ) {
                        Ok(elim_pf) => inst_pf = elim_pf,
                        Err(e) if e.reason().is_rejected() => return false,
                        Err(_) => continue,
                    }
                    // Require ALL remaining outer HO binders to be eliminated by inline `HO-DER`!
                    let mut has_rem_ho = false;
                    let mut cur_t = inst_pf.statement().term();
                    while let CanonicalTerm::Forall(ty, b) = cur_t {
                        if *ty != CoreType::Set {
                            has_rem_ho = true;
                            break;
                        }
                        cur_t = b.as_ref();
                    }
                    if has_rem_ho {
                        continue;
                    }
                    if matches!(
                        inst_pf.statement().term(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(CoreType::Set, _)
                    ) {
                        let gidx = guard_index.get_or_insert_with(|| {
                            guarded::GuardIndex::build(
                                &self.work_ctx,
                                round,
                                budget,
                                &mut guard_credit,
                            )
                        });
                        let mut shed_rec = trial_rec.clone();
                        match guarded::discharge_leading_guards(
                            &self.work_ctx,
                            inst_pf.clone(),
                            gidx,
                            budget,
                            &mut guard_credit,
                            &mut shed_rec,
                        ) {
                            Ok(shed_pf) => {
                                trial_rec = shed_rec;
                                inst_pf = shed_pf;
                            }
                            Err(e) if e.reason().is_rejected() => return false,
                            Err(_) => {}
                        }
                    }
                    let extra_w = term_size_bounded(inst_pf.statement().term(), 512) / 64;
                    if extra_w > 0 && !budget.consume_work(extra_w) {
                        break;
                    }
                    if !self.install_instance_from(ax.source, inst_pf) {
                        continue;
                    }
                    *reconstructor = trial_rec;
                    ax_inst_count += 1;
                }
            }
            for (env_d, args) in concrete_insts {
                if self.total_ho_instances >= max_total
                    || ax_inst_count >= MAX_HO_INSTANCES_PER_AXIOM
                    || reconstructor.rejection().is_some()
                {
                    break;
                }
                if !budget.consume_work(2) {
                    break;
                }
                if ax.symm_cong_pair.is_some() && !ax.triggers.is_empty() && !ho_only_covered {
                    let norm_args: Vec<CanonicalTerm<G>> =
                        args.iter().map(|t| beta_norm(t, budget)).collect();
                    self.tried_ho_insts
                        .entry(ax.source)
                        .or_default()
                        .insert((env_d, norm_args));
                }
                let mut trial_rec = reconstructor.clone();
                let Ok(mut inst_pf) =
                    prove_ho_instance(&self.work_ctx, ax, env_d, &args, &mut trial_rec, budget)
                else {
                    continue;
                };
                // Shed proved leading guards (including vacuous/guarded `∀x:Set.` wrappers,
                // quantified sort-closure guards, and proved conjuncts of `(A & B) => C`) cleanly
                // before installing into `work_ctx` so Superposition receives unbloated clauses!
                if env_d == 0
                    && matches!(
                        inst_pf.statement().term(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(CoreType::Set, _)
                    )
                {
                    let gidx = guard_index.get_or_insert_with(|| {
                        guarded::GuardIndex::build(&self.work_ctx, round, budget, &mut guard_credit)
                    });
                    let mut shed_rec = trial_rec.clone();
                    match guarded::discharge_leading_guards(
                        &self.work_ctx,
                        inst_pf.clone(),
                        gidx,
                        budget,
                        &mut guard_credit,
                        &mut shed_rec,
                    ) {
                        Ok(shed_pf) => {
                            trial_rec = shed_rec;
                            inst_pf = shed_pf;
                        }
                        Err(e) if e.reason().is_rejected() => return false,
                        Err(_) => {}
                    }
                }
                // Auto-discharge trivial pure-logic induction premises (`Base ∧ Step => ∀x. x = c0 ∨ ∃y. x = c1(y)`)
                // produced by `exhaustion_lams` so downstream `goal_split` and `superposition`
                // directly see the clean unguarded constructor exhaustion theorem!
                if env_d == 0
                    && budget.is_tier2()
                    && !cands.exhaustion_lams.is_empty()
                    && args.iter().any(|a| cands.exhaustion_lams.contains(a))
                    && matches!(inst_pf.statement().term(), CanonicalTerm::Imp(_, _))
                {
                    let mut dis_rec = trial_rec.clone();
                    if let Some(clean_pf) = discharge_exhaustion_implication(
                        &self.work_ctx,
                        inst_pf.clone(),
                        budget,
                        &mut dis_rec,
                    ) {
                        trial_rec = dis_rec;
                        inst_pf = clean_pf;
                    }
                    if trial_rec.rejection().is_some() || budget.rejection().is_some() {
                        return false;
                    }
                }
                let extra_w = term_size_bounded(inst_pf.statement().term(), 512) / 64;
                if extra_w > 0 && !budget.consume_work(extra_w) {
                    break;
                }
                if !self.install_instance_from(ax.source, inst_pf) {
                    continue;
                }
                *reconstructor = trial_rec;
                ax_inst_count += 1;
            }
            at_quota |= ax_inst_count >= MAX_HO_INSTANCES_PER_AXIOM;
        }
        at_quota
    }

    /// Commit only genuinely new statements. A failed or duplicate trial
    /// leaves both the proof reconstructor and the working scope unchanged.
    fn install_instance_from(&mut self, source: FactRef, inst_pf: BuiltProof<G>) -> bool {
        let stmt_t = inst_pf.statement().term().clone();
        if self.known_hyps.contains(&stmt_t) || !self.derived_instances.insert(stmt_t.clone()) {
            return false;
        }
        let stmt = inst_pf.statement().clone();
        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
        self.wrappers
            .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
        self.known_hyps.insert(stmt_t);
        if let FactRef::Premise(p_ix) = source {
            self.instantiated_ho_premises.insert(p_ix);
        }
        self.total_ho_instances += 1;
        self.progress = true;
        true
    }
}

/// Discharge trivial pure-equality induction obligations (`Base ∧ Step` or curried `Base`, `Step`)
/// on an `exhaustion_lams` instance using ZERO external premises inside a tiny work cap, yielding
/// the clean unguarded constructor exhaustion theorem `∀x:Set. x = c0 ∨ ∃y. x = c1(y) ∨ ...`.
fn discharge_exhaustion_implication<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut pf: BuiltProof<G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut discharged_any = false;
    for _ in 0..3 {
        let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
            break;
        };
        if term_size_bounded(ant, 160) > 160 || budget.remaining_work() < 512 {
            break;
        }
        let Ok(ant_sc) = ctx.scoped_term(ant) else {
            break;
        };
        let sub = SolverProblem {
            ctx,
            goal: &ant_sc,
            premises: &[],
            task_mode: crate::SolverTaskMode::Theorem,
            import_base: reconstructor.import_base(),
        };
        let mut proved_ant: Option<BuiltProof<G>> = None;
        for (run_fn, cap, force_t1) in [
            (
                crate::engines::direct::run
                    as fn(
                        &SolverProblem<'_, G>,
                        &mut BudgetTracker,
                        &mut ProofReconstructor<'_, G>,
                    ) -> EngineResult<G>,
                48usize,
                false,
            ),
            (crate::engines::prop_inst::run, 128usize, false),
            (crate::engines::superposition::run, 384usize, true),
        ] {
            let eff = cap.min(budget.remaining_work() / 4);
            if eff < 16 {
                break;
            }
            let mut sub_rec = reconstructor.with_context(ctx);
            let outcome = if force_t1 {
                budget.run_tier1_capped(eff, |b| run_fn(&sub, b, &mut sub_rec))
            } else {
                budget.run_capped(eff, |b| run_fn(&sub, b, &mut sub_rec))
            };
            if sub_rec.rejection().is_some()
                || budget.rejection().is_some()
                || matches!(
                    outcome,
                    EngineResult::Incomplete { reason, .. } if reason.is_rejected()
                )
            {
                return None;
            }
            if let EngineResult::Proved { proof, .. } = outcome {
                if proof.statement().term() == ant_sc.term() {
                    reconstructor.commit_context_child(sub_rec);
                    proved_ant = Some(proof);
                    break;
                }
            }
        }
        let Some(ant_pf) = proved_ant else {
            break;
        };
        match reconstructor.prove_imp_elim(pf.clone(), ant_pf) {
            Ok(next_pf) => {
                pf = next_pf;
                discharged_any = true;
            }
            Err(err) if err.reason().is_rejected() => return None,
            Err(_) => break,
        }
    }
    discharged_any.then_some(pf)
}
