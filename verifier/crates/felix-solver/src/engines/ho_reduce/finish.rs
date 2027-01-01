use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn finish(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        search: &mut Search<'_, '_, G>,
    ) -> Attempt<G> {
        if let Some(proof) = self.try_witness(problem, depth, search)? {
            return Ok(proof);
        }
        search.ready()?;
        let Depth {
            witness: ex_depth,
            ext: ext_depth,
            boolean: bool_depth,
            ind: ind_depth,
        } = depth;
        let work_ctx = &self.work_ctx;
        let work_goal = &self.work_goal;
        let known_hyps = &self.known_hyps;
        let eliminated_church_disj = self.eliminated_church_disj;
        // --- Phase 4.6 & Phase 5: FunExt / PropExt / Goal-Head Congruence / $o Case Split + FOF ---
        let wg_eq = work_goal.term().clone();
        let can_fun_ext = ext_depth < MAX_EXT_DEPTH
            && matches!(&wg_eq, CanonicalTerm::Eq(CoreType::Arrow(_, _), l, r) if l != r);
        let can_prop_ext = ext_depth < (if ex_depth > 0 { 2 } else { MAX_EXT_DEPTH })
            && matches!(&wg_eq, CanonicalTerm::Eq(CoreType::Prop, a, b) if a != b);
        let prefer_fun_ext_first = can_fun_ext
            && (ext_depth > 0
                || ex_depth > 0
                || matches!(
                    &wg_eq,
                    CanonicalTerm::Eq(CoreType::Arrow(_, _), l, r)
                        if matches!(l.as_ref(), CanonicalTerm::Lam(_, _))
                            || matches!(r.as_ref(), CanonicalTerm::Lam(_, _))
                ));
        let prefer_prop_ext_first =
            can_prop_ext && (ext_depth > 0 || ex_depth > 0 || has_ho_quantifier(&wg_eq));

        // Check Goal-Head Congruence eligibility: `h @ a_0 ... @ a_{k-1} = h @ b_0 ... @ b_{k-1}`
        // where at least one differing argument has non-`Set` type (`Prop` or `Arrow`)!
        let can_goal_head_cong = ext_depth < MAX_EXT_DEPTH
            && matches!(&wg_eq, CanonicalTerm::Eq(_, l, r) if l != r && {
                let (hl, al) = l.application_spine();
                let (hr, ar) = r.application_spine();
                hl == hr && !al.is_empty() && al.len() == ar.len() && al.iter().zip(ar.iter()).any(|(x, y)| {
                    x != y && work_ctx.scoped_term(x).ok().is_some_and(|sc| *sc.core_type() != CoreType::Set)
                })
            });

        // Check bounded `$o` subterm case split eligibility (ONLY when a `$o` split atom exists
        // in `work_ctx` / `work_goal` AND a `$o` binder or `$o`-domain fn exists!). Check local
        // `has_bool_ho_domain` first so pure-local `$o` problems avoid cloning premises or running
        // SInE, and wide-theory SInE cap hits preserve local `$o` splits cleanly.
        let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
        let max_bool_depth = if work_ctx.hypotheses().len() > 24 {
            2
        } else {
            MAX_BOOL_CASE_DEPTH
        };
        let cand_bool_atom = if bool_depth < max_bool_depth && !eliminated_church_disj {
            find_bool_case_split_atom(work_ctx, work_goal.term(), known_hyps)
        } else {
            None
        };
        let (bool_split_atom, has_pure_bool_ho) = if let Some(atom) = cand_bool_atom {
            let (local_any, local_pure) =
                has_bool_ho_domain(work_ctx, work_goal.term(), &[], &[]);
            if local_any && local_pure {
                (Some(atom), true)
            } else if problem.premises.is_empty() {
                (local_any.then_some(atom), false)
            } else {
                let final_emb_prems: Vec<_> = problem
                    .premises
                    .iter()
                    .map(|p| p.fact.term().clone())
                    .collect();
                let sine_cap = (search.remaining() / 8)
                    .clamp(64, 1024)
                    .min(search.remaining());
                let final_prem_levels = {
                    let mut sub_budget = search.budget.with_work_cap(sine_cap);
                    let allowance = sub_budget.remaining_work();
                    let res = compute_ho_sine_levels(
                        work_ctx,
                        work_goal.term(),
                        &final_emb_prems,
                        taut_flags,
                        &[],
                        &mut sub_budget,
                    );
                    search.budget.settle(allowance, &sub_budget);
                    match res {
                        Ok(levels) => Some(levels),
                        Err(IncompleteReason::BudgetExhausted) if search.remaining() > 0 => None,
                        Err(e) => return Err(e),
                    }
                };
                if let Some(levels) = final_prem_levels {
                    let (has_any, has_pure) =
                        has_bool_ho_domain(work_ctx, work_goal.term(), &final_emb_prems, &levels);
                    if has_any {
                        (Some(atom), has_pure)
                    } else {
                        (None, false)
                    }
                } else {
                    (local_any.then_some(atom), false)
                }
            }
        } else {
            (None, false)
        };

        if let Some(proof) = self.try_before_leaf(
            problem,
            depth,
            prefer_fun_ext_first || prefer_prop_ext_first,
            search,
        )? {
            return Ok(proof);
        }
        search.ready()?;
        let sub_problem = SolverProblem {
            ctx: work_ctx,
            goal: work_goal,
            ..*problem
        };
        let mut last_reason = IncompleteReason::Saturated;
        type EngineFn<G> = fn(
            &SolverProblem<'_, G>,
            &mut BudgetTracker,
            &mut ProofReconstructor<'_, G>,
        ) -> EngineResult<G>;

        let sub_pipeline: [(&'static str, EngineFn<G>); 4] = [
            (
                crate::engines::direct::ENGINE_NAME,
                crate::engines::direct::run,
            ),
            (
                crate::engines::congruence::ENGINE_NAME,
                crate::engines::congruence::run,
            ),
            (
                crate::engines::prop_inst::ENGINE_NAME,
                crate::engines::prop_inst::run,
            ),
            (
                crate::engines::superposition::ENGINE_NAME,
                crate::engines::superposition::run,
            ),
        ];

        let need_fallback_fun_ext = can_fun_ext && !prefer_fun_ext_first;
        let need_fallback_prop_ext = can_prop_ext && !prefer_prop_ext_first;
        let is_repl_or_sep_goal = matches!(
            work_goal.term(),
            CanonicalTerm::Eq(CoreType::Set, l, r) if {
                let (hl, al) = l.application_spine();
                let (hr, ar) = r.application_spine();
                hl == hr && al.len() == 2 && ar.len() == 2
                    && work_ctx.scoped_term(al[0]).ok().is_some_and(|s| *s.core_type() == CoreType::Set)
                    && work_ctx.scoped_term(al[1]).ok().is_some_and(|s| matches!(s.core_type(), CoreType::Arrow(_, _)))
            }
        );
        // A split on an atom found only in assumptions is indirect.
        // Prefer the normal leaf allowance until the goal itself mentions it.
        let local_split = bool_split_atom
            .as_ref()
            .is_some_and(|t| contains_term(work_goal.term(), t, 0));

        let min_ind_cap: usize = if ind_depth > 0 { 1_536 } else { 3_072 };
        let fallback_ind_schemas = if search.budget.is_tier2()
            && ind_depth < MAX_IND_DEPTH
            && search.remaining() >= min_ind_cap.saturating_mul(2)
            && self
                .clean_ind_tried_goal
                .as_ref()
                .is_none_or(|g| g != work_goal.term())
        {
            self.collect_induction_schemas(problem, search)
        } else {
            Vec::new()
        };
        let need_fallback_ind = !fallback_ind_schemas.is_empty();
        let has_ho_fallback = need_fallback_fun_ext
            || need_fallback_prop_ext
            || can_goal_head_cong
            || bool_split_atom.is_some()
            || need_fallback_ind;
        let mut phase5_budget_cap = if has_ho_fallback {
            if (is_repl_or_sep_goal
                || (bool_split_atom.is_some() && (!has_pure_bool_ho || !local_split)))
                && !need_fallback_fun_ext
                && !need_fallback_prop_ext
            {
                crate::engines::percent(search.budget.remaining_work(), 75)
                    .max(1)
                    .min(search.budget.remaining_work())
            } else if bool_split_atom.is_some() {
                let rem = search.budget.remaining_work();
                let hi = if search.budget.is_tier3() {
                    524_288
                } else if search.budget.is_tier2() {
                    65_536
                } else {
                    3_072
                };
                crate::engines::percent(rem, 50).clamp(512, hi).min(rem)
            } else {
                let rem = search.budget.remaining_work();
                let hi = if search.budget.is_tier3() {
                    524_288
                } else if search.budget.is_tier2() {
                    49_152
                } else {
                    6_144
                };
                crate::engines::percent(rem, 55).clamp(1_024, hi).min(rem)
            }
        } else {
            search.budget.remaining_work()
        };
        if need_fallback_ind {
            // Guarantee at least `min_ind_cap` survives Phase 5 so reserved induction budget is
            // never stranded below threshold.
            phase5_budget_cap =
                phase5_budget_cap.min(search.remaining().saturating_sub(min_ind_cap));
        }
        let mut phase5_rem = phase5_budget_cap;
        let mut tried_induction_bridge = false;

        let skip_front_leaves = (search.front_already_ran || search.budget.is_compact())
            && depth.is_root()
            && !self.ever_progressed;
        for (name, run_sub) in sub_pipeline {
            if skip_front_leaves && name != crate::engines::superposition::ENGINE_NAME {
                continue;
            }
            // Tier-2/3: After constant-work `direct`/`congruence`, if `ho_reduce` instantiated a
            // local induction hypothesis (`Base ∧ Step => Concl` or curried `Base => Step => Concl`),
            // split `Base` and `Step` via `goal_split::run_fo_only` BEFORE `prop_inst`/`superposition`
            // CNF clausification cross-multiplies them!
            if !tried_induction_bridge
                && name == crate::engines::prop_inst::ENGINE_NAME
                && search.budget.is_tier2()
                && depth.is_root()
                && self.total_ho_instances > 0
            {
                tried_induction_bridge = true;
                let before_check = search.remaining();
                let has_ind = crate::engines::goal_split::has_local_induction_backchain(
                    &sub_problem,
                    search.budget,
                );
                phase5_rem = phase5_rem.saturating_sub(before_check - search.remaining());
                if has_ind {
                    let rem = phase5_rem.min(search.budget.remaining_work());
                    let gs_cap = crate::engines::share(rem, 1, 2);
                    if gs_cap >= 2_048 {
                        let before = search.remaining();
                        match search.leaf(
                            &sub_problem,
                            gs_cap,
                            crate::engines::goal_split::run_fo_only,
                        ) {
                            Ok(proof) => return Ok(proof),
                            Err(reason) if reason.is_rejected() => return Err(reason),
                            Err(_) => {}
                        }
                        phase5_rem = phase5_rem.saturating_sub(before - search.remaining());
                    }
                }
            }
            let rem = phase5_rem.min(search.budget.remaining_work());
            if rem == 0 {
                last_reason = IncompleteReason::BudgetExhausted;
                break;
            }
            // 0-TCB FO-projected `abs_fof` leaf probe: in Tier-2/3, omit shadowed
            // (`Set`-DER/tautology/β-norm) and instantiated HO premises so `superposition`
            // runs in fast single-sorted `SetTemplate` mode before falling back to full `sub_problem`.
            if name == crate::engines::superposition::ENGINE_NAME
                && search.budget.is_tier2()
                && rem >= 1_024
            {
                if let Some(fo_keep) = self.abs_fof_premise_subset(problem) {
                    let fo_cap = crate::engines::percent(rem, 25).max(256).min(rem);
                    let before_fo = search.remaining();
                    match search.leaf_on_subset(
                        &sub_problem,
                        &fo_keep,
                        fo_cap,
                        false,
                        crate::engines::superposition::run,
                    ) {
                        Ok(proof) => return Ok(proof),
                        Err(reason) if reason.is_rejected() => return Err(reason),
                        Err(_) => {}
                    }
                    phase5_rem = phase5_rem.saturating_sub(before_fo - search.remaining());
                }
            }
            let rem = phase5_rem.min(search.budget.remaining_work());
            if rem == 0 {
                last_reason = IncompleteReason::BudgetExhausted;
                break;
            }
            let cap = if name == crate::engines::congruence::ENGINE_NAME {
                (rem / 8).clamp(256, 1_024).min(rem)
            } else if name == crate::engines::prop_inst::ENGINE_NAME {
                (rem / 4).clamp(768, 2_048).min(rem / 2).max(rem.min(512))
            } else {
                rem
            };

            let before = search.remaining();
            match search.leaf(&sub_problem, cap, run_sub) {
                Ok(proof) => return Ok(proof),
                Err(reason) if reason.is_rejected() => return Err(reason),
                Err(reason) => last_reason = reason,
            }
            phase5_rem = phase5_rem.saturating_sub(before - search.remaining());
        }
        if need_fallback_ind && search.remaining() >= min_ind_cap {
            let ind_cap = if need_fallback_fun_ext
                || need_fallback_prop_ext
                || can_goal_head_cong
                || bool_split_atom.is_some()
            {
                crate::engines::percent(search.remaining(), 55)
                    .max(min_ind_cap)
                    .min(search.remaining())
            } else {
                search.remaining()
            };
            if let Some(proof) = self.try_backward_induction_with_schemas(
                problem,
                &fallback_ind_schemas,
                depth,
                ind_cap,
                search,
            )? {
                return Ok(proof);
            }
        }
        self.fallback(
            problem,
            depth,
            need_fallback_fun_ext || need_fallback_prop_ext,
            can_goal_head_cong,
            bool_split_atom,
            last_reason,
            search,
        )
    }
}
