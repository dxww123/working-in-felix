//! Deterministic scheduling and accounting. Engines own inference, the
//! reconstructor owns import numbering, and the caller owns kernel replay.
pub(crate) mod dispatch;
#[cfg(feature = "guidance")]
pub(crate) mod guided;
pub(crate) mod local_definitions;
use super::*;
use engines::{BudgetTracker, EngineResult};
use std::time::Instant;

/// Translate only the slots of an accepted projected proof. A projected
/// slot outside the view is a broken proof boundary, not a search miss.
pub(crate) fn restore_slots<G>(
    mut solved: SolvedProof<G>,
    indices: &[usize],
    budget: &mut BudgetTracker,
) -> Option<SolvedProof<G>> {
    for slot in &mut solved.used_premises {
        let Some(&original) = indices.get(*slot) else {
            budget.reject(RejectionReason::Premise);
            return None;
        };
        *slot = original;
    }
    Some(solved)
}

pub(crate) type Run<G> = fn(
    &SolverProblem<'_, G>,
    &mut BudgetTracker,
    &mut ProofReconstructor<'_, G>,
) -> EngineResult<G>;

pub(crate) struct Pass<G> {
    pub(crate) name: &'static str,
    pub(crate) run: Run<G>,
    pub(crate) cap: usize,
}

impl<G: Clone + Ord> Pass<G> {
    pub(crate) fn select(problem: &SolverProblem<'_, G>, tier2: bool) -> Self {
        Self::select_view(problem, tier2, None)
    }

    pub(crate) fn select_view(
        problem: &SolverProblem<'_, G>,
        tier2: bool,
        higher: Option<bool>,
    ) -> Self {
        Self::select_view_classified(problem, tier2, higher, None)
    }

    pub(crate) fn select_view_classified(
        problem: &SolverProblem<'_, G>,
        tier2: bool,
        higher: Option<bool>,
        active_ho: Option<bool>,
    ) -> Self {
        Self::select_view_for_tier(problem, if tier2 { 2 } else { 1 }, higher, active_ho)
    }

    pub(crate) fn select_view_for_tier(
        problem: &SolverProblem<'_, G>,
        tier: u8,
        higher: Option<bool>,
        active_ho: Option<bool>,
    ) -> Self {
        use engines::{goal_split, ho_reduce, superposition};
        let tier2 = tier >= 2;
        let tier3 = tier >= 3;
        let (name, run): (_, Run<G>) = if goal_split::should_attempt_inner(problem, false, higher)
            || (tier2
                && (goal_split::should_attempt_tier2_ctor(problem)
                    || goal_split::should_attempt_tier2_multi_exists(problem)))
        {
            (goal_split::ENGINE_NAME, goal_split::run)
        } else if match active_ho {
            Some(true) => true,
            Some(false) => {
                higher.unwrap_or(false) && tier2 && ho_reduce::has_set_der_premise(problem, tier3)
            }
            None => higher.unwrap_or_else(|| ho_reduce::has_ho_features(problem)),
        } {
            (ho_reduce::ENGINE_NAME, ho_reduce::run)
        } else if tier2 && goal_split::should_attempt_inner(problem, true, higher) {
            (goal_split::ENGINE_NAME, goal_split::run)
        } else {
            (superposition::ENGINE_NAME, superposition::run)
        };
        Self {
            name,
            run,
            cap: usize::MAX,
        }
    }

    pub(crate) fn try_proof(
        self,
        problem: &SolverProblem<'_, G>,
        budget: &mut BudgetTracker,
        max_nodes: usize,
        totals: &mut SolveStats,
    ) -> Result<SolvedProof<G>, IncompleteReason> {
        self.try_proof_subset_with_cache(problem, None, budget, max_nodes, totals, None, false)
    }

    pub(crate) fn try_proof_with_cache(
        self,
        problem: &SolverProblem<'_, G>,
        budget: &mut BudgetTracker,
        max_nodes: usize,
        totals: &mut SolveStats,
        conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
    ) -> Result<SolvedProof<G>, IncompleteReason> {
        self.try_proof_subset_with_cache(
            problem, None, budget, max_nodes, totals, conj_cache, false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_proof_subset_with_cache(
        self,
        root_problem: &SolverProblem<'_, G>,
        subset_indices: Option<&[usize]>,
        budget: &mut BudgetTracker,
        max_nodes: usize,
        totals: &mut SolveStats,
        conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
        front_ran: bool,
    ) -> Result<SolvedProof<G>, IncompleteReason> {
        let mut chosen_storage: Vec<SolverPremise<'_, G>> = Vec::new();
        let focused_storage: SolverProblem<'_, G>;
        let root_rec = ProofReconstructor::new(
            root_problem.ctx,
            root_problem.premises,
            root_problem.import_base,
            max_nodes,
        );
        let (problem, mut rec) = if let Some(indices) = subset_indices {
            chosen_storage.reserve(indices.len());
            for &ix in indices {
                let Some(prem) = root_problem.premises.get(ix) else {
                    return Err(budget.reject(RejectionReason::Premise));
                };
                chosen_storage.push(prem.clone());
            }
            focused_storage = SolverProblem {
                premises: &chosen_storage,
                ..root_problem.clone()
            };
            let sub_rec = root_rec
                .with_premise_subset_view(indices, &chosen_storage)
                .map_err(|err| match err.reason() {
                    IncompleteReason::Rejected(why) => budget.reject(why),
                    other => other,
                })?;
            (&focused_storage, sub_rec)
        } else {
            (root_problem, root_rec)
        };
        #[cfg(feature = "workload")]
        let observation = (budget.remaining_work(), Instant::now());
        let reserve = self.cap < budget.remaining_work();
        let outcome = budget.run_capped(self.cap, |slice| {
            if reserve {
                slice.reserve_full_fallback();
            }
            if self.name == engines::goal_split::ENGINE_NAME {
                if front_ran && subset_indices.is_none() {
                    engines::goal_split::run_after_front_with_cache(
                        problem, slice, &mut rec, conj_cache,
                    )
                } else if conj_cache.is_some() {
                    engines::goal_split::run_with_cache(problem, slice, &mut rec, conj_cache)
                } else {
                    (self.run)(problem, slice, &mut rec)
                }
            } else if self.name == engines::ho_reduce::ENGINE_NAME
                && front_ran
                && subset_indices.is_none()
            {
                engines::ho_reduce::run_after_front(problem, slice, &mut rec)
            } else {
                (self.run)(problem, slice, &mut rec)
            }
        });
        let (reported, generated) = match &outcome {
            EngineResult::Proved {
                work_used,
                clauses_generated,
                ..
            }
            | EngineResult::Incomplete {
                work_used,
                clauses_generated,
                ..
            } => (*work_used, *clauses_generated),
        };
        #[cfg(feature = "workload")]
        workload::record(workload::Pass {
            engine: self.name,
            result: match &outcome {
                EngineResult::Incomplete { reason, .. } => reason.as_str(),
                EngineResult::Proved { .. } => "candidate",
            },
            remaining_before: observation.0,
            remaining_after: budget.remaining_work(),
            tier: budget.tier(),
            cap: self.cap.min(observation.0),
            clause_limit: budget.max_clauses(),
            node_limit: max_nodes,
            view: workload::views::resolve(problem),
            reported,
            clauses: generated,
            elapsed: observation.1.elapsed(),
        });
        totals.work_used = totals.work_used.saturating_add(reported);
        totals.clauses_generated = totals.clauses_generated.saturating_add(generated);
        if let Some(IncompleteReason::Rejected(why)) = rec.rejection() {
            return Err(budget.reject(why));
        }
        let proof = match outcome {
            EngineResult::Incomplete { reason, .. } => return Err(reason),
            EngineResult::Proved { proof, .. } => proof,
        };
        if proof.statement().term() != problem.goal.term() {
            return Err(budget.reject(RejectionReason::GoalMismatch));
        }
        // Guard large reconstructed proofs against `felix-kernel`'s exact default replay limits
        // (200k environment-scoped visits, 2048 depth, and structural admission budget) so
        // oversized derivations fail cleanly as `ReconstructionLimit` instead of caller replay.
        // (`superposition` already verifies each candidate inside `Progress::rebuild` so its
        // portfolio can continue to remaining strategies on limit overflow; skip duplicate replay
        // when `rec.replay_already_verified()` certifies exact or headroom-bounded verification.)
        if self.name != engines::superposition::ENGINE_NAME && !rec.replay_already_verified() {
            if let Err(reason) = rec.verify_replay_limits_in(problem.ctx, &proof) {
                return Err(match reason {
                    IncompleteReason::Rejected(why) => budget.reject(why),
                    other => other,
                });
            }
        }
        Ok(SolvedProof {
            proof,
            engine: self.name,
            stats: SolveStats {
                proof_nodes: rec.proof_nodes(),
                ..*totals
            },
            used_premises: rec.into_used_premises(),
        })
    }
}

/// Goal-aware root `prop_inst` budget cap: root conjunctions immediately split
/// in `goal_split` (which runs per-leaf `prop_inst`), `Eq(Set)` goals benefit
/// from AC-reassociation/cancellation headroom, and atomic/other shapes reserve
/// more Tier-1 budget for `superposition`/`ho_reduce`/`goal_split`.
pub(super) fn root_prop_inst_cap<G>(
    cfg: &SolverConfig,
    large: bool,
    goal: &felix_core::CanonicalTerm<G>,
) -> usize {
    let work = cfg.budget.max_work;
    if !cfg.enable_superposition {
        return work;
    }
    if large {
        return (work / 12).clamp(512, 1365);
    }
    if engines::goal_split::has_root_conjunction(goal) {
        return (work / 32).clamp(256, 512);
    }
    let mut inner = goal;
    for _ in 0..16 {
        match inner {
            felix_core::CanonicalTerm::Forall(_, b) | felix_core::CanonicalTerm::Imp(_, b) => {
                inner = b.as_ref();
            }
            _ => break,
        }
    }
    if matches!(
        inner,
        felix_core::CanonicalTerm::Eq(felix_core::CoreType::Set, ..)
    ) {
        (work / 12).clamp(512, 896)
    } else {
        (work / 20).clamp(384, 768)
    }
}

/// Reserve time for refutation when the earlier instantiation and congruence
/// engines are enabled. Each pass receives at most the remaining work.
fn front<G: Clone + Ord>(
    cfg: &SolverConfig,
    large: bool,
    goal: &felix_core::CanonicalTerm<G>,
) -> impl Iterator<Item = Pass<G>> {
    use engines::{congruence, direct, prop_inst};
    let work = cfg.budget.max_work;
    let eq = if !cfg.enable_superposition {
        work
    } else if large {
        (work / 16).clamp(128, 512)
    } else {
        (work / 8).clamp(256, 2048)
    };
    let inst = root_prop_inst_cap(cfg, large, goal);
    [
        cfg.enable_direct.then_some(Pass {
            name: direct::ENGINE_NAME,
            run: direct::run,
            cap: work,
        }),
        cfg.enable_congruence.then_some(Pass {
            name: congruence::ENGINE_NAME,
            run: congruence::run,
            cap: eq,
        }),
        cfg.enable_prop_inst.then_some(Pass {
            name: prop_inst::ENGINE_NAME,
            run: prop_inst::run,
            cap: inst,
        }),
    ]
    .into_iter()
    .flatten()
}

/// A local first-order step can be buried under an unrelated higher-order
/// definition. Stop at the first such hypothesis to keep de Bruijn indices
/// intact. The resulting proof still refers to the original premise slots.
pub(crate) fn first_order_prefix<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    use engines::ho_reduce::term_has_ho;
    let ctx = problem.ctx;
    let stop = ctx
        .hypotheses()
        .iter()
        .position(|h| term_has_ho(ctx, h.term()))?;
    if stop == 0
        || ctx
            .types()
            .iter()
            .any(|ty| *ty != felix_core::CoreType::Set)
        || term_has_ho(ctx, problem.goal.term())
        || problem
            .premises
            .iter()
            .any(|p| term_has_ho(ctx, p.fact.term()))
    {
        return None;
    }
    let recent = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        ctx.hypotheses()[..stop].to_vec(),
    );
    let smaller = SolverProblem {
        ctx: &recent,
        ..problem.clone()
    };
    // A regular first-order pass uses the simpler clause-selection schedule.
    let cap = (budget.remaining_work() / 8).min(8192);
    let mut local = budget.with_tier1_cap(cap);
    let pass = Pass {
        name: engines::superposition::ENGINE_NAME,
        run: engines::superposition::run,
        cap,
    };
    let outcome = pass.try_proof(&smaller, &mut local, max_nodes, totals);
    budget.settle(cap, &local);
    if let Ok(proof) = outcome {
        return Some(proof);
    }
    if !engines::goal_split::should_attempt_tier2(&smaller) {
        return None;
    }
    let mut split = Pass::select(&smaller, true);
    // Reserve a full pass for older facts hidden behind higher-order
    // hypotheses or for specialized rules in the declared theory.
    split.cap = budget.remaining_work() / 2;
    split.try_proof(&smaller, budget, max_nodes, totals).ok()
}

/// A lambda definition may be several orders of magnitude larger than its
/// head. Try using the head abstractly with the available laws first. The
/// fallback can still unfold the full definitions.
#[cfg(test)]
pub(crate) fn opaque_heads<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    opaque_heads_with_options(problem, budget, max_nodes, totals, false)
}

pub(crate) fn opaque_heads_with_options<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    skip_fo_probes: bool,
) -> Option<SolvedProof<G>> {
    use felix_core::CanonicalTerm::{Eq, Global, Lam};
    // Set-valued goals with a local first-order account need not open
    // higher-order evaluation rules that introduce fresh functions.
    let first_order = matches!(problem.goal.term(), Eq(felix_core::CoreType::Set, ..))
        && !engines::ho_reduce::term_has_ho(problem.ctx, problem.goal.term())
        && problem
            .ctx
            .types()
            .iter()
            .all(|ty| *ty == felix_core::CoreType::Set);
    if skip_fo_probes && first_order {
        return None;
    }
    let keep: Vec<_> = problem
        .premises
        .iter()
        .enumerate()
        .filter_map(|(index, p)| {
            if first_order && engines::ho_reduce::term_has_ho(problem.ctx, p.fact.term()) {
                return None;
            }
            if let Eq(_, a, b) = p.fact.term() {
                if matches!(
                    (a.as_ref(), b.as_ref()),
                    (Global(_), Lam(..)) | (Lam(..), Global(_))
                ) {
                    return None;
                }
            }
            Some(index)
        })
        .collect();
    if keep.is_empty() || keep.len() == problem.premises.len() {
        return None;
    }
    let premises: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let smaller = SolverProblem {
        premises: &premises,
        ..problem.clone()
    };
    let cap = if first_order {
        SolverBudget::default().max_work
    } else {
        4096
    };
    let solved = shallow(&smaller, budget, max_nodes, totals, cap)?;
    restore_slots(solved, &keep, budget)
}

/// Outcome of the speculative `pure_fo_subset` probe on mixed FO+HO theories.
pub(crate) enum PureFoProbe<G> {
    /// Probe did not apply (local goal/ctx is HO, theory too large/small, or too few FO premises).
    NotApplicable,
    /// Probe proved the theorem (premise slots restored to full problem indices).
    Proved(SolvedProof<G>),
    /// Pure-FO subset saturated (missing HO axiom likely needed; skip retrying in Tier-3).
    Saturated,
    /// Pure-FO subset hit budget/clause/reconstruct limit (worth retrying deeper in Tier-3).
    Incomplete,
}

/// Many exported math libraries (e.g. Mizar40 `eps_ax`/`d2_xboole_0`/`replSep1`, CoqHammer
/// `Pos_ind`, Isabelle monomorphized preludes) attach a few higher-order prelude axioms to an
/// otherwise purely first-order conjecture. Speculatively run Tier-2/3 first-order reasoning on
/// the pure-FO premise subset (capped at 1/5 remaining work in Tier-2, 1/3 in Tier-3) while
/// preserving full-premise HO fallback for completeness and 0-TCB soundness.
pub(crate) fn pure_fo_subset<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> PureFoProbe<G> {
    if problem.premises.len() < 12 || problem.premises.len() > 2_048 || budget.rejection().is_some()
    {
        return PureFoProbe::NotApplicable;
    }
    if problem
        .ctx
        .types()
        .iter()
        .any(|ty| *ty != felix_core::CoreType::Set)
    {
        return PureFoProbe::NotApplicable;
    }
    let before = budget.remaining_work();
    let mut credit = 0usize;
    let goal_ho =
        crate::dag::term_is_higher_order(problem.ctx, problem.goal.term(), budget, &mut credit);
    if goal_ho != Some(false) {
        totals.work_used = totals
            .work_used
            .saturating_add(before.saturating_sub(budget.remaining_work()));
        return PureFoProbe::NotApplicable;
    }
    for h in problem.ctx.hypotheses() {
        if crate::dag::term_is_higher_order(problem.ctx, h.term(), budget, &mut credit)
            != Some(false)
        {
            totals.work_used = totals
                .work_used
                .saturating_add(before.saturating_sub(budget.remaining_work()));
            return PureFoProbe::NotApplicable;
        }
    }
    let mut keep: Vec<usize> = Vec::with_capacity(problem.premises.len());
    let mut taut_dropped = 0usize;
    let mut taut_credit = 0usize;
    let mut taut_cap = (budget.remaining_work() / 32).min(512);
    for (index, p) in problem.premises.iter().enumerate() {
        // Drop universally quantified propositional + EUF tautologies (`HOL.iffI`, HOL4 `$o` laws)
        // before counting FO vs HO premises so `$o`-tautology preludes never block `pure_fo_subset`!
        if taut_cap > 0 && budget.remaining_work() >= 512 {
            let t_before = budget.remaining_work();
            let (is_taut, cost) =
                engines::superposition::is_qf_euf_tautology_with_work(p.fact.term());
            let ok = budget.prepay(cost, &mut taut_credit);
            let spent = t_before.saturating_sub(budget.remaining_work());
            taut_cap = taut_cap.saturating_sub(spent);
            if !ok {
                totals.work_used = totals
                    .work_used
                    .saturating_add(before.saturating_sub(budget.remaining_work()));
                return PureFoProbe::NotApplicable;
            }
            if is_taut {
                taut_dropped += 1;
                continue;
            }
        }
        match crate::dag::term_is_higher_order(problem.ctx, p.fact.term(), budget, &mut credit) {
            Some(false) => keep.push(index),
            Some(true) => {}
            None => {
                totals.work_used = totals
                    .work_used
                    .saturating_add(before.saturating_sub(budget.remaining_work()));
                return PureFoProbe::NotApplicable;
            }
        }
    }
    totals.work_used = totals
        .work_used
        .saturating_add(before.saturating_sub(budget.remaining_work()));
    let non_taut = problem.premises.len().saturating_sub(taut_dropped);
    let dropped = problem.premises.len().saturating_sub(keep.len());
    if dropped == 0
        || keep.is_empty()
        || keep.len().saturating_mul(5) < non_taut.saturating_mul(2)
    {
        return PureFoProbe::NotApplicable;
    }
    let cap = if budget.is_tier3() {
        crate::engines::share(budget.remaining_work(), 1, 3)
    } else {
        crate::engines::share(budget.remaining_work(), 1, 5)
    };
    if cap < 1_024 {
        return PureFoProbe::NotApplicable;
    }
    let premises: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let smaller = SolverProblem {
        premises: &premises,
        ..problem.clone()
    };
    let mut rem_cap = cap;
    // On wide pure-FO subsets (e.g. Mizar40 150-350 FO axioms after dropping `eps_ax`/`sethood`),
    // run formula-level SInE first inside a third of the slice so 280 irrelevant axioms don't drown search!
    if keep.len() >= 64 {
        let sine_cap = rem_cap / 3;
        if sine_cap >= 1_024 {
            let mut local = budget.with_work_cap(sine_cap);
            let solved_sine = relevance::wide::attempt(
                relevance::wide::Projection::Compact,
                &smaller,
                &mut local,
                max_nodes,
                totals,
            );
            let spent = budget.settle(sine_cap, &local);
            rem_cap = rem_cap.saturating_sub(spent);
            if let Some(solved) = solved_sine {
                return match restore_slots(solved, &keep, budget) {
                    Some(restored) => PureFoProbe::Proved(restored),
                    None => PureFoProbe::Incomplete,
                };
            }
            if budget.rejection().is_some() || rem_cap < 512 {
                return PureFoProbe::Incomplete;
            }
        }
    }
    let mut pass = Pass::select_view(&smaller, true, Some(false));
    pass.cap = rem_cap;
    let before_try = budget.remaining_work();
    match pass.try_proof(&smaller, budget, max_nodes, totals) {
        Ok(solved) => match restore_slots(solved, &keep, budget) {
            Some(restored) => PureFoProbe::Proved(restored),
            None => PureFoProbe::Incomplete,
        },
        Err(IncompleteReason::Saturated)
            if before_try.saturating_sub(budget.remaining_work()) < rem_cap =>
        {
            PureFoProbe::Saturated
        }
        Err(IncompleteReason::Rejected(why)) => {
            budget.reject(why);
            PureFoProbe::Incomplete
        }
        Err(_) => PureFoProbe::Incomplete,
    }
}

/// Monomorphization/guard encoders often emit 10-100+ generated higher-order congruence
/// axioms (`cong_...`) plus `$o`-tautology preludes that dominate large theories even when
/// proofs never rewrite inside lambdas. Speculatively probe without them (spending at most
/// 1/3 remaining work, using formula-level SInE when `keep >= 64`) while preserving
/// full-premise fallback for completeness and 0-TCB soundness.
pub(crate) fn without_guarded_cong<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    if problem.premises.len() < 8 || problem.premises.len() > 2_048 || budget.rejection().is_some()
    {
        return None;
    }
    let before = budget.remaining_work();
    let mut credit = 0usize;
    let mut cong_dropped = 0usize;
    let mut non_cong: Vec<usize> = Vec::with_capacity(problem.premises.len());
    // Pass 1: cheap syntactic `cong_*` scan FIRST; bail out with zero tautology cost when `< 4`.
    for (index, p) in problem.premises.iter().enumerate() {
        if !budget.prepay(1, &mut credit) {
            totals.work_used = totals
                .work_used
                .saturating_add(before.saturating_sub(budget.remaining_work()));
            return None;
        }
        if engines::ho_reduce::is_guarded_ho_cong_axiom(p.fact.term()) {
            cong_dropped += 1;
        } else {
            non_cong.push(index);
        }
    }
    if cong_dropped < 4 || non_cong.is_empty() {
        totals.work_used = totals
            .work_used
            .saturating_add(before.saturating_sub(budget.remaining_work()));
        return None;
    }
    // Pass 2: strip `$o`-tautology preludes from the surviving non-`cong` premises so pure-FO
    // HOL4/Isabelle problems flip `smaller_higher = false` cleanly.
    let mut taut_credit = 0usize;
    let mut taut_cap = (budget.remaining_work() / 32).min(512);
    let mut keep: Vec<usize> = Vec::with_capacity(non_cong.len());
    for index in non_cong {
        if taut_cap > 0 && budget.remaining_work() >= 512 {
            let t_before = budget.remaining_work();
            let (is_taut, cost) = engines::superposition::is_qf_euf_tautology_with_work(
                problem.premises[index].fact.term(),
            );
            let ok = budget.prepay(cost, &mut taut_credit);
            taut_cap = taut_cap.saturating_sub(t_before.saturating_sub(budget.remaining_work()));
            if !ok {
                totals.work_used = totals
                    .work_used
                    .saturating_add(before.saturating_sub(budget.remaining_work()));
                return None;
            }
            if is_taut {
                continue;
            }
        }
        keep.push(index);
    }
    if keep.is_empty() {
        totals.work_used = totals
            .work_used
            .saturating_add(before.saturating_sub(budget.remaining_work()));
        return None;
    }
    let premises: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let smaller = SolverProblem {
        premises: &premises,
        ..problem.clone()
    };
    let Some(smaller_higher) = crate::dag::classify(&smaller, budget) else {
        totals.work_used = totals
            .work_used
            .saturating_add(before.saturating_sub(budget.remaining_work()));
        return None;
    };
    totals.work_used = totals
        .work_used
        .saturating_add(before.saturating_sub(budget.remaining_work()));
    let cap = crate::engines::share(budget.remaining_work(), 1, 3);
    if cap < 1_024 {
        return None;
    }
    let mut rem_cap = cap;
    if keep.len() >= 64 {
        let proj = if smaller_higher {
            relevance::wide::Projection::CompactHigher
        } else {
            relevance::wide::Projection::Compact
        };
        let sine_cap = rem_cap / 3;
        if sine_cap >= 1_024 {
            let mut local = budget.with_work_cap(sine_cap);
            let solved_sine =
                relevance::wide::attempt(proj, &smaller, &mut local, max_nodes, totals);
            let spent = budget.settle(sine_cap, &local);
            rem_cap = rem_cap.saturating_sub(spent);
            if let Some(solved) = solved_sine {
                return restore_slots(solved, &keep, budget);
            }
            if budget.rejection().is_some() || rem_cap < 512 {
                return None;
            }
        }
    }
    let mut pass = Pass::select_view(&smaller, true, Some(smaller_higher));
    pass.cap = rem_cap;
    let solved = match pass.try_proof(&smaller, budget, max_nodes, totals) {
        Ok(solved) => solved,
        Err(IncompleteReason::Rejected(why)) => {
            budget.reject(why);
            return None;
        }
        Err(_) => return None,
    };
    restore_slots(solved, &keep, budget)
}

fn shallow<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    cap: usize,
) -> Option<SolvedProof<G>> {
    let cap = (budget.remaining_work() / 8).min(cap);
    if cap == 0 || budget.rejection().is_some() {
        return None;
    }
    let mut fast = budget.with_tier1_cap(cap);
    let outcome = Pass::select(problem, false).try_proof(problem, &mut fast, max_nodes, totals);
    budget.settle(cap, &fast);
    outcome.ok()
}

pub(super) fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
) -> SolveOutcome<G> {
    let start = Instant::now();
    let mut stats = SolveStats::default();
    #[cfg(feature = "guidance")]
    let outcome = guidance::search(|| dispatch::search(problem, cfg, &mut stats));
    #[cfg(not(feature = "guidance"))]
    let outcome = dispatch::search(problem, cfg, &mut stats);
    match outcome {
        Ok(mut proved) => {
            proved.stats.elapsed = start.elapsed();
            SolveOutcome::Proved(proved)
        }
        Err(reason) => {
            stats.elapsed = start.elapsed();
            SolveOutcome::Incomplete { reason, stats }
        }
    }
}
