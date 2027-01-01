//! Optional guided scheduling and premise selection across Tier-1, Tier-2, and Tier-3.
//! An advisor can only schedule registered passes over a projection of the existing problem.
//! All unspent work stays available to the normal algorithm. No model output enters reconstruction.
use super::{front, restore_slots, BudgetTracker, Pass};
use crate::guidance::{
    self, RichPremiseRequest, ScheduleRequest, Strategy, SynthesisTask, MAX_DEEP_DIRECT_PREMISES,
    MAX_SINE_RERANK_PREMISES,
};
use crate::relevance::symbols::SymbolGraph;
use crate::{
    engines, IncompleteReason, ProofReconstructor, ReconstructError, RejectionReason, SolveStats,
    SolvedProof, SolverBudget, SolverConfig, SolverProblem, SolverTaskMode,
};
use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::BuiltProof;

struct Plan<G> {
    passes: Vec<Pass<G>>,
    slots: Option<Vec<usize>>,
    overhead: usize,
}

fn offers<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    allowance: usize,
) -> Option<(Vec<Pass<G>>, usize)> {
    use engines::{goal_split, ho_reduce, superposition};
    // A fixed-size prefix encodes the problem, then at most one prefix per
    // visible premise. Never inspect a large premise list on a tiny budget.
    let available = allowance.checked_sub(1).filter(|&n| n > 0)?;
    let mut passes: Vec<_> = front(cfg, problem.premises.len() > 64, problem.goal.term()).collect();
    if cfg.enable_superposition {
        passes.extend([
            Pass {
                name: superposition::ENGINE_NAME,
                run: superposition::run,
                cap: available,
            },
            Pass {
                name: ho_reduce::ENGINE_NAME,
                run: ho_reduce::run,
                cap: available,
            },
            Pass {
                name: goal_split::ENGINE_NAME,
                run: goal_split::run,
                cap: available,
            },
        ]);
    }
    for pass in &mut passes {
        pass.cap = pass.cap.min(available);
    }
    Some((passes, available))
}

fn deep_engine_offers<G: Clone + Ord>(
    tier: u8,
    cfg: &SolverConfig,
    cap: usize,
) -> Vec<(Pass<G>, &'static str)> {
    use engines::{goal_split, ho_reduce, superposition};
    if !cfg.enable_superposition || cap == 0 {
        return Vec::new();
    }
    let (n_sup, n_ho, n_gs) = if tier >= 3 {
        ("tier3/superposition", "tier3/ho_reduce", "tier3/goal_split")
    } else {
        ("tier2/superposition", "tier2/ho_reduce", "tier2/goal_split")
    };
    vec![
        (
            Pass {
                name: superposition::ENGINE_NAME,
                run: superposition::run,
                cap,
            },
            n_sup,
        ),
        (
            Pass {
                name: ho_reduce::ENGINE_NAME,
                run: ho_reduce::run,
                cap,
            },
            n_ho,
        ),
        (
            Pass {
                name: goal_split::ENGINE_NAME,
                run: goal_split::run,
                cap,
            },
            n_gs,
        ),
    ]
}

fn plan<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    allowance: usize,
) -> Option<Plan<G>> {
    let (mut passes, available) = offers(problem, cfg, allowance)?;
    let features = guidance::problem(problem);
    if passes.is_empty() {
        return None;
    }
    let strategies: Vec<_> = passes
        .iter()
        .map(|p| Strategy {
            name: p.name,
            cap: p.cap,
        })
        .collect();
    let candidates = if (1..=guidance::MAX_PREMISES).contains(&problem.premises.len())
        && problem.premises.len() < available
    {
        guidance::encode_premises(problem.premises)
    } else {
        Vec::new()
    };
    let allocation = guidance::schedule(&ScheduleRequest {
        problem: &features,
        premises: &candidates,
        strategies: &strategies,
        budget: SolverBudget {
            max_work: available,
            ..cfg.budget
        },
    });
    let slots = if guidance::ranks_premises() && !candidates.is_empty() {
        let indices: Vec<usize> = (0..candidates.len()).collect();
        let mut node_budget = available.saturating_mul(32).max(1024);
        match guidance::encode_rich_premises_with_prems(
            problem,
            &indices,
            Some(&candidates),
            None,
            None,
            || {
                node_budget = node_budget.checked_sub(1)?;
                Some(())
            },
        ) {
            Some((goal_syms, _, prem_syms)) => {
                guidance::rank_premises_rich(&RichPremiseRequest {
                    tier: 1,
                    problem: &features,
                    goal_symbols: &goal_syms,
                    candidates: &candidates,
                    candidate_symbols: &prem_syms,
                    total_premises: problem.premises.len(),
                    prefiltered: false,
                })
            }
            None => guidance::rank_premises_v1(&features, &candidates),
        }
    } else {
        None
    };
    if let Some(allocation) = allocation {
        let mut ordered: Vec<_> = passes
            .into_iter()
            .zip(allocation)
            .filter(|(_, a)| a.work > 0)
            .collect();
        ordered.sort_by_key(|(_, a)| std::cmp::Reverse(a.score));
        passes = ordered
            .into_iter()
            .map(|(pass, a)| Pass {
                cap: a.work,
                ..pass
            })
            .collect();
    } else if slots.is_none() {
        // Abstention and invalid suggestions leave the exact default budget.
        return None;
    }
    let overhead = 1 + if slots.is_some() {
        problem.premises.len()
    } else {
        0
    };
    Some(Plan {
        passes,
        slots,
        overhead,
    })
}

pub(super) fn attempt<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    let allowance = budget.remaining_work() / 4;
    let Some(plan) = plan(problem, cfg, allowance) else {
        return Ok(None);
    };
    match execute(
        problem,
        cfg.budget.max_proof_nodes,
        budget,
        totals,
        allowance,
        false,
        plan,
    ) {
        Ok(solved) => Ok(Some(solved)),
        Err(reason) if reason.is_rejected() => Err(reason),
        Err(_) => Ok(None),
    }
}

/// Try up to Top-2 generative `CutLemma` suggestions from `Advisor::synthesize` upon entering
/// Tier-3: for each verified `L : Prop`, prove `ctx ⊢ L` and `ctx, L ⊢ goal` inside a bounded
/// slice of `budget` sharing one `ProofReconstructor`, then compose via standard kernel
/// `ImpIntro` + `ImpElim`. Any miss rolls back cleanly without reducing Tier-3 completeness.
pub(super) fn attempt_cut_lemmas<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    higher: bool,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    const MAX_CUT_LEMMAS: usize = 2;
    // CutLemma synthesis runs inside an independent bounded side budget so failed
    // speculative cuts never cannibalize Tier-3 main search work.
    if !cfg.enable_superposition || budget.remaining_work() < 1024 || budget.rejection().is_some() {
        return Ok(None);
    }
    let check_premises = problem.premises.len() <= 256;
    let lemmas: Vec<_> = guidance::suggest_terms_for_problem(
        SynthesisTask::CutLemma,
        3,
        problem.ctx,
        problem.goal,
        problem.premises,
        &CoreType::Prop,
    )
    .into_iter()
    .filter(|sc| {
        sc.term() != problem.goal.term()
            && !matches!(sc.term(), CanonicalTerm::Truth)
            && !problem
                .ctx
                .hypotheses()
                .iter()
                .any(|h| h.term() == sc.term())
            && (!check_premises
                || !problem
                    .premises
                    .iter()
                    .any(|p| p.fact.term() == sc.term()))
    })
    .take(MAX_CUT_LEMMAS)
    .collect();
    if lemmas.is_empty() {
        return Ok(None);
    }
    let side_total = (budget.remaining_work() / 4)
        .clamp(1024, 65_536)
        .min(budget.remaining_work());
    let mut side_budget = BudgetTracker::new_tier3(SolverBudget {
        max_work: side_total,
        max_clauses: budget.max_clauses(),
        max_proof_nodes: max_nodes,
    });
    let per_lemma_cap = (side_total / 2).clamp(512, 32_768);
    for lemma_sc in lemmas {
        if side_budget.remaining_work() < 256 || side_budget.rejection().is_some() {
            break;
        }
        let lemma_cap = per_lemma_cap.min(side_budget.remaining_work());
        let sub1_cap = (lemma_cap / 2).max(128);
        let sub2_cap = lemma_cap.saturating_sub(sub1_cap).max(128);
        let lemma_higher =
            higher || engines::ho_reduce::term_has_ho(problem.ctx, lemma_sc.term());
        let mut rec = ProofReconstructor::new(
            problem.ctx,
            problem.premises,
            problem.import_base,
            max_nodes,
        );
        let sub1 = SolverProblem {
            ctx: problem.ctx,
            goal: &lemma_sc,
            premises: problem.premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: problem.import_base,
        };
        let pf_lemma = match prove_cut_subgoal(
            &sub1,
            cfg,
            lemma_higher,
            &mut side_budget,
            sub1_cap,
            &mut rec,
            totals,
        ) {
            Ok(Some(pf)) => pf,
            Ok(None) => continue,
            Err(IncompleteReason::Rejected(why)) => return Err(budget.reject(why)),
            Err(_) => continue,
        };
        let ext_ctx = problem.ctx.extend_hypothesis(lemma_sc.clone());
        let Ok(ext_goal) = ext_ctx.scoped_term(problem.goal.term()) else {
            continue;
        };
        let sub2 = SolverProblem {
            ctx: &ext_ctx,
            goal: &ext_goal,
            premises: problem.premises,
            task_mode: problem.task_mode,
            import_base: problem.import_base,
        };
        let pf_goal = match prove_cut_subgoal(
            &sub2,
            cfg,
            lemma_higher,
            &mut side_budget,
            sub2_cap,
            &mut rec,
            totals,
        ) {
            Ok(Some(pf)) => pf,
            Ok(None) => continue,
            Err(IncompleteReason::Rejected(why)) => return Err(budget.reject(why)),
            Err(_) => continue,
        };
        let combined = (|| -> Result<BuiltProof<G>, ReconstructError> {
            let imp_pf = rec.prove_imp_intro(lemma_sc, pf_goal)?;
            rec.prove_imp_elim(imp_pf, pf_lemma)
        })();
        if let Some(IncompleteReason::Rejected(why)) = rec.rejection() {
            return Err(budget.reject(why));
        }
        let proof = match combined {
            Ok(pf) => pf,
            Err(err) => match err.reason() {
                IncompleteReason::Rejected(why) => return Err(budget.reject(why)),
                _ => continue,
            },
        };
        if proof.statement().term() != problem.goal.term() {
            return Err(budget.reject(RejectionReason::GoalMismatch));
        }
        if let Err(reason) = rec.verify_replay_limits_in(problem.ctx, &proof) {
            if let IncompleteReason::Rejected(why) = reason {
                return Err(budget.reject(why));
            }
            continue;
        }
        return Ok(Some(SolvedProof {
            proof,
            engine: "guided_cut",
            stats: SolveStats {
                proof_nodes: rec.proof_nodes(),
                ..*totals
            },
            used_premises: rec.into_used_premises(),
        }));
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn prove_cut_subgoal<G: Clone + Ord>(
    sub: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    sub_higher: bool,
    budget: &mut BudgetTracker,
    cap: usize,
    rec: &mut ProofReconstructor<'_, G>,
    totals: &mut SolveStats,
) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
    use engines::{congruence, direct, prop_inst, EngineResult};
    let mut slice = budget.with_work_cap(cap);
    let allowance = slice.remaining_work();
    slice.reserve_full_fallback();
    let mut fast_passes: Vec<(super::Run<G>, usize)> = Vec::with_capacity(3);
    if cfg.enable_direct {
        fast_passes.push((direct::run, 1024));
    }
    if cfg.enable_congruence {
        fast_passes.push((congruence::run, 2048));
    }
    if cfg.enable_prop_inst {
        fast_passes.push((prop_inst::run, 2048));
    }
    let mut run_step = |run_fn: super::Run<G>,
                        step_cap: usize,
                        slice: &mut BudgetTracker,
                        rec: &mut ProofReconstructor<'_, G>|
     -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        let rem = slice.remaining_work();
        if rem == 0 {
            return Ok(None);
        }
        let eff_cap = step_cap.min(rem);
        let mut sub_rec = rec.with_context(sub.ctx);
        let outcome = slice.run_capped(eff_cap, |b| run_fn(sub, b, &mut sub_rec));
        match outcome {
            EngineResult::Proved {
                proof,
                work_used,
                clauses_generated,
            } => {
                totals.work_used = totals.work_used.saturating_add(work_used);
                totals.clauses_generated = totals.clauses_generated.saturating_add(clauses_generated);
                if let Some(IncompleteReason::Rejected(why)) = sub_rec.rejection() {
                    return Err(IncompleteReason::Rejected(why));
                }
                if proof.statement().term() != sub.goal.term() {
                    return Err(IncompleteReason::Rejected(RejectionReason::GoalMismatch));
                }
                rec.commit_context_child(sub_rec);
                Ok(Some(proof))
            }
            EngineResult::Incomplete {
                reason,
                work_used,
                clauses_generated,
            } => {
                totals.work_used = totals.work_used.saturating_add(work_used);
                totals.clauses_generated = totals.clauses_generated.saturating_add(clauses_generated);
                if let Some(IncompleteReason::Rejected(why)) = sub_rec.rejection() {
                    return Err(IncompleteReason::Rejected(why));
                }
                if let IncompleteReason::Rejected(why) = reason {
                    return Err(IncompleteReason::Rejected(why));
                }
                Ok(None)
            }
        }
    };
    for (run_fn, step_cap) in fast_passes {
        match run_step(run_fn, step_cap, &mut slice, rec) {
            Ok(Some(proof)) => {
                budget.settle(allowance, &slice);
                return Ok(Some(proof));
            }
            Ok(None) => {}
            Err(IncompleteReason::Rejected(why)) => {
                budget.settle(allowance, &slice);
                return Err(budget.reject(why));
            }
            Err(other) => {
                budget.settle(allowance, &slice);
                return Err(other);
            }
        }
    }
    if cfg.enable_superposition && slice.remaining_work() > 0 {
        // Evaluate `select_view` lazily with precomputed `sub_higher` so wide theories
        // never scan `sub.premises` when fast passes already close the subgoal.
        let main_run = Pass::select_view(sub, true, Some(sub_higher)).run;
        match run_step(main_run, usize::MAX, &mut slice, rec) {
            Ok(Some(proof)) => {
                budget.settle(allowance, &slice);
                return Ok(Some(proof));
            }
            Ok(None) => {}
            Err(IncompleteReason::Rejected(why)) => {
                budget.settle(allowance, &slice);
                return Err(budget.reject(why));
            }
            Err(other) => {
                budget.settle(allowance, &slice);
                return Err(other);
            }
        }
    }
    budget.settle(allowance, &slice);
    Ok(None)
}

/// Guided Tier-2 / Tier-3 premise selection (breaking the 1024 premise limit via direct encoding
/// up to `MAX_DEEP_DIRECT_PREMISES` and SInE coarse-filtering + neural reranking for huge theories)
/// and Tier-2/3 top-level engine scheduling.
///
/// Any miss cleanly settles spent work and falls back to the unpruned full-premise Tier-2/3 search.
#[allow(clippy::too_many_arguments)]
pub(super) fn attempt_deep<G: Clone + Ord>(
    tier: u8,
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    higher: bool,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    let remaining = budget.remaining_work();
    if remaining < 512 || budget.rejection().is_some() {
        return Ok(None);
    }
    let features = guidance::problem(problem);

    // 1. Premise ranking / pruning (supports >1024 premises directly and huge theories via SInE).
    let slots = if guidance::ranks_premises() {
        rank_deep_premises(tier, problem, &features, budget, totals)
    } else {
        None
    };
    if let Some(reason) = budget.rejection() {
        return Err(reason);
    }
    let remaining_after_rank = budget.remaining_work();
    if remaining_after_rank == 0 {
        return Ok(None);
    }

    // Reserve half of Tier-2/3 budget for full-premise & structural fallback whenever
    // `attempt_deep` executes either a projected premise set or a guided engine schedule.
    let exec_cap = (remaining_after_rank / 2).max(1);

    // 2. Optional Tier-2 / Tier-3 top-level engine schedule via `Advisor::schedule`.
    let offered = deep_engine_offers::<G>(tier, cfg, exec_cap);
    let strategies: Vec<Strategy> = offered
        .iter()
        .map(|(p, name)| Strategy {
            name,
            cap: p.cap,
        })
        .collect();
    let allocation = if guidance::schedules() && !strategies.is_empty() {
        guidance::schedule(&ScheduleRequest {
            problem: &features,
            premises: &[],
            strategies: &strategies,
            budget: SolverBudget {
                max_work: exec_cap,
                max_clauses: budget.max_clauses(),
                max_proof_nodes: max_nodes,
            },
        })
    } else {
        None
    };

    if slots.is_none() && allocation.is_none() {
        return Ok(None);
    }

    let passes: Vec<Pass<G>> = if let Some(alloc) = allocation {
        let mut ordered: Vec<_> = offered
            .into_iter()
            .zip(alloc)
            .filter(|(_, a)| a.work > 0)
            .collect();
        ordered.sort_by_key(|(_, a)| std::cmp::Reverse(a.score));
        ordered
            .into_iter()
            .map(|((pass, _), a)| Pass {
                cap: a.work.min(exec_cap),
                ..pass
            })
            .collect()
    } else {
        let projection: Option<Vec<_>> = slots
            .as_ref()
            .map(|s| s.iter().map(|&i| problem.premises[i].clone()).collect());
        let view = SolverProblem {
            premises: projection.as_deref().unwrap_or(problem.premises),
            ..problem.clone()
        };
        // Recompute `higher` on a projected view so pruning irrelevant HO axioms can unlock FO superposition.
        let mut default_pass = Pass::select_view(&view, true, slots.is_none().then_some(higher));
        default_pass.cap = exec_cap;
        vec![default_pass]
    };

    let plan = Plan {
        passes,
        slots,
        overhead: 0,
    };
    match execute(problem, max_nodes, budget, totals, exec_cap, true, plan) {
        Ok(solved) => Ok(Some(solved)),
        Err(reason) if reason.is_rejected() => Err(reason),
        Err(_) => Ok(None),
    }
}

fn rank_deep_premises<G: Clone + Ord>(
    tier: u8,
    problem: &SolverProblem<'_, G>,
    features: &guidance::ProblemFeatures,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
) -> Option<Vec<usize>> {
    let n = problem.premises.len();
    if n == 0 {
        return None;
    }
    let remaining = budget.remaining_work();
    if remaining < 512 {
        return None;
    }

    if n <= MAX_DEEP_DIRECT_PREMISES && n < remaining / 4 {
        let scan_cap = (remaining / 8).clamp(256, 32_768);
        let mut scan = budget.with_work_cap(scan_cap);
        let mut credit = 0usize;
        let indices: Vec<usize> = (0..n).collect();
        let (goal_syms, prems, prem_syms) =
            guidance::encode_rich_premises_with_prems(problem, &indices, None, None, None, || {
                scan.prepay(1, &mut credit).then_some(())
            })?;
        // Only charge scan work to the caller budget if the advisor actually produces a ranking
        // (abstaining/panicking/schedule-only advisors leave the default Tier-2/3 budget intact).
        let order = guidance::rank_premises_rich(&RichPremiseRequest {
            tier,
            problem: features,
            goal_symbols: &goal_syms,
            candidates: &prems,
            candidate_symbols: &prem_syms,
            total_premises: n,
            prefiltered: false,
        })?;
        let spent = budget.settle(scan_cap, &scan);
        totals.work_used = totals.work_used.saturating_add(spent);
        return Some(order);
    }

    // Huge theory (> MAX_DEEP_DIRECT_PREMISES or tight budget): SInE coarse-filter, then
    // encode rich symbol + SInE features for the coarse pool and rerank via `premises_rich`.
    let default_cap = remaining / 4;
    let scan_cap = if n > MAX_DEEP_DIRECT_PREMISES && n > default_cap {
        (remaining.saturating_mul(3) / 4).min(262_144)
    } else {
        default_cap.min(262_144)
    };
    let rows = n
        .checked_add(problem.ctx.hypotheses().len())?
        .checked_add(1)?;
    if rows > scan_cap {
        return None;
    }
    let mut scan = budget.with_work_cap(scan_cap);
    let prepaid = rows.min(scan_cap / 2).max(1);
    if !scan.consume_work(prepaid) {
        return None;
    }
    let mut credit = prepaid;
    let graph = SymbolGraph::build(
        problem.ctx,
        problem.goal.term(),
        problem.premises.iter().map(|p| p.fact.term()),
        Default::default(),
        || scan.prepay(1, &mut credit).then_some(()),
    )?;
    if scan.remaining_work() == 0 {
        return None;
    }
    let levels = graph.levels(20, 16, 5, true);
    let seed_syms = graph.seed_syms();
    let prem_syms_all = graph.prem_syms();
    let mut ranked_coarse: Vec<(u8, usize, usize)> = levels
        .iter()
        .enumerate()
        .filter_map(|(orig_ix, &lv)| {
            if lv == u8::MAX {
                return None;
            }
            let overlap = prem_syms_all[orig_ix]
                .iter()
                .filter(|s| seed_syms.contains(*s))
                .count();
            Some((lv, overlap, orig_ix))
        })
        .collect();
    if ranked_coarse.is_empty() {
        return None;
    }
    // Sort by SInE depth ascending, direct seed overlap descending, original index ascending.
    ranked_coarse.sort_unstable_by_key(|&(lv, ov, ix)| (lv, std::cmp::Reverse(ov), ix));
    ranked_coarse.truncate(MAX_SINE_RERANK_PREMISES);
    let coarse_indices: Vec<usize> = ranked_coarse.iter().map(|&(_, _, ix)| ix).collect();
    let coarse_levels: Vec<u8> = ranked_coarse.iter().map(|&(lv, _, _)| lv).collect();

    let (goal_syms, prems, prem_syms) = guidance::encode_rich_premises_with_prems(
        problem,
        &coarse_indices,
        None,
        Some(&coarse_levels),
        Some(graph.occ()),
        || scan.prepay(1, &mut credit).then_some(()),
    )?;
    let order = guidance::rank_premises_rich(&RichPremiseRequest {
        tier,
        problem: features,
        goal_symbols: &goal_syms,
        candidates: &prems,
        candidate_symbols: &prem_syms,
        total_premises: n,
        prefiltered: true,
    })?;
    let spent = budget.settle(scan_cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    Some(order.into_iter().map(|pos| coarse_indices[pos]).collect())
}

fn execute<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    max_nodes: usize,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
    allowance: usize,
    reserve_fallback: bool,
    plan: Plan<G>,
) -> Result<SolvedProof<G>, IncompleteReason> {
    let mut slice = budget.with_work_cap(allowance);
    if reserve_fallback || plan.slots.is_some() {
        slice.reserve_full_fallback();
    }
    slice.deduct(plan.overhead);
    totals.work_used = totals.work_used.saturating_add(plan.overhead);
    let projection: Option<Vec<_>> = plan
        .slots
        .as_ref()
        .map(|slots| slots.iter().map(|&i| problem.premises[i].clone()).collect());
    let view = SolverProblem {
        premises: projection.as_deref().unwrap_or(problem.premises),
        ..problem.clone()
    };
    let mut result = Err(IncompleteReason::BudgetExhausted);
    for pass in plan.passes {
        if slice.remaining_work() == 0 {
            break;
        }
        match pass.try_proof(&view, &mut slice, max_nodes, totals) {
            Ok(proof) => {
                result = match &plan.slots {
                    Some(slots) => restore_slots(proof, slots, &mut slice)
                        .ok_or(IncompleteReason::Rejected(crate::RejectionReason::Premise)),
                    None => Ok(proof),
                };
                break;
            }
            Err(IncompleteReason::Rejected(why)) => {
                slice.reject(why);
                break;
            }
            Err(why) => result = Err(why),
        }
    }
    budget.settle(allowance, &slice);
    if let Some(reason) = budget.rejection() {
        return Err(reason);
    }
    result
}

/// Execute exactly the first advised action, without a later default solve
/// masking a miss. In particular, a capped child sees the same reserve bit.
#[cfg(feature = "workload")]
pub(crate) fn deployment<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    name: &str,
    allocation: Option<usize>,
) -> Result<crate::SolveOutcome<G>, &'static str> {
    use crate::SolveOutcome;
    let allowance = cfg.budget.max_work / 4;
    let (passes, _) = offers(problem, cfg, allowance).ok_or("no work for advice")?;
    let mut pass = passes
        .into_iter()
        .find(|p| p.name == name)
        .filter(|_| cfg.enabled)
        .ok_or("strategy not available for this policy")?;
    if let Some(cap) = allocation {
        if cap == 0 || cap > pass.cap {
            return Err("allocation outside offer");
        }
        pass.cap = cap;
    }
    let plan = Plan {
        passes: vec![pass],
        slots: None,
        overhead: 1,
    };
    let mut budget = BudgetTracker::new(cfg.budget);
    let mut stats = SolveStats::default();
    let start = std::time::Instant::now();
    Ok(
        match execute(
            problem,
            cfg.budget.max_proof_nodes,
            &mut budget,
            &mut stats,
            allowance,
            false,
            plan,
        ) {
            Ok(mut solved) => {
                solved.stats.elapsed = start.elapsed();
                SolveOutcome::Proved(solved)
            }
            Err(reason) => {
                stats.elapsed = start.elapsed();
                SolveOutcome::Incomplete { reason, stats }
            }
        },
    )
}
