use super::*;
use crate::guidance::{
    self, Advisor, Allocation, Guidance, ModelIdentity, PremiseRequest, Ranking, ScheduleRequest,
};
use crate::{solve_guided, SolveStats};
use std::sync::atomic::{AtomicUsize, Ordering};

const ID: ModelIdentity = ModelIdentity {
    model: [17; 32],
    configuration: [33; 32],
    version: 7,
};

fn problem(f: impl FnOnce(&SolverProblem<'_, u32>, &[FrozenCheckedCore<u32>])) {
    let ctx = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let goal = check_scoped(&ctx, &CanonicalTerm::Global(5));
    let noise = check_closed(ctx.global_typing(), &CanonicalTerm::Global(4));
    let target = check_closed(ctx.global_typing(), &CanonicalTerm::Global(5));
    let rows = [&target, &noise, &target].map(|fact| SolverPremise {
        fact,
        source: PremiseSource::Imported,
        name: "duplicate",
    });
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 2,
    };
    f(&p, &[noise.clone(), noise.clone(), target.clone()]);
}

fn result(
    p: &SolverProblem<'_, u32>,
    imports: &[FrozenCheckedCore<u32>],
    out: SolveOutcome<u32>,
) -> (Vec<usize>, &'static str, SolveStats) {
    let SolveOutcome::Proved(mut proof) = out else {
        panic!("lost proof: {out:?}")
    };
    assert_replays(p.ctx, imports, p.goal, &proof.proof);
    proof.stats.elapsed = Default::default();
    (proof.used_premises, proof.engine, proof.stats)
}

struct PreferLast;
impl Advisor for PreferLast {
    fn premises(&self, request: &PremiseRequest<'_>) -> Option<Ranking> {
        let mut scores = vec![i32::MIN; request.candidates.len()];
        *scores.last_mut()? = i32::MAX;
        Some(Ranking { scores, keep: 1 })
    }
}

#[test]
fn guided_projection_restores_exact_slots_and_never_changes_later_solves() {
    let policy = Guidance::new(ID, Arc::new(PreferLast));
    let cfg = SolverConfig::enabled_default();
    problem(|p, imports| {
        let plain = result(p, imports, solve(p, &cfg));
        assert_eq!(plain.0, [0]);
        for _ in 0..2 {
            let guided = result(p, imports, solve_guided(p, &cfg, &policy));
            assert_eq!(guided.0, [2]);
            assert_eq!(guided.2.work_used, 5);
            assert_eq!(result(p, imports, solve(p, &cfg)), plain);
        }
    });
}

#[derive(Clone, Copy)]
enum Fault {
    Unavailable,
    Panic,
    Length,
    Overspend,
    Empty,
}
impl Advisor for Fault {
    fn schedule(&self, request: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        let mut plan = vec![Allocation { score: 0, work: 1 }; request.strategies.len()];
        match self {
            Self::Unavailable => return None,
            Self::Panic => panic!("backend unavailable"),
            Self::Length => plan.clear(),
            Self::Overspend => plan[0].work = usize::MAX,
            Self::Empty => plan.iter_mut().for_each(|a| a.work = 0),
        }
        Some(plan)
    }
    fn premises(&self, r: &PremiseRequest<'_>) -> Option<Ranking> {
        match self {
            Self::Unavailable => None,
            Self::Panic => panic!("ranking failed"),
            Self::Length => Some(Ranking {
                scores: vec![],
                keep: 0,
            }),
            _ => Some(Ranking {
                scores: vec![1; r.candidates.len()],
                keep: usize::MAX,
            }),
        }
    }
}

#[test]
fn failed_or_invalid_advice_cannot_spend_work_or_change_the_default() {
    let cfg = SolverConfig::enabled_default();
    problem(|p, imports| {
        let plain = result(p, imports, solve(p, &cfg));
        for failure in [
            Fault::Unavailable,
            Fault::Length,
            Fault::Overspend,
            Fault::Empty,
            Fault::Panic,
        ] {
            let policy = Guidance::new(ID, Arc::new(failure));
            assert_eq!(result(p, imports, solve_guided(p, &cfg, &policy)), plain);
            assert!(!guidance::active());
        }
    });
}

#[derive(Default)]
struct Counter(AtomicUsize, AtomicUsize, AtomicUsize);
impl Advisor for Counter {
    fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        self.0.fetch_add(1, Ordering::Relaxed);
        self.2.store(req.premises.len(), Ordering::Relaxed);
        None
    }
    fn premises(&self, _: &PremiseRequest<'_>) -> Option<Ranking> {
        self.1.fetch_add(1, Ordering::Relaxed);
        None
    }
}

#[test]
fn disabled_empty_or_oversized_calls_have_no_unbounded_advisor_scan() {
    let backend = Arc::new(Counter::default());
    let policy = Guidance::new(ID, backend.clone());
    problem(|p, _| {
        let mut cfg = SolverConfig::default();
        assert!(matches!(
            solve_guided(p, &cfg, &policy),
            SolveOutcome::Incomplete {
                reason: IncompleteReason::Disabled,
                ..
            }
        ));
        cfg.enabled = true;
        cfg.budget.max_work = 0;
        assert!(matches!(
            solve_guided(p, &cfg, &policy),
            SolveOutcome::Incomplete { .. }
        ));
        assert_eq!(backend.0.load(Ordering::Relaxed), 0);
        // Normal call exposes bounded pre-encoded premises to ScheduleRequest.
        cfg.budget.max_work = 16_384;
        assert!(matches!(
            solve_guided(p, &cfg, &policy),
            SolveOutcome::Proved(_)
        ));
        assert_eq!(backend.0.load(Ordering::Relaxed), 1);
        assert_eq!(backend.2.load(Ordering::Relaxed), p.premises.len());
        let wide = vec![p.premises[0]; guidance::MAX_PREMISES + 1];
        let wide = SolverProblem {
            premises: &wide,
            ..*p
        };
        assert!(matches!(
            solve_guided(&wide, &cfg, &policy),
            SolveOutcome::Proved(_)
        ));
        assert_eq!(backend.0.load(Ordering::Relaxed), 2);
        assert_eq!(backend.1.load(Ordering::Relaxed), 1);
        assert_eq!(backend.2.load(Ordering::Relaxed), 0);
    });
}

struct Prioritize;
impl Advisor for Prioritize {
    fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        Some(
            req.strategies
                .iter()
                .map(|s| match s.name {
                    "congruence" => Allocation {
                        score: i32::MAX,
                        work: 1,
                    },
                    "direct" => Allocation {
                        score: i32::MIN,
                        work: s.cap.min(8),
                    },
                    _ => Allocation { score: 0, work: 0 },
                })
                .collect(),
        )
    }
}

#[cfg(feature = "workload")]
#[test]
fn live_dispatch_obeys_scores_enabled_names_and_caps() {
    let policy = Guidance::new(ID, Arc::new(Prioritize));
    problem(|p, imports| {
        let mut cfg = SolverConfig::enabled_default();
        let (out, trace) = crate::workload::observe(|| solve_guided(p, &cfg, &policy));
        result(p, imports, out);
        let passes: Vec<_> = trace.passes.iter().map(|s| (s.engine, s.cap)).collect();
        assert_eq!(passes, [("congruence", 1)]);
        let false_goal = check_scoped(p.ctx, &CanonicalTerm::Falsum);
        let other = SolverProblem {
            goal: &false_goal,
            ..*p
        };
        let (_, trace) = crate::workload::observe(|| solve_guided(&other, &cfg, &policy));
        let passes: Vec<_> = trace
            .passes
            .iter()
            .take(2)
            .map(|s| (s.engine, s.cap))
            .collect();
        assert_eq!(passes, [("congruence", 1), ("direct", 8)]);
        // A failed recommendation must not cause a reduced Tier-1 trial
        // followed by a second replay of the same front.
        let fallback = &trace.passes[2..];
        assert_eq!(fallback[0].engine, "direct");
        assert_eq!(fallback[0].remaining_before, cfg.budget.max_work);
        assert_eq!(
            fallback
                .iter()
                .filter(|p| p.tier == 1 && p.engine == "direct")
                .count(),
            1
        );
        cfg.enable_congruence = false;
        let (out, trace) = crate::workload::observe(|| solve_guided(p, &cfg, &policy));
        result(p, imports, out);
        assert_eq!(trace.passes.len(), 1);
        assert_eq!(trace.passes[0].engine, "direct");
    });
}

#[test]
fn guided_misses_pay_from_the_same_budget_and_cannot_prove_a_false_goal() {
    let policy = Guidance::new(ID, Arc::new(Prioritize));
    problem(|p, _| {
        let mut cfg = SolverConfig::enabled_default();
        cfg.tier2.enabled = false;
        let goal = check_scoped(p.ctx, &CanonicalTerm::Falsum);
        let false_problem = SolverProblem { goal: &goal, ..*p };
        for work in [0, 1, 7, 8, 9, 16, 127, 2048] {
            cfg.budget.max_work = work;
            let SolveOutcome::Incomplete { stats, .. } =
                solve_guided(&false_problem, &cfg, &policy)
            else {
                panic!("advice supplied a proof")
            };
            assert!(stats.work_used <= work, "{stats:?}");
        }
    });
}

#[test]
fn guidance_scopes_are_nested_thread_local_and_unwind_safe() {
    let backend = Arc::new(Counter::default());
    let policy = Guidance::new(ID, backend);
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        guidance::enter(&policy, || {
            assert!(guidance::active());
            assert!(!std::thread::spawn(guidance::active).join().unwrap());
            assert!(std::thread::spawn(guidance::in_worker(guidance::active))
                .join()
                .unwrap());
            guidance::enter(&policy, || assert!(guidance::active()));
            panic!("caller unwinds")
        });
    }));
    assert!(failed.is_err());
    assert!(!guidance::active());
}

#[cfg(feature = "workload")]
#[test]
fn deployment_labels_use_the_actual_guided_first_pass_and_never_the_fallback() {
    use crate::workload::{observe, run_deployment, Strategy};
    let policy = Guidance::new(ID, Arc::new(Prioritize));
    problem(|p, imports| {
        let cfg = SolverConfig::enabled_default();
        let (online, observed) = observe(|| solve_guided(p, &cfg, &policy));
        let (trial, record) =
            observe(|| run_deployment(p, &cfg, Strategy::Congruence, Some(1)).unwrap());
        assert_eq!(result(p, imports, online), result(p, imports, trial));
        for trace in [observed, record] {
            let [pass] = trace.passes.as_slice() else {
                panic!("unexpected retry")
            };
            assert_eq!(
                (pass.engine, pass.cap, pass.remaining_before),
                ("congruence", 1, 4095)
            );
        }
        assert!(run_deployment(p, &cfg, Strategy::Default, None).is_err());
        assert!(run_deployment(p, &cfg, Strategy::Direct, Some(4096)).is_err());
        assert!(run_deployment(p, &cfg, Strategy::Direct, Some(0)).is_err());
        assert!(run_deployment(p, &cfg, Strategy::Congruence, Some(2049)).is_err());
        let later = SolverProblem {
            premises: &p.premises[1..],
            ..*p
        };
        let limited = run_deployment(&later, &cfg, Strategy::Direct, Some(1)).unwrap();
        assert!(matches!(limited,SolveOutcome::Incomplete{stats,..} if stats.work_used == 2));
        let mut off = cfg;
        off.enable_direct = false;
        assert!(run_deployment(&later, &off, Strategy::Direct, None).is_err());
    });
}

/// Oracle advisor exercising ALL THREE guidance hooks across Tier-2 and Tier-3:
/// 1. `premises_rich` (symbol-overlap ranking on >1024 and >4096 SInE-prefiltered theories),
/// 2. `clauses` (ENIGMA-style global neural priority queue scoring),
/// 3. `schedule` (Tier-2/3 top-level engines AND Superposition internal `StrategySpec`s).
#[derive(Default)]
struct DeepOracle {
    seen_tiers: std::sync::Mutex<Vec<(u8, usize, usize, bool)>>,
    seen_schedules: std::sync::Mutex<Vec<Vec<&'static str>>>,
    clause_batches: AtomicUsize,
    clause_items: AtomicUsize,
    sabotage_premises: bool,
    prefer_single_internal: bool,
    keep_limit: usize,
}

impl Advisor for DeepOracle {
    fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        let names: Vec<&'static str> = req.strategies.iter().map(|s| s.name).collect();
        self.seen_schedules.lock().unwrap().push(names);
        // Abstain on Tier-1 top-level so the problem reliably escalates into Tier-2/3.
        if req.strategies.iter().any(|s| s.name == "direct") {
            return None;
        }
        // Tier-2/3 top-level: prioritize `tier2/superposition` or `tier3/superposition`.
        if req
            .strategies
            .iter()
            .any(|s| s.name.starts_with("tier2/") || s.name.starts_with("tier3/"))
        {
            return Some(
                req.strategies
                    .iter()
                    .map(|s| {
                        if s.name.ends_with("/superposition") {
                            Allocation {
                                score: 100,
                                work: s.cap,
                            }
                        } else {
                            Allocation { score: 0, work: 0 }
                        }
                    })
                    .collect(),
            );
        }
        // Superposition internal `StrategySpec`s: reorder and focus budget on chosen strategy!
        if req
            .strategies
            .iter()
            .all(|s| s.name.starts_with("superposition/"))
        {
            let target_idx = req.strategies.len() - 1;
            return Some(
                req.strategies
                    .iter()
                    .enumerate()
                    .map(|(i, s)| {
                        if self.prefer_single_internal {
                            if i == target_idx {
                                Allocation {
                                    score: 1000,
                                    work: s.cap,
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        } else {
                            Allocation {
                                score: (i as i32) * 10,
                                work: (s.cap / 2).max(1).min(s.cap),
                            }
                        }
                    })
                    .collect(),
            );
        }
        None
    }

    fn premises_rich(&self, req: &crate::guidance::RichPremiseRequest<'_>) -> Option<Ranking> {
        self.seen_tiers.lock().unwrap().push((
            req.tier,
            req.candidates.len(),
            req.total_premises,
            req.prefiltered,
        ));
        if req.tier < 2 {
            return None;
        }
        let scores: Vec<i32> = req
            .candidate_symbols
            .iter()
            .map(|sym| {
                let raw = (sym.rare_overlap_score as i32)
                    .saturating_add((sym.goal_overlap as i32) * 500)
                    .saturating_add(if sym.head_matches_goal { 2000 } else { 0 });
                if self.sabotage_premises {
                    -raw
                } else {
                    raw
                }
            })
            .collect();
        let keep = self.keep_limit.min(req.candidates.len()).max(1);
        Some(Ranking { scores, keep })
    }

    fn clauses(&self, req: &crate::guidance::ClauseRequest<'_>) -> Option<Vec<i32>> {
        assert_eq!(req.queue, "neural");
        self.clause_batches.fetch_add(1, Ordering::Relaxed);
        self.clause_items
            .fetch_add(req.candidates.len(), Ordering::Relaxed);
        // Prefer conjecture-derived / shorter / lower-distance clauses globally!
        Some(
            req.candidates
                .iter()
                .map(|c| {
                    let conj = if c.conjecture { 10_000 } else { 0 };
                    conj - (c.distance as i32) * 50 - (c.weight as i32) * 10
                })
                .collect(),
        )
    }
}

fn wide_chain_problem(
    n_distractors: usize,
) -> (
    ProofContext<u32>,
    ScopedCheckedCore<u32>,
    Vec<FrozenCheckedCore<u32>>,
) {
    // Ground equational chain `f(c0) = c1`, `f(c1) = c2`, `P(c0)`, `∀x. P(x) => P(f(x))` -> `P(c2)`,
    // embedded amidst `n_distractors` irrelevant axioms `Q_i(d_i)` using distinct symbols.
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let typing = GlobalTyping::from_lookup(move |id: &u32| match *id {
        1 => Some(s2s.clone()), // f : Set -> Set
        2 => Some(s2p.clone()), // P : Set -> Prop
        3..=5 => Some(CoreType::Set), // c0, c1, c2
        k if k >= 100 && k % 2 == 0 => Some(s2p.clone()), // Q_i
        k if k >= 100 => Some(CoreType::Set),             // d_i
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    let f = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(1), x);
    let p = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(2), x);
    let c0 = CanonicalTerm::Global(3);
    let c1 = CanonicalTerm::Global(4);
    let c2 = CanonicalTerm::Global(5);

    let mut facts = Vec::with_capacity(n_distractors + 4);
    for i in 0..n_distractors {
        let q_sym = 100 + (i as u32) * 2;
        let d_sym = q_sym + 1;
        let distractor = CanonicalTerm::app(CanonicalTerm::Global(q_sym), CanonicalTerm::Global(d_sym));
        facts.push(check_closed(ctx.global_typing(), &distractor));
    }
    // Put the 4 needed axioms at the very END of the premise list (past slot 1024!).
    let ax1 = CanonicalTerm::eq_term(CoreType::Set, f(c0.clone()), c1.clone());
    let ax2 = CanonicalTerm::eq_term(CoreType::Set, f(c1), c2.clone());
    let ax3 = p(c0);
    let ax4 = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(p(CanonicalTerm::Bound(0)), p(f(CanonicalTerm::Bound(0)))),
    );
    for t in [ax1, ax2, ax3, ax4] {
        facts.push(check_closed(ctx.global_typing(), &t));
    }
    let goal = check_scoped(&ctx, &p(c2));
    (ctx, goal, facts)
}

#[test]
fn deep_oracle_exercises_all_three_guidance_hooks_in_tier2_beyond_1024_with_zero_rejections() {
    // 1,200 distractors + 4 relevant axioms = 1,204 premises (> old MAX_PREMISES = 1024).
    let (ctx, goal, facts) = wide_chain_problem(1_200);
    let rows: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            source: PremiseSource::Imported,
            fact,
        })
        .collect();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    // Force Tier-1 to exhaust cleanly (tiny Tier-1 budget, only superposition enabled) so Tier-2 runs!
    let mut cfg = SolverConfig::enabled_default();
    cfg.enable_direct = false;
    cfg.enable_congruence = false;
    cfg.enable_prop_inst = false;
    cfg.budget.max_work = 1_024;
    cfg.budget.max_clauses = 512;
    cfg.tier2.enabled = true;
    cfg.tier2.work_multiplier = 64;
    cfg.tier2.clause_multiplier = 8;

    let oracle = Arc::new(DeepOracle {
        keep_limit: 8,
        prefer_single_internal: true,
        ..Default::default()
    });
    let policy = Guidance::new(ID, oracle.clone());
    let out = solve_guided(&problem, &cfg, &policy);
    let SolveOutcome::Proved(proof) = out else {
        panic!("expected Tier-2 guided proof, got {out:?}");
    };
    let used_imports: Vec<_> = proof
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &used_imports, &goal, &proof.proof);
    // Every used premise slot must map back to the 4 real axioms at indices 1200..1204!
    assert!(!proof.used_premises.is_empty());
    assert!(proof.used_premises.iter().all(|&ix| ix >= 1_200));

    // Verify Hook 1 (`premises_rich`): ran in Tier-2 over ALL 1,204 premises (> 1024!), un-prefiltered.
    let tiers = oracle.seen_tiers.lock().unwrap().clone();
    assert!(
        tiers
            .iter()
            .any(|&(t, n_cands, tot, pre)| t == 2 && n_cands == 1_204 && tot == 1_204 && !pre),
        "expected Tier-2 rich premise ranking on all 1204 premises, saw {tiers:?}"
    );
    // Verify Hook 2 (`clauses`): global neural queue scored batches of passive clauses.
    assert!(
        oracle.clause_batches.load(Ordering::Relaxed) >= 1
            && oracle.clause_items.load(Ordering::Relaxed) >= 4,
        "expected global neural clause scoring in Tier-2"
    );
    // Verify Hook 3 (`schedule`): saw both `tier2/*` top-level AND `superposition/t2_*` internals!
    let scheds = oracle.seen_schedules.lock().unwrap().clone();
    assert!(
        scheds
            .iter()
            .any(|s| s.iter().any(|n| n.starts_with("tier2/"))),
        "expected tier2/* schedule offer, saw {scheds:?}"
    );
    assert!(
        scheds
            .iter()
            .any(|s| s.iter().all(|n| n.starts_with("superposition/t2_"))),
        "expected superposition/t2_* internal strategy schedule offer, saw {scheds:?}"
    );

    // Completeness fallback test: sabotaged premise pruner drops the 4 relevant axioms,
    // yet Tier-2 full-premise fallback STILL proves the goal cleanly with 0 kernel rejections!
    let saboteur = Arc::new(DeepOracle {
        sabotage_premises: true,
        keep_limit: 4,
        prefer_single_internal: false,
        ..Default::default()
    });
    let sab_policy = Guidance::new(ID, saboteur);
    let sab_out = solve_guided(&problem, &cfg, &sab_policy);
    let SolveOutcome::Proved(sab_proof) = sab_out else {
        panic!("sabotaged premise pruning must still fall back to full premises, got {sab_out:?}");
    };
    let sab_imports: Vec<_> = sab_proof
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &sab_imports, &goal, &sab_proof.proof);

    // Zero-regression unguided parity check: plain `solve` still works identically after guided runs.
    let plain_out = solve(&problem, &cfg);
    let SolveOutcome::Proved(plain_proof) = plain_out else {
        panic!("plain unguided solve must still prove, got {plain_out:?}");
    };
    let plain_imports: Vec<_> = plain_proof
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &plain_imports, &goal, &plain_proof.proof);
}

#[test]
fn huge_theory_sine_coarse_filter_and_tier3_schedule_work_with_zero_rejections() {
    // 4,200 distractors + 4 relevant axioms = 4,204 premises (> MAX_DEEP_DIRECT_PREMISES = 4096),
    // exercising SInE coarse-filtering + neural rerank (`prefiltered == true`) in Tier-2!
    let (ctx, goal, facts) = wide_chain_problem(4_200);
    let rows: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            source: PremiseSource::Imported,
            fact,
        })
        .collect();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.enable_direct = false;
    cfg.enable_congruence = false;
    cfg.enable_prop_inst = false;
    cfg.budget.max_work = 1_024;
    cfg.budget.max_clauses = 512;
    cfg.tier2.enabled = true;
    cfg.tier2.work_multiplier = 64;
    cfg.tier2.clause_multiplier = 8;

    let oracle = Arc::new(DeepOracle {
        keep_limit: 8,
        prefer_single_internal: true,
        ..Default::default()
    });
    let policy = Guidance::new(ID, oracle.clone());
    let SolveOutcome::Proved(proof) = solve_guided(&problem, &cfg, &policy) else {
        panic!("expected SInE-prefiltered guided proof on 4204 premises");
    };
    let used_imports: Vec<_> = proof
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &used_imports, &goal, &proof.proof);
    assert!(proof.used_premises.iter().all(|&ix| ix >= 4_200));

    let tiers = oracle.seen_tiers.lock().unwrap().clone();
    assert!(
        tiers.iter().any(|&(t, n_cands, tot, pre)| t == 2
            && pre
            && tot == 4_204
            && n_cands > 0
            && n_cands <= crate::guidance::MAX_SINE_RERANK_PREMISES),
        "expected SInE-prefiltered Tier-2 rerank on 4204 premises, saw {tiers:?}"
    );

    // Also verify Tier-3 hooks (`tier3/*` and `superposition/t3_*` and `tier == 3` in `premises_rich`)
    // trigger cleanly when Tier-1 and Tier-2 exhaust on an unprovable goal under Tier-3 thresholds.
    let mut t3_cfg = SolverConfig::enabled_default();
    t3_cfg.enable_direct = false;
    t3_cfg.enable_congruence = false;
    t3_cfg.enable_prop_inst = false;
    t3_cfg.budget.max_work = 16_384;
    t3_cfg.budget.max_clauses = 256;
    t3_cfg.tier2.enabled = true;
    t3_cfg.tier2.work_multiplier = 16;
    // Build a satisfiable, non-saturating AC+Horn theory (`f(x,y)=f(y,x)`, `f(f(x,y),z)=f(x,f(y,z))`,
    // `P(a)`, `∀x. P(x) => P(f(x, a))`, goal `P(b)`) with small `max_clauses = 64` so Tier-1 and
    // Tier-2 hit `ClauseLimit`/`BudgetExhausted` and escalate into Tier-3!
    t3_cfg.budget.max_clauses = 64;
    let bin_s = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let t3_typing = GlobalTyping::from_lookup(move |id: &u32| match *id {
        1 => Some(bin_s.clone()),
        3 => Some(s2p.clone()),
        4 | 5 => Some(CoreType::Set),
        _ => None,
    });
    let t3_ctx = ProofContext::root(checked_foundation().unwrap(), t3_typing);
    let f2 = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(1), x), y)
    };
    let comm_ax = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Set,
                f2(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                f2(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
            ),
        ),
    );
    let assoc_ax = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    f2(
                        f2(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    f2(
                        CanonicalTerm::Bound(2),
                        f2(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let step_ax = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
            CanonicalTerm::app(
                CanonicalTerm::Global(3),
                f2(CanonicalTerm::Bound(0), CanonicalTerm::Global(4)),
            ),
        ),
    );
    let base_ax = CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Global(4));
    let f_comm = check_closed(t3_ctx.global_typing(), &comm_ax);
    let f_assoc = check_closed(t3_ctx.global_typing(), &assoc_ax);
    let f_step = check_closed(t3_ctx.global_typing(), &step_ax);
    let f_base = check_closed(t3_ctx.global_typing(), &base_ax);
    let t3_rows = [
        SolverPremise {
            name: "comm",
            source: PremiseSource::Imported,
            fact: &f_comm,
        },
        SolverPremise {
            name: "assoc",
            source: PremiseSource::Imported,
            fact: &f_assoc,
        },
        SolverPremise {
            name: "step",
            source: PremiseSource::Imported,
            fact: &f_step,
        },
        SolverPremise {
            name: "base",
            source: PremiseSource::Imported,
            fact: &f_base,
        },
    ];
    let t3_goal = check_scoped(
        &t3_ctx,
        &CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Global(5)),
    );
    let t3_problem = SolverProblem {
        ctx: &t3_ctx,
        goal: &t3_goal,
        premises: &t3_rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    struct Tier3CapOracle {
        saw_t3_prem: AtomicUsize,
        saw_t3_engine: AtomicUsize,
        saw_t3_internal: AtomicUsize,
    }
    impl Advisor for Tier3CapOracle {
        fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
            if req.strategies.iter().any(|s| s.name.starts_with("tier3/")) {
                self.saw_t3_engine.fetch_add(1, Ordering::Relaxed);
                return Some(
                    req.strategies
                        .iter()
                        .map(|s| {
                            if s.name == "tier3/superposition" {
                                Allocation {
                                    score: 100,
                                    work: s.cap.min(2_048),
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            if req
                .strategies
                .iter()
                .all(|s| s.name.starts_with("superposition/t3_"))
            {
                self.saw_t3_internal.fetch_add(1, Ordering::Relaxed);
                return Some(
                    req.strategies
                        .iter()
                        .enumerate()
                        .map(|(i, s)| {
                            if i == 0 {
                                Allocation {
                                    score: 10,
                                    work: s.cap.min(1_024),
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            // Cap Tier-2 quickly so escalation to Tier-3 is instant in the unit test!
            if req.strategies.iter().any(|s| s.name.starts_with("tier2/")) {
                return Some(
                    req.strategies
                        .iter()
                        .map(|s| {
                            if s.name == "tier2/superposition" {
                                Allocation {
                                    score: 100,
                                    work: s.cap,
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            if req
                .strategies
                .iter()
                .all(|s| s.name.starts_with("superposition/t2_"))
            {
                return Some(
                    req.strategies
                        .iter()
                        .enumerate()
                        .map(|(i, s)| {
                            if i == 0 {
                                Allocation {
                                    score: 10,
                                    work: s.cap.min(2_048),
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            None
        }

        fn premises_rich(&self, req: &crate::guidance::RichPremiseRequest<'_>) -> Option<Ranking> {
            if req.tier == 3 {
                self.saw_t3_prem.fetch_add(1, Ordering::Relaxed);
            }
            None
        }
    }
    let t3_oracle = Arc::new(Tier3CapOracle {
        saw_t3_prem: AtomicUsize::new(0),
        saw_t3_engine: AtomicUsize::new(0),
        saw_t3_internal: AtomicUsize::new(0),
    });
    let t3_policy = Guidance::new(ID, t3_oracle.clone());
    let t3_out = solve_guided(&t3_problem, &t3_cfg, &t3_policy);
    assert!(matches!(t3_out, SolveOutcome::Incomplete { .. }));
    assert!(t3_oracle.saw_t3_prem.load(Ordering::Relaxed) >= 1);
    assert!(t3_oracle.saw_t3_engine.load(Ordering::Relaxed) >= 1);
    assert!(t3_oracle.saw_t3_internal.load(Ordering::Relaxed) >= 1);
}

#[test]
fn tier2_abstaining_faulty_and_partial_advisors_preserve_exact_parity_and_completeness() {
    let (ctx, goal, facts) = wide_chain_problem(1_100);
    let rows: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            source: PremiseSource::Imported,
            fact,
        })
        .collect();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.enable_direct = false;
    cfg.enable_congruence = false;
    cfg.enable_prop_inst = false;
    cfg.budget.max_work = 1_024;
    cfg.budget.max_clauses = 512;
    cfg.tier2.enabled = true;
    cfg.tier2.work_multiplier = 64;
    cfg.tier2.clause_multiplier = 8;

    let SolveOutcome::Proved(mut plain) = solve(&problem, &cfg) else {
        panic!("plain Tier-2 solve must prove");
    };
    plain.stats.elapsed = Default::default();

    // abstaining / invalid / panicking advisors must NOT debit Tier-2 work or alter outcome!
    for failure in [
        Fault::Unavailable,
        Fault::Length,
        Fault::Overspend,
        Fault::Empty,
        Fault::Panic,
    ] {
        let policy = Guidance::new(ID, Arc::new(failure));
        let SolveOutcome::Proved(mut out) = solve_guided(&problem, &cfg, &policy) else {
            panic!("faulty advisor must fall back cleanly to plain Tier-2 proof");
        };
        out.stats.elapsed = Default::default();
        assert_eq!(out.used_premises, plain.used_premises);
        assert_eq!(out.engine, plain.engine);
        assert_eq!(out.stats.work_used, plain.stats.work_used);
    }

    // partial internal `superposition/t2_*` cap (`work = 1` on strategy 0, `0` on rest)
    // and misrouted `tier2/ho_reduce` (with `slots.is_none()`) must still fall back and prove!
    struct PartialMisroute;
    impl Advisor for PartialMisroute {
        fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
            if req.strategies.iter().any(|s| s.name.starts_with("tier2/")) {
                return Some(
                    req.strategies
                        .iter()
                        .map(|s| {
                            if s.name == "tier2/ho_reduce" {
                                Allocation {
                                    score: 100,
                                    work: s.cap,
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            if req
                .strategies
                .iter()
                .all(|s| s.name.starts_with("superposition/t2_"))
            {
                return Some(
                    req.strategies
                        .iter()
                        .enumerate()
                        .map(|(i, _)| Allocation {
                            score: 10,
                            work: usize::from(i == 0),
                        })
                        .collect(),
                );
            }
            None
        }
    }
    let pm_policy = Guidance::new(ID, Arc::new(PartialMisroute));
    let SolveOutcome::Proved(pm_proof) = solve_guided(&problem, &cfg, &pm_policy) else {
        panic!("misrouted tier2 engine and tiny partial internal schedule must fall back to prove");
    };
    let pm_imports: Vec<_> = pm_proof
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &pm_imports, &goal, &pm_proof.proof);

    // Tier-1 `ScheduleRequest::premises` stays populated even when a premise is a
    // giant shared DAG that exhausts `encode_rich_premises_with_prems`'s `node_budget`.
    let ctx_dag = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let mut dag = Arc::new(CanonicalTerm::Global(5));
    for _ in 0..24 {
        dag = Arc::new(CanonicalTerm::And(dag.clone(), dag));
    }
    let f_dag = check_closed(ctx_dag.global_typing(), &dag);
    let f_ok = check_closed(ctx_dag.global_typing(), &CanonicalTerm::Global(5));
    let dag_rows = [
        SolverPremise {
            name: "dag",
            source: PremiseSource::Imported,
            fact: &f_dag,
        },
        SolverPremise {
            name: "ok",
            source: PremiseSource::Imported,
            fact: &f_ok,
        },
    ];
    let dag_goal = check_scoped(&ctx_dag, &CanonicalTerm::Global(5));
    let dag_prob = SolverProblem {
        ctx: &ctx_dag,
        goal: &dag_goal,
        premises: &dag_rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let dag_counter = Arc::new(Counter::default());
    let dag_policy = Guidance::new(ID, dag_counter.clone());
    let mut dag_cfg = SolverConfig::enabled_default();
    dag_cfg.budget.max_work = 1_024;
    let SolveOutcome::Proved(_) = solve_guided(&dag_prob, &dag_cfg, &dag_policy) else {
        panic!("shared DAG problem must prove");
    };
    assert_eq!(
        dag_counter.2.load(Ordering::Relaxed),
        2,
        "ScheduleRequest::premises must remain populated even when rich DAG encoding hits budget"
    );
}

#[test]
fn guided_synthesize_witness_proves_and_discards_malformed_candidates() {
    use crate::guidance::{AstProgram, AstToken, SynthesisRequest, SynthesisTask, TypeToken};
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let gt = GlobalTyping::from_lookup({
        let s2s = s2s.clone();
        move |id: &u32| match *id {
            1 | 2 | 3 => Some(s2s.clone()), // k, g, h : Set -> Set
            _ => None,
        }
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    // Premise: `∀x:Set. k (g (h (g x))) = x`
    let inv_premise = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Set,
                Arc::new(app(
                    CanonicalTerm::Global(1),
                    app(
                        CanonicalTerm::Global(2),
                        app(
                            CanonicalTerm::Global(3),
                            app(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
                        ),
                    ),
                )),
                Arc::new(CanonicalTerm::Bound(0)),
            )),
        ),
    );
    // Goal: `∃f : Set -> Set. ∀x:Set. k (f x) = x`
    let goal_term = CanonicalTerm::Exists(
        s2s.clone(),
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Set,
                Arc::new(app(
                    CanonicalTerm::Global(1),
                    app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                )),
                Arc::new(CanonicalTerm::Bound(0)),
            )),
        )),
    );
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &goal_term);
    let rows = [SolverPremise {
        name: "right_inv",
        fact: &inv_premise,
        source: PremiseSource::Imported,
    }];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = false;
    assert!(
        matches!(
            solve(&prob, &cfg),
            SolveOutcome::Incomplete { reason, .. } if !reason.is_rejected()
        ),
        "nested composition right-inverse witness must not be synthesized heuristically in Tier-1"
    );

    #[derive(Default)]
    struct WitnessOracle(AtomicUsize);
    impl Advisor for WitnessOracle {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::Witness {
                return None;
            }
            self.0.fetch_add(1, Ordering::Relaxed);
            assert_eq!(
                req.target_type,
                &[TypeToken::Arrow, TypeToken::Set, TypeToken::Set]
            );
            assert!(req.ctx_binders.is_empty());
            assert_eq!(req.goal.first(), Some(&AstToken::Exists));
            assert_eq!(req.premises.len(), 1);
            // Goal introduces `k` as symbol 1; premise `k (g (h (g x))) = x` introduces `g` (2) and `h` (3).
            assert_eq!(req.symbols.len(), 3);
            let prem_syms: Vec<u32> = req.premises[0]
                .iter()
                .filter_map(|tok| match tok {
                    AstToken::Symbol(id) => Some(*id),
                    _ => None,
                })
                .collect();
            assert_eq!(prem_syms.len(), 4);
            let (g_id, h_id) = (prem_syms[1], prem_syms[2]);
            Some(vec![
                // Syntax error: empty program.
                AstProgram { tokens: vec![] },
                // Out-of-range anonymous symbol ID.
                AstProgram {
                    tokens: vec![AstToken::Symbol(999)],
                },
                // Out-of-scope de Bruijn index.
                AstProgram {
                    tokens: vec![AstToken::Bound(42)],
                },
                // Well-formed but wrong CoreType (`Prop` instead of `Set -> Set`).
                AstProgram {
                    tokens: vec![AstToken::Truth],
                },
                // Valid witness `λx:Set. g (h (g x))`.
                AstProgram {
                    tokens: vec![
                        AstToken::Lam,
                        AstToken::Type(TypeToken::Set),
                        AstToken::App,
                        AstToken::Symbol(g_id),
                        AstToken::App,
                        AstToken::Symbol(h_id),
                        AstToken::App,
                        AstToken::Symbol(g_id),
                        AstToken::Bound(0),
                    ],
                },
            ])
        }
    }

    let oracle = Arc::new(WitnessOracle::default());
    let policy = Guidance::new(ID, oracle.clone());
    let SolveOutcome::Proved(solved) = solve_guided(&prob, &cfg, &policy) else {
        panic!("oracle Witness synthesis must prove right-inverse composition existential");
    };
    assert!(oracle.0.load(Ordering::Relaxed) >= 1);
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| {
            assert_eq!(ix, 0);
            inv_premise.clone()
        })
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Panicking and malformed-only advisors must silently fall back with zero rejections.
    struct PanicSynth;
    impl Advisor for PanicSynth {
        fn synthesize(&self, _: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            panic!("synthesize backend crashed")
        }
    }
    let panic_policy = Guidance::new(ID, Arc::new(PanicSynth));
    assert!(matches!(
        solve_guided(&prob, &cfg, &panic_policy),
        SolveOutcome::Incomplete { reason, .. } if !reason.is_rejected()
    ));
    assert!(!guidance::active());
}

fn strengthened_induction_problem() -> (
    ProofContext<u32>,
    ScopedCheckedCore<u32>,
    Vec<FrozenCheckedCore<u32>>,
) {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup({
        let s2s = s2s.clone();
        let s2o = s2o.clone();
        move |id: &u32| match *id {
            1 => Some(CoreType::Set), // z
            2 => Some(s2s.clone()),   // s : Set -> Set
            3 => Some(s2o.clone()),   // P : Set -> Prop
            4 => Some(s2o.clone()),   // Q : Set -> Prop
            _ => None,
        }
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let pz = check_closed(&gt, &app(CanonicalTerm::Global(3), CanonicalTerm::Global(1)));
    let qz = check_closed(&gt, &app(CanonicalTerm::Global(4), CanonicalTerm::Global(1)));
    let step = |target_pred: u32| {
        check_closed(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(CanonicalTerm::And(
                        Arc::new(app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0))),
                        Arc::new(app(CanonicalTerm::Global(4), CanonicalTerm::Bound(0))),
                    )),
                    Arc::new(app(
                        CanonicalTerm::Global(target_pred),
                        app(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
                    )),
                )),
            ),
        )
    };
    let step_p = step(3);
    let step_q = step(4);
    let ind = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(CanonicalTerm::And(
                    Arc::new(app(CanonicalTerm::Bound(0), CanonicalTerm::Global(1))),
                    Arc::new(CanonicalTerm::Forall(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Imp(
                            Arc::new(app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                            Arc::new(app(
                                CanonicalTerm::Bound(1),
                                app(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
                            )),
                        )),
                    )),
                )),
                Arc::new(CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                )),
            )),
        ),
    );
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0))),
        ),
    );
    (ctx, goal, vec![pz, qz, step_p, step_q, ind])
}

#[test]
fn guided_synthesize_induction_pred_proves_and_discards_malformed_candidates() {
    use crate::guidance::{AstProgram, AstToken, SynthesisRequest, SynthesisTask, TypeToken};
    let (ctx, goal, facts) = strengthened_induction_problem();
    let rows: Vec<_> = facts
        .iter()
        .enumerate()
        .map(|(i, fact)| SolverPremise {
            name: ["pz", "qz", "step_p", "step_q", "ind"][i],
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = false;
    assert!(
        matches!(
            solve(&prob, &cfg),
            SolveOutcome::Incomplete { reason, .. } if !reason.is_rejected()
        ),
        "mutual induction goal without invariant strengthening must not prove unguided in Tier-1"
    );

    #[derive(Default)]
    struct IndPredOracle(AtomicUsize);
    impl Advisor for IndPredOracle {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::InductionPred {
                return None;
            }
            self.0.fetch_add(1, Ordering::Relaxed);
            let s2o = [TypeToken::Arrow, TypeToken::Set, TypeToken::Prop];
            assert_eq!(req.target_type, &s2o);
            let pred_ids: Vec<u32> = req
                .symbols
                .iter()
                .filter(|s| s.core_type == s2o)
                .map(|s| s.id)
                .collect();
            assert_eq!(pred_ids.len(), 2);
            let (p_id, q_id) = (pred_ids[0], pred_ids[1]);
            Some(vec![
                // Truncated AST.
                AstProgram {
                    tokens: vec![AstToken::Lam, AstToken::Type(TypeToken::Set)],
                },
                // Invalid 0 symbol ID.
                AstProgram {
                    tokens: vec![AstToken::Symbol(0)],
                },
                // Invalid intrinsic code.
                AstProgram {
                    tokens: vec![AstToken::Intrinsic(255)],
                },
                // Wrong type (`Set -> Set`, not `Set -> Prop`).
                AstProgram {
                    tokens: vec![
                        AstToken::Lam,
                        AstToken::Type(TypeToken::Set),
                        AstToken::Bound(0),
                    ],
                },
                // Valid strengthened invariant `λx:Set. P(x) ∧ Q(x)`.
                AstProgram {
                    tokens: vec![
                        AstToken::Lam,
                        AstToken::Type(TypeToken::Set),
                        AstToken::And,
                        AstToken::App,
                        AstToken::Symbol(p_id),
                        AstToken::Bound(0),
                        AstToken::App,
                        AstToken::Symbol(q_id),
                        AstToken::Bound(0),
                    ],
                },
            ])
        }
    }

    let oracle = Arc::new(IndPredOracle::default());
    let policy = Guidance::new(ID, oracle.clone());
    let SolveOutcome::Proved(solved) = solve_guided(&prob, &cfg, &policy) else {
        panic!("oracle InductionPred synthesis must prove strengthened mutual induction theorem");
    };
    assert!(oracle.0.load(Ordering::Relaxed) >= 1);
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn guided_synthesize_cut_lemma_proves_in_tier3_and_safely_falls_back() {
    use crate::guidance::{AstProgram, AstToken, SynthesisRequest, SynthesisTask, TypeToken};
    let (ctx, goal, facts) = strengthened_induction_problem();
    let rows: Vec<_> = facts
        .iter()
        .enumerate()
        .map(|(i, fact)| SolverPremise {
            name: ["pz", "qz", "step_p", "step_q", "ind"][i],
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    // Small `max_clauses` lets Tier-1 and Tier-2 terminate rapidly with `ClauseLimit` and
    // escalate cleanly into Tier-3 where `SynthesisTask::CutLemma` is queried.
    let mut cfg = SolverConfig::enabled_default();
    cfg.budget.max_clauses = 64;
    cfg.tier2.clause_multiplier = 2;

    #[derive(Default)]
    struct CutOracle(AtomicUsize);
    impl Advisor for CutOracle {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::CutLemma {
                return None;
            }
            self.0.fetch_add(1, Ordering::Relaxed);
            assert_eq!(req.tier, 3);
            assert_eq!(req.target_type, &[TypeToken::Prop]);
            let s2o = [TypeToken::Arrow, TypeToken::Set, TypeToken::Prop];
            let pred_ids: Vec<u32> = req
                .symbols
                .iter()
                .filter(|s| s.core_type == s2o)
                .map(|s| s.id)
                .collect();
            assert_eq!(pred_ids.len(), 2);
            let (p_id, q_id) = (pred_ids[0], pred_ids[1]);
            Some(vec![
                // Malformed truncated formula (silently discarded).
                AstProgram {
                    tokens: vec![AstToken::Forall, AstToken::Type(TypeToken::Set)],
                },
                // Wrong type `Set -> Prop` instead of `Prop` (silently discarded).
                AstProgram {
                    tokens: vec![AstToken::Symbol(p_id)],
                },
                // Top-1 valid `Prop` that is unprovable (`Falsum`) — must roll back cleanly!
                AstProgram {
                    tokens: vec![AstToken::Falsum],
                },
                // Top-2 valid `Prop` cut lemma: `∀x:Set. P(x) ∧ Q(x)`.
                AstProgram {
                    tokens: vec![
                        AstToken::Forall,
                        AstToken::Type(TypeToken::Set),
                        AstToken::And,
                        AstToken::App,
                        AstToken::Symbol(p_id),
                        AstToken::Bound(0),
                        AstToken::App,
                        AstToken::Symbol(q_id),
                        AstToken::Bound(0),
                    ],
                },
            ])
        }
    }

    let oracle = Arc::new(CutOracle::default());
    let policy = Guidance::new(ID, oracle.clone());
    let SolveOutcome::Proved(solved) = solve_guided(&prob, &cfg, &policy) else {
        panic!("oracle CutLemma synthesis must prove strengthened induction in Tier-3");
    };
    assert_eq!(oracle.0.load(Ordering::Relaxed), 1);
    assert_eq!(solved.engine, "guided_cut");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Safe fallback check: a panicking or unprovable-lemma `CutLemma` advisor invoked on
    // Tier-3 entry must NEVER reject and must leave normal Tier-3 search able to prove a
    // Tier-3-solvable obligation!
    // 11 premises + 1 negated goal = 12 clauses: exceeds Tier-1 (5) and Tier-2 (10), proves in Tier-3 (30).
    let mut fb_cfg = SolverConfig::enabled_default();
    fb_cfg.enable_congruence = false;
    fb_cfg.enable_prop_inst = false;
    fb_cfg.budget.max_clauses = 5;
    fb_cfg.tier2.clause_multiplier = 2; // Tier-1=5, Tier-2=10, Tier-3=30 clauses.
    let foundation_fb = checked_foundation().expect("foundation");
    let s2s_fb = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o_fb = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt_fb = GlobalTyping::from_lookup({
        let s2s_fb = s2s_fb.clone();
        let s2o_fb = s2o_fb.clone();
        move |id: &u32| match *id {
            100 => Some(CoreType::Set),   // a : Set
            101 => Some(s2s_fb.clone()),  // f : Set -> Set
            1..=11 => Some(s2o_fb.clone()), // P1..P11 : Set -> Prop
            _ => None,
        }
    });
    let app_fb = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let mut chain_facts: Vec<FrozenCheckedCore<u32>> = Vec::new();
    chain_facts.push(check_closed(
        &gt_fb,
        &app_fb(CanonicalTerm::Global(1), CanonicalTerm::Global(100)),
    ));
    for k in 1..11u32 {
        chain_facts.push(check_closed(
            &gt_fb,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app_fb(CanonicalTerm::Global(k), CanonicalTerm::Bound(0))),
                    Arc::new(app_fb(
                        CanonicalTerm::Global(k + 1),
                        app_fb(CanonicalTerm::Global(101), CanonicalTerm::Bound(0)),
                    )),
                )),
            ),
        ));
    }
    let chain_rows: Vec<_> = chain_facts
        .iter()
        .map(|fact| SolverPremise {
            name: "step",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let mut f10_a = CanonicalTerm::Global(100);
    for _ in 0..10 {
        f10_a = app_fb(CanonicalTerm::Global(101), f10_a);
    }
    let fb_ctx = ProofContext::root(foundation_fb, gt_fb);
    let fb_goal = check_scoped(&fb_ctx, &app_fb(CanonicalTerm::Global(11), f10_a));
    let fb_prob = SolverProblem {
        ctx: &fb_ctx,
        goal: &fb_goal,
        premises: &chain_rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    // First verify a `CutLemma` whose `sub2` (`ext_ctx ⊢ goal`) uses `direct::run` on the new
    // hypothesis `L = (goal ∧ True)` via `with_context(&ext_ctx)` without any kernel mismatch.
    struct DirectHypCut(AtomicUsize);
    impl Advisor for DirectHypCut {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::CutLemma {
                return None;
            }
            self.0.fetch_add(1, Ordering::Relaxed);
            // Propose `And(goal, Truth)` directly from `req.goal` tokens.
            let mut toks = Vec::with_capacity(req.goal.len() + 2);
            toks.push(AstToken::And);
            toks.extend_from_slice(req.goal);
            toks.push(AstToken::Truth);
            Some(vec![AstProgram { tokens: toks }])
        }
    }
    let dc_oracle = Arc::new(DirectHypCut(AtomicUsize::new(0)));
    let dc_policy = Guidance::new(ID, dc_oracle.clone());
    let SolveOutcome::Proved(dc_solved) = solve_guided(&fb_prob, &fb_cfg, &dc_policy) else {
        panic!("CutLemma with direct-engine sub2 hypothesis must prove");
    };
    assert_eq!(dc_oracle.0.load(Ordering::Relaxed), 1);
    assert_eq!(dc_solved.engine, "guided_cut");
    let dc_imports: Vec<_> = dc_solved
        .used_premises
        .iter()
        .map(|&ix| chain_facts[ix].clone())
        .collect();
    assert_replays(&fb_ctx, &dc_imports, &fb_goal, &dc_solved.proof);

    struct UnprovableOrPanicCut {
        do_panic: bool,
        calls: AtomicUsize,
    }
    impl Advisor for UnprovableOrPanicCut {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::CutLemma {
                return None;
            }
            self.calls.fetch_add(1, Ordering::Relaxed);
            if self.do_panic {
                panic!("cut synthesizer panicked");
            }
            Some(vec![
                AstProgram {
                    tokens: vec![AstToken::Symbol(999)],
                },
                AstProgram {
                    tokens: vec![AstToken::Falsum],
                },
            ])
        }
    }
    for do_panic in [false, true] {
        let adv = Arc::new(UnprovableOrPanicCut {
            do_panic,
            calls: AtomicUsize::new(0),
        });
        let fb_policy = Guidance::new(ID, adv.clone());
        let SolveOutcome::Proved(fb_solved) = solve_guided(&fb_prob, &fb_cfg, &fb_policy) else {
            panic!("failed/panicking CutLemma advisor must fall back without losing completeness");
        };
        assert_eq!(
            adv.calls.load(Ordering::Relaxed),
            1,
            "fallback test must actually exercise Tier-3 CutLemma invocation"
        );
        let fb_imports: Vec<_> = fb_solved
            .used_premises
            .iter()
            .map(|&ix| chain_facts[ix].clone())
            .collect();
        assert_replays(&fb_ctx, &fb_imports, &fb_goal, &fb_solved.proof);
        assert!(!guidance::active());
    }
}

#[test]
fn guided_synthesize_conversion_limit_and_nearest_first_hypotheses_never_reject() {
    use crate::guidance::{AstProgram, AstToken, SynthesisRequest, SynthesisTask, TypeToken};
    use felix_core::CoreIntrinsicTag;

    // Build well-typed 243-token Church-doubling term `f_20 : Set -> Set`:
    // bottom-up `beta_norm` reduces `f_20 Empty` in 61 steps, whereas `felix_kernel`
    // call-by-name `conversion_proof` hits `ConversionFailure::LimitExhausted`.
    // Must classify as `ReconstructionLimit` and NEVER latch `RejectionReason::Kernel`.
    let mut f20: Vec<AstToken> = Vec::with_capacity(243);
    for _ in 0..20 {
        f20.extend_from_slice(&[
            AstToken::App,
            AstToken::Lam,
            AstToken::Type(TypeToken::Arrow),
            AstToken::Type(TypeToken::Set),
            AstToken::Type(TypeToken::Set),
            AstToken::Lam,
            AstToken::Type(TypeToken::Set),
            AstToken::App,
            AstToken::Bound(1),
            AstToken::App,
            AstToken::Bound(1),
            AstToken::Bound(0),
        ]);
    }
    f20.extend_from_slice(&[AstToken::Lam, AstToken::Type(TypeToken::Set), AstToken::Bound(0)]);
    assert_eq!(f20.len(), 243);

    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let gt = GlobalTyping::from_lookup(|id: &u32| (1..=2).contains(id).then_some(CoreType::Prop));
    let ctx_root = ProofContext::root(foundation, gt);
    let h_old = check_scoped(&ctx_root, &CanonicalTerm::Global(1));
    let ctx_1 = ctx_root.extend_hypothesis(h_old);
    let h_new = check_scoped(
        &ctx_1,
        &CanonicalTerm::And(
            Arc::new(CanonicalTerm::Global(1)),
            Arc::new(CanonicalTerm::Truth),
        ),
    );
    let ctx = ctx_1.extend_hypothesis(h_new);

    // Goal: `∃h:Set->Set. h Empty = Empty` under local hyps `[h_new, h_old]`.
    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::Exists(
            s2s,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Set,
                Arc::new(CanonicalTerm::App(
                    Arc::new(CanonicalTerm::Bound(0)),
                    Arc::new(empty.clone()),
                )),
                Arc::new(empty),
            )),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = false;

    struct AdvWitness {
        f20: Vec<AstToken>,
        calls: AtomicUsize,
    }
    impl Advisor for AdvWitness {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::Witness {
                return None;
            }
            self.calls.fetch_add(1, Ordering::Relaxed);
            // Verify nearest-first hypothesis order: `h_new = Global(1) ∧ True` precedes `h_old = Global(1)`.
            assert_eq!(req.hypotheses.len(), 2);
            assert_eq!(
                req.hypotheses[0],
                vec![AstToken::And, AstToken::Symbol(1), AstToken::Truth]
            );
            assert_eq!(req.hypotheses[1], vec![AstToken::Symbol(1)]);
            // Put adversarial `f_20` FIRST (trips kernel conversion limit), followed by `λx. x`.
            Some(vec![
                AstProgram {
                    tokens: self.f20.clone(),
                },
                AstProgram {
                    tokens: vec![
                        AstToken::Lam,
                        AstToken::Type(TypeToken::Set),
                        AstToken::Bound(0),
                    ],
                },
            ])
        }
    }

    let adv = Arc::new(AdvWitness {
        f20: f20.clone(),
        calls: AtomicUsize::new(0),
    });
    let policy = Guidance::new(ID, adv.clone());
    let SolveOutcome::Proved(solved) = solve_guided(&prob, &cfg, &policy) else {
        panic!("Witness conversion-limit candidate must roll back without rejection so next candidate proves");
    };
    assert!(adv.calls.load(Ordering::Relaxed) >= 1);
    assert_replays(&ctx, &[], &goal, &solved.proof);

    // Also test adversarial `f_20` via `CutLemma`: `Eq(Set, App(f_20, Empty), Empty)` in Tier-3.
    let mut cut_cfg = SolverConfig::enabled_default();
    cut_cfg.enable_congruence = false;
    cut_cfg.enable_prop_inst = false;
    cut_cfg.budget.max_clauses = 5;
    cut_cfg.tier2.clause_multiplier = 2;
    let foundation_c = checked_foundation().expect("foundation");
    let s2s_c = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o_c = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt_c = GlobalTyping::from_lookup({
        let s2s_c = s2s_c.clone();
        let s2o_c = s2o_c.clone();
        move |id: &u32| match *id {
            100 => Some(CoreType::Set),
            101 => Some(s2s_c.clone()),
            1..=11 => Some(s2o_c.clone()),
            _ => None,
        }
    });
    let app_c = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let mut facts_c: Vec<FrozenCheckedCore<u32>> = vec![check_closed(
        &gt_c,
        &app_c(CanonicalTerm::Global(1), CanonicalTerm::Global(100)),
    )];
    for k in 1..11u32 {
        facts_c.push(check_closed(
            &gt_c,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app_c(CanonicalTerm::Global(k), CanonicalTerm::Bound(0))),
                    Arc::new(app_c(
                        CanonicalTerm::Global(k + 1),
                        app_c(CanonicalTerm::Global(101), CanonicalTerm::Bound(0)),
                    )),
                )),
            ),
        ));
    }
    let rows_c: Vec<_> = facts_c
        .iter()
        .map(|fact| SolverPremise {
            name: "step",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let mut f10_a = CanonicalTerm::Global(100);
    for _ in 0..10 {
        f10_a = app_c(CanonicalTerm::Global(101), f10_a);
    }
    let ctx_c = ProofContext::root(foundation_c, gt_c);
    let goal_c = check_scoped(&ctx_c, &app_c(CanonicalTerm::Global(11), f10_a));
    let prob_c = SolverProblem {
        ctx: &ctx_c,
        goal: &goal_c,
        premises: &rows_c,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    let mut cut_eq_toks = vec![AstToken::Eq, AstToken::Type(TypeToken::Set), AstToken::App];
    cut_eq_toks.extend_from_slice(&f20);
    cut_eq_toks.push(AstToken::Intrinsic(CoreIntrinsicTag::Empty.code()));
    cut_eq_toks.push(AstToken::Intrinsic(CoreIntrinsicTag::Empty.code()));

    struct AdvCut {
        toks: Vec<AstToken>,
        calls: AtomicUsize,
    }
    impl Advisor for AdvCut {
        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::CutLemma {
                return None;
            }
            self.calls.fetch_add(1, Ordering::Relaxed);
            Some(vec![AstProgram {
                tokens: self.toks.clone(),
            }])
        }
    }
    let adv_cut = Arc::new(AdvCut {
        toks: cut_eq_toks,
        calls: AtomicUsize::new(0),
    });
    let cut_policy = Guidance::new(ID, adv_cut.clone());
    let SolveOutcome::Proved(cut_solved) = solve_guided(&prob_c, &cut_cfg, &cut_policy) else {
        panic!("CutLemma hitting kernel conversion limit must roll back cleanly and allow Tier-3 fallback to prove");
    };
    assert_eq!(adv_cut.calls.load(Ordering::Relaxed), 1);
    let cut_imports: Vec<_> = cut_solved
        .used_premises
        .iter()
        .map(|&ix| facts_c[ix].clone())
        .collect();
    assert_replays(&ctx_c, &cut_imports, &goal_c, &cut_solved.proof);
    assert!(!guidance::active());
}

#[test]
fn guided_r33_superposition_induction_pred_synthesis_proves_and_replays() {
    use crate::guidance::{AstProgram, AstToken, SynthesisRequest, SynthesisTask, TypeToken};
    let (ctx, goal, facts) = strengthened_induction_problem();
    let rows: Vec<_> = facts
        .iter()
        .enumerate()
        .map(|(i, fact)| SolverPremise {
            name: ["pz", "qz", "step_p", "step_q", "ind"][i],
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    #[derive(Default)]
    struct SupIndOracle(AtomicUsize);
    impl Advisor for SupIndOracle {
        fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
            // Route Tier-1 and Tier-2 directly to `superposition` so `ho_reduce` is bypassed and
            // `superposition/induction.rs`'s `Advisor::synthesize(InductionPred)` hook is tested.
            if req
                .strategies
                .iter()
                .any(|s| s.name == "superposition" || s.name == "tier2/superposition")
            {
                return Some(
                    req.strategies
                        .iter()
                        .map(|s| {
                            if s.name == "superposition" || s.name == "tier2/superposition" {
                                Allocation {
                                    score: 100,
                                    work: s.cap,
                                }
                            } else {
                                Allocation { score: 0, work: 0 }
                            }
                        })
                        .collect(),
                );
            }
            None
        }

        fn synthesize(&self, req: &SynthesisRequest<'_>) -> Option<Vec<AstProgram>> {
            if req.task != SynthesisTask::InductionPred || req.tier < 2 {
                return None;
            }
            self.0.fetch_add(1, Ordering::Relaxed);
            let s2o = [TypeToken::Arrow, TypeToken::Set, TypeToken::Prop];
            let pred_ids: Vec<u32> = req
                .symbols
                .iter()
                .filter(|s| s.core_type == s2o)
                .map(|s| s.id)
                .collect();
            if pred_ids.len() < 2 {
                return None;
            }
            let (p_id, q_id) = (pred_ids[0], pred_ids[1]);
            Some(vec![
                // Malformed & wrong-type candidates must be silently ignored.
                AstProgram { tokens: vec![] },
                AstProgram {
                    tokens: vec![AstToken::Truth],
                },
                // Valid strengthened invariant `λx:Set. P(x) ∧ Q(x)`.
                AstProgram {
                    tokens: vec![
                        AstToken::Lam,
                        AstToken::Type(TypeToken::Set),
                        AstToken::And,
                        AstToken::App,
                        AstToken::Symbol(p_id),
                        AstToken::Bound(0),
                        AstToken::App,
                        AstToken::Symbol(q_id),
                        AstToken::Bound(0),
                    ],
                },
            ])
        }
    }

    let oracle = Arc::new(SupIndOracle::default());
    let policy = Guidance::new(ID, oracle.clone());
    let mut cfg = SolverConfig::enabled_default();
    cfg.enable_direct = false;
    cfg.enable_congruence = false;
    cfg.enable_prop_inst = false;
    cfg.tier2.enabled = true;
    cfg.budget.max_work = 4_096;
    cfg.budget.max_clauses = 512;
    cfg.tier2.work_multiplier = 8;
    cfg.tier2.clause_multiplier = 4;

    let SolveOutcome::Proved(solved) = solve_guided(&prob, &cfg, &policy) else {
        panic!("R33B: superposition Advisor::synthesize(InductionPred) must prove strengthened induction");
    };
    assert_eq!(solved.engine, "superposition");
    assert!(oracle.0.load(Ordering::Relaxed) >= 1);
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| facts[ix].clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
    assert!(!guidance::active());
}

#[test]
fn hook_selection_is_local_and_part_of_the_policy() {
    struct Only(guidance::Hooks);
    impl Advisor for Only {
        fn hooks(&self) -> guidance::Hooks {
            self.0
        }
        fn premises(&self, request: &PremiseRequest<'_>) -> Option<Ranking> {
            PreferLast.premises(request)
        }
    }
    let make = |hooks| Guidance::new(ID, Arc::new(Only(hooks)));
    let disabled = make(guidance::Hooks::default());
    let rank = make(guidance::Hooks {
        premises: true,
        ..Default::default()
    });
    let clause = make(guidance::Hooks {
        clauses: true,
        ..Default::default()
    });
    assert_ne!(rank.policy_bytes(), clause.policy_bytes());
    assert_ne!(disabled.policy_bytes(), clause.policy_bytes());
    assert_eq!(
        make(guidance::Hooks::ALL).policy_bytes(),
        Guidance::new(ID, Arc::new(PreferLast)).policy_bytes()
    );
    let cfg = SolverConfig::enabled_default();
    problem(|p, imports| {
        let plain = result(p, imports, solve(p, &cfg));
        for policy in [&disabled, &clause] {
            assert_eq!(result(p, imports, solve_guided(p, &cfg, policy)), plain);
        }
        assert_eq!(result(p, imports, solve_guided(p, &cfg, &rank)).0, [2]);
    });
    guidance::enter(&rank, || {
        assert!(guidance::plans_search());
        assert!(!guidance::schedules());
        assert!(!guidance::synthesizes());
        assert!(!guidance::scores_clauses());
        guidance::enter(&clause, || {
            assert!(!guidance::plans_search());
            assert!(guidance::scores_clauses());
        });
        assert!(guidance::ranks_premises());
    });
    assert!(!guidance::plans_search());
}

#[test]
fn panic_during_hook_declaration_disables_all_callbacks() {
    struct Broken;
    impl Advisor for Broken {
        fn hooks(&self) -> guidance::Hooks {
            panic!("failed to load backend");
        }
    }
    let policy = Guidance::new(ID, Arc::new(Broken));
    guidance::enter(&policy, || {
        assert!(!guidance::plans_search());
        assert!(!guidance::scores_clauses());
        assert!(!guidance::synthesizes());
    });
}

#[test]
fn rescue_preserves_the_original_proof_and_separates_cache_identity() {
    let policy = Guidance::new(ID, Arc::new(PreferLast));
    let rescue = policy.clone().on_failure();
    assert_ne!(rescue.policy_bytes(), policy.policy_bytes());
    let cfg = SolverConfig::enabled_default();
    problem(|p, imports| {
        let original = result(p, imports, solve(p, &cfg));
        let first = result(p, imports, solve_guided(p, &cfg, &rescue));
        assert_eq!(first, original);
        assert_eq!(first.0, [0]);
    });
}

#[test]
fn rescue_retries_once_only_for_search_failures() {
    use IncompleteReason::*;
    let policy = Guidance::new(ID, Arc::new(PreferLast)).on_failure();
    for reason in [
        BudgetExhausted,
        ClauseLimit,
        ReconstructionLimit,
        Saturated,
        UnsupportedFragment,
        Disabled,
        Rejected(crate::RejectionReason::GoalMismatch),
    ] {
        let mut calls = Vec::new();
        guidance::enter(&policy, || {
            let res = guidance::search::<()>(|| {
                calls.push(guidance::active());
                Err(reason)
            });
            assert_eq!(res, Err(reason));
            assert!(guidance::active());
        });
        if matches!(reason, UnsupportedFragment | Disabled | Rejected(_)) {
            assert_eq!(calls, [false]);
        } else {
            assert_eq!(calls, [false, true]);
        }
        assert!(!guidance::active());
    }
}

#[test]
fn rescue_charges_both_attempts_on_a_real_miss() {
    let policy = Guidance::new(ID, Arc::new(PreferLast));
    let mut cfg = SolverConfig::enabled_default();
    cfg.budget.max_work = 64;
    cfg.tier2.enabled = false;
    problem(|p, _| {
        let goal = check_scoped(p.ctx, &CanonicalTerm::Falsum);
        let other = SolverProblem { goal: &goal, ..*p };
        let miss = |out| match out {
            SolveOutcome::Incomplete { reason, stats } => {
                assert!(matches!(
                    reason,
                    IncompleteReason::BudgetExhausted | IncompleteReason::Saturated
                ));
                stats
            }
            SolveOutcome::Proved(_) => panic!("proved a false goal"),
        };
        let first = miss(solve(&other, &cfg));
        let second = miss(solve_guided(&other, &cfg, &policy));
        let both = miss(solve_guided(&other, &cfg, &policy.clone().on_failure()));
        assert!(first.work_used > 0 && second.work_used > 0);
        assert_eq!(both.work_used, first.work_used + second.work_used);
        assert_eq!(
            both.clauses_generated,
            first.clauses_generated + second.clauses_generated
        );
    });
}
