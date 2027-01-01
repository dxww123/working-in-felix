//! Bounded ordered resolution and superposition. The portfolio shares one
//! clausification and one symbol table. Only a successfully reconstructed
//! refutation can publish proof nodes or premise slots to the caller.

mod avatar;
mod avatar_loop;
mod calculus;
mod cnf;
mod epr;
mod guarded_ac;
mod herbrand;
mod ho_infer;
mod ho_unif;
mod induction;
mod ordering;
mod portfolio;
#[cfg(feature = "workload")]
mod probe_trace;
mod progress;
mod reconstruct_clausal;
mod rewrite_eval;
mod search;
mod semantic_split;
mod strategies;
mod sym_lift;
mod term;
mod unify;
mod unit_equality;

use std::collections::HashSet;

use felix_core::CanonicalTerm;
use felix_kernel::ProofContext;

use crate::engines::{percent, BudgetTracker, EngineResult};
use crate::reconstruct::ProofReconstructor;
use crate::{IncompleteReason, SolverPremise, SolverProblem};

use self::avatar::{run_ground_cdcl_euf_pass, GroundCdclOutcome};
use self::avatar_loop::saturate_pass_avatar;
pub(crate) use self::cnf::is_qf_euf_tautology_with_work;
use self::cnf::{
    build_general_split_view, clausify_problem, enter_refutation_context, OuterWrapper,
    RawInputClause,
};
use self::epr::{is_epr_candidate, run_epr_grounding_pass};
use self::guarded_ac::run_guarded_ac_pass;
use self::herbrand::{is_bounded_herbrand_candidate, run_bounded_herbrand_pass};
use self::progress::{Progress, SearchResult};
use self::reconstruct_clausal::{reconstruct_refutation, unwind_outer_wrappers};
use self::search::{
    build_twee_alias_clauses, detect_urr_mode, prune_pure_literal_clauses,
    prune_subsumed_input_units, run_positive_urr_pass, saturate_pass, SaturationOutcome, UrrMode,
};
use self::semantic_split::{
    collect_canonical_demod_goals, collect_canonical_split_cands, try_avatar_ground_split,
};
use self::term::{SymMeta, SymTable};

pub const ENGINE_NAME: &str = "superposition";

pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let mut progress = Progress::new();
    if let Some(reason) = reconstructor.rejection().or_else(|| budget.rejection()) {
        return progress.incomplete(reason);
    }
    let initial = budget.remaining_work();
    if initial == 0 {
        return progress.incomplete(IncompleteReason::BudgetExhausted);
    }
    let Some((ctx, wrappers)) = enter_refutation_context(problem.ctx, problem.goal) else {
        return progress.incomplete(IncompleteReason::UnsupportedFragment);
    };
    let mut table = SymTable::new();
    table.positional_only = budget.local_retry;
    #[cfg(feature = "workload")]
    let started = std::time::Instant::now();
    let prepared = clausify_problem(&ctx, problem.premises, &mut table, budget);
    #[cfg(feature = "workload")]
    crate::workload::clausified(started.elapsed());
    progress.charge(initial - budget.remaining_work(), 0);
    let (inputs, all_clausified) = match prepared {
        Ok(inputs) => inputs,
        Err(reason) => return progress.incomplete(reason),
    };
    if inputs.is_empty() {
        return progress.incomplete(IncompleteReason::UnsupportedFragment);
    }
    if budget.remaining_work() == 0 {
        return progress.incomplete(IncompleteReason::BudgetExhausted);
    }

    let ret_sorts = table.ret_sorts_vec();
    let (surviving, pure_equations, prune_work) = prune_inputs(
        &inputs,
        &table,
        &ret_sorts,
        budget.is_tier2(),
        budget.is_tier3(),
    );
    if prune_work > 0 {
        let charge = prune_work.min(budget.remaining_work());
        if charge > 0 && budget.consume_work(charge) {
            progress.charge(charge, 0);
        }
        if budget.remaining_work() == 0 {
            return progress.incomplete(IncompleteReason::BudgetExhausted);
        }
    }
    let mut search = Refutation {
        problem_ctx: problem.ctx,
        ctx,
        wrappers,
        table,
        inputs,
        surviving,
        pure_equations,
        all_clausified,
        progress,
        candidates: Vec::new(),
        demod_goals: Vec::new(),
    };
    match search.search(problem, initial, budget, reconstructor) {
        Ok(proof) => search.progress.finish(proof),
        Err(why) => search.progress.incomplete(budget.reject(why)),
    }
}

/// Do pure-literal pruning before frequency analysis. Tier two also removes
/// disjunctions already subsumed by an exact unit clause. Recognize pure
/// unit equations during that scan, before any mixed clauses are removed.
fn prune_inputs<G: Clone + Ord>(
    inputs: &[RawInputClause],
    table: &SymTable<G>,
    sym_sorts: &[u16],
    tier2: bool,
    tier3: bool,
) -> (Vec<usize>, bool, usize) {
    let mut surviving = prune_pure_literal_clauses(inputs, table.len(), |s| {
        matches!(
            table.kind(s),
            term::SymKind::HoApp | term::SymKind::PropTrue
        )
    });
    let mut pure_equations = tier2 && surviving.len() == inputs.len();
    let mut prune_work = 0usize;
    if tier2 && surviving.len() > 2 {
        // Collect exact units BEFORE unit-subsumption so specialized units still drop
        // exact-matching disjunctions (`P(a) ∨ Q(b)`) even when `P(X)` subsumes `P(a)`.
        let units: HashSet<_> = surviving
            .iter()
            .filter_map(|&idx| {
                pure_equations = pure_equations && unit_equality::is_equation(&inputs[idx]);
                match inputs[idx].lits.as_slice() {
                    [unit] => Some(unit),
                    _ => None,
                }
            })
            .collect();
        if !units.is_empty() {
            surviving.retain(|&idx| {
                let lits = &inputs[idx].lits;
                lits.len() <= 1 || !lits.iter().any(|l| units.contains(l))
            });
        }
        if tier3 {
            let (deduped, work) = prune_subsumed_input_units(inputs, surviving, sym_sorts);
            surviving = deduped;
            prune_work = work;
        }
    } else if pure_equations {
        pure_equations = inputs.iter().all(unit_equality::is_equation);
    }
    (surviving, pure_equations, prune_work)
}

struct Refutation<'a, G: Ord> {
    problem_ctx: &'a ProofContext<G>,
    ctx: ProofContext<G>,
    wrappers: Vec<OuterWrapper<G>>,
    table: SymTable<G>,
    inputs: Vec<RawInputClause>,
    surviving: Vec<usize>,
    pure_equations: bool,
    all_clausified: bool,
    progress: Progress,
    candidates: Vec<CanonicalTerm<G>>,
    demod_goals: Vec<CanonicalTerm<G>>,
}

impl<G: Clone + Ord> Refutation<'_, G> {
    fn search(
        &mut self,
        problem: &SolverProblem<'_, G>,
        initial: usize,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        let premises = problem.premises;
        let large = self.surviving.len() >= 64;
        let named_strategies = if budget.is_tier3() {
            strategies::tier3(&self.inputs, &self.surviving, large, budget.local_retry)
        } else if budget.is_tier2() {
            strategies::tier2(&self.inputs, &self.surviving, large, budget.local_retry)
        } else {
            strategies::tier1(large)
        };
        let ground_proof = self.ground(budget, rec)?;
        if ground_proof.is_some() || self.progress.complete_sat {
            return Ok(ground_proof);
        }
        if self.progress.reconstruction_failures == 0 {
            let epr_proof = self.epr(budget, rec)?;
            if epr_proof.is_some() || self.progress.complete_sat {
                return Ok(epr_proof);
            }
        }
        if budget.is_tier2() {
            if self.pure_equations {
                #[cfg(feature = "workload")]
                let trace =
                    probe_trace::Start::new("unit_equality", self.inputs.len(), budget, None);
                let outcome =
                    unit_equality::probe(&self.inputs, self.table.is_many_sorted(), budget);
                #[cfg(feature = "workload")]
                trace.finish(budget, &outcome);
                if let Some(outcome) = outcome {
                    if let Some(proof) = self.probe(outcome, budget, rec)? {
                        return Ok(Some(proof));
                    }
                }
            }
            if rewrite_eval::eligible(&self.inputs) {
                let before = budget.remaining_work();
                #[cfg(feature = "workload")]
                let trace =
                    probe_trace::Start::new("rewrite_eval", self.inputs.len(), budget, None);
                let outcome = rewrite_eval::probe(&self.inputs, &self.table, budget);
                #[cfg(feature = "workload")]
                trace.finish(budget, &outcome);
                if let Some(outcome) = outcome {
                    if let Some(proof) = self.probe(outcome, budget, rec)? {
                        return Ok(Some(proof));
                    }
                } else {
                    self.progress.charge(before - budget.remaining_work(), 0);
                }
            }
            if !budget.is_tier3() {
                let before = budget.remaining_work();
                #[cfg(feature = "workload")]
                let trace =
                    probe_trace::Start::new("guarded_ac", self.surviving.len(), budget, None);
                let outcome =
                    run_guarded_ac_pass(&self.inputs, &self.surviving, &self.table, budget);
                #[cfg(feature = "workload")]
                trace.finish(budget, &outcome);
                if let Some(outcome) = outcome {
                    if let Some(proof) = self.probe(outcome, budget, rec)? {
                        return Ok(Some(proof));
                    }
                } else {
                    self.progress.charge(before - budget.remaining_work(), 0);
                }
            }
        }

        // Run positive URR / condensed detachment BEFORE scheduling the saturation portfolio so
        // fast URR refutations incur zero advisor calls and `remaining_work` matches offered caps.
        let urr_mode = detect_urr_mode(&self.inputs, &self.surviving);
        if urr_mode != UrrMode::None {
            let urr_meta = self.table.snapshot_meta();
            if let Some(proof) = self.positive_urr_mode(urr_mode, &urr_meta, budget, rec)? {
                return Ok(Some(proof));
            }
        }
        if budget.is_tier2() && self.progress.reconstruction_failures == 0 {
            if let Some(proof) = self.bounded_herbrand(budget, rec)? {
                return Ok(Some(proof));
            }
        }

        // Allow `Advisor::schedule` to reorder, filter (`work == 0`), and assign explicit work
        // caps to Superposition's internal `StrategySpec` portfolio across Tier-1, Tier-2, and
        // Tier-3. Zero overhead and bit-for-bit default schedule when unguided or abstaining.
        #[cfg(feature = "guidance")]
        let (guided_strategies, fallback_strategies): (
            Option<Vec<(search::StrategySpec, usize)>>,
            Vec<(search::StrategySpec, usize)>,
        ) = if crate::guidance::schedules()
            && !named_strategies.is_empty()
            && budget.remaining_work() > 0
        {
            let rem = budget.remaining_work();
            let pfeat = crate::guidance::problem(problem);
            let offers: Vec<crate::guidance::Strategy> = named_strategies
                .iter()
                .map(|ns| crate::guidance::Strategy {
                    name: ns.name,
                    cap: rem,
                })
                .collect();
            match crate::guidance::schedule(&crate::guidance::ScheduleRequest {
                problem: &pfeat,
                premises: &[],
                strategies: &offers,
                budget: crate::SolverBudget {
                    max_work: rem,
                    max_clauses: budget.max_clauses(),
                    max_proof_nodes: rec.remaining_nodes(),
                },
            }) {
                Some(allocs) => {
                    let mut chosen: Vec<_> = Vec::new();
                    let mut unchosen: Vec<(search::StrategySpec, usize)> = Vec::new();
                    for (ns, a) in named_strategies.iter().zip(allocs) {
                        if a.work > 0 {
                            chosen.push((ns.spec, a.work, a.score));
                        } else {
                            unchosen.push((ns.spec, ns.weight));
                        }
                    }
                    chosen.sort_by_key(|&(_, _, score)| std::cmp::Reverse(score));
                    let ordered = chosen.into_iter().map(|(s, w, _)| (s, w)).collect();
                    let fb = if !unchosen.is_empty() {
                        unchosen
                    } else {
                        named_strategies
                            .into_iter()
                            .map(|ns| (ns.spec, ns.weight))
                            .collect()
                    };
                    (Some(ordered), fb)
                }
                None => (
                    None,
                    named_strategies
                        .into_iter()
                        .map(|ns| (ns.spec, ns.weight))
                        .collect(),
                ),
            }
        } else {
            (
                None,
                named_strategies
                    .into_iter()
                    .map(|ns| (ns.spec, ns.weight))
                    .collect(),
            )
        };
        #[cfg(not(feature = "guidance"))]
        let (guided_strategies, fallback_strategies): (
            Option<Vec<(search::StrategySpec, usize)>>,
            Vec<(search::StrategySpec, usize)>,
        ) = (
            None,
            named_strategies
                .into_iter()
                .map(|ns| (ns.spec, ns.weight))
                .collect(),
        );

        let mut active_specs = guided_strategies
            .as_deref()
            .into_iter()
            .flatten()
            .chain(
                (!budget.has_full_fallback() || guided_strategies.is_none())
                    .then_some(fallback_strategies.as_slice())
                    .into_iter()
                    .flatten(),
            );
        let need_aliases = active_specs.clone().any(|(s, _)| s.use_tgt);
        let need_general_split = active_specs.any(|(s, _)| s.use_general_split);

        // Create general-splitting view and aliases before taking the immutable symbol
        // snapshot shared with the workers. Neither the proof context nor G crosses threads.
        let split_surviving = if need_general_split && !self.surviving.is_empty() {
            let before = budget.remaining_work();
            let view = build_general_split_view(
                &mut self.inputs,
                &self.surviving,
                &mut self.table,
                budget,
            );
            self.progress.charge(before - budget.remaining_work(), 0);
            view
        } else {
            None
        };
        let aliases = if need_aliases {
            build_twee_alias_clauses(&self.inputs, &self.surviving, &mut self.table)
        } else {
            Vec::new()
        };
        let meta = self.table.snapshot_meta();
        let complete_flag = self.all_clausified
            && !self.table.is_many_sorted()
            && !self.table.has_templates()
            && !self.table.has_ho_app();
        #[cfg(feature = "guidance")]
        let allow_post_demod_ind = (budget.is_tier3() && !budget.has_full_fallback())
            || (budget.is_tier2() && crate::guidance::synthesizes());
        #[cfg(not(feature = "guidance"))]
        let allow_post_demod_ind = budget.is_tier3() && !budget.has_full_fallback();
        let ind_reserve = if allow_post_demod_ind
            && budget.remaining_work() >= 12_288
            && induction::has_induction_schema(&self.ctx, premises, budget, &mut self.progress)
        {
            if budget.is_tier3() {
                percent(budget.remaining_work(), 18).clamp(3_072, 65_536)
            } else {
                percent(budget.remaining_work(), 8).clamp(3_072, 16_384)
            }
        } else {
            0
        };
        let main_cap = budget.remaining_work().saturating_sub(ind_reserve);
        let use_reserved = ind_reserve > 0 && main_cap >= 4_096;
        let run_portfolio = |this: &mut Self,
                             b: &mut BudgetTracker,
                             rec: &mut ProofReconstructor<'_, G>,
                             initial_work: usize|
         -> Result<(Option<felix_kernel::BuiltProof<G>>, bool), crate::RejectionReason> {
            #[cfg(feature = "guidance")]
            let (plan, post_guided_fallback) = if let Some(explicit_jobs) = guided_strategies {
                (
                    portfolio::Plan::explicit(explicit_jobs, complete_flag),
                    (!b.has_full_fallback()).then_some(fallback_strategies),
                )
            } else {
                (
                    portfolio::Plan::new(fallback_strategies, initial_work, b, complete_flag),
                    None,
                )
            };
            #[cfg(not(feature = "guidance"))]
            let (plan, post_guided_fallback): (_, Option<Vec<(search::StrategySpec, usize)>>) = (
                portfolio::Plan::new(fallback_strategies, initial_work, b, complete_flag),
                None,
            );
            let consider_splits = plan.consider_splits(b);
            let mut hook_state = (&mut this.demod_goals, &mut this.candidates, &mut *rec);
            let proof = plan.run_with_early_probe(
                &mut hook_state,
                b,
                &mut this.progress,
                |strategy, local, cap| {
                    let run = if strategy.use_avatar {
                        saturate_pass_avatar
                    } else {
                        saturate_pass
                    };
                    let surv = if strategy.use_general_split {
                        split_surviving.as_deref().unwrap_or(&this.surviving)
                    } else {
                        &this.surviving
                    };
                    run(&this.inputs, surv, &aliases, strategy, &meta, local, cap)
                },
                |(_, _, rec), progress, budget, arena, empty| {
                    progress.rebuild(this.problem_ctx, rec, budget, |trial, budget| {
                        reconstruct_refutation(
                            empty,
                            arena,
                            &this.ctx,
                            &this.wrappers,
                            &this.table,
                            trial,
                            budget,
                        )
                    })
                },
                |(demod_goals, candidates, _), splits, dgoals| {
                    if use_reserved {
                        collect_canonical_demod_goals(
                            dgoals,
                            &this.table,
                            &this.ctx,
                            demod_goals,
                        );
                    }
                    if !consider_splits {
                        return false;
                    }
                    collect_canonical_split_cands(
                        splits,
                        &this.table,
                        &this.ctx,
                        candidates,
                    );
                    !candidates.is_empty()
                },
                |(demod_goals, _, rec), progress, budget| {
                    if use_reserved
                        && budget.is_tier3()
                        && !demod_goals.is_empty()
                        && !progress.complete_sat
                        && progress.reconstruction_failures == 0
                    {
                        let early_cap = percent(ind_reserve, 15)
                            .clamp(2_048, 8_192)
                            .min(budget.remaining_work());
                        if early_cap >= 2_048 {
                            let mut trial = rec.clone();
                            let mut eb = budget.with_work_cap(early_cap);
                            let allowance = eb.remaining_work();
                            let ind_res = induction::try_early_induction_probe(
                                &this.ctx,
                                premises,
                                demod_goals,
                                &mut eb,
                                &mut trial,
                                progress,
                            );
                            budget.settle(allowance, &eb);
                            if let Some(fal_pf) = ind_res? {
                                if let Some(proof) = progress.rebuild(
                                    this.problem_ctx,
                                    &mut trial,
                                    budget,
                                    |r, _| unwind_outer_wrappers(fal_pf, &this.wrappers, r),
                                )? {
                                    **rec = trial;
                                    return Ok(Some(proof));
                                }
                            }
                        }
                    }
                    Ok(None)
                },
            )?;
            if proof.is_some() {
                return Ok((proof, consider_splits));
            }
            if let Some(fb_specs) = post_guided_fallback {
                if !fb_specs.is_empty() && b.remaining_work() > 0 && !this.progress.complete_sat {
                    let fb_rem = b.remaining_work();
                    let fb_plan = portfolio::Plan::new(fb_specs, fb_rem, b, complete_flag);
                    let fb_splits = fb_plan.consider_splits(b);
                    let fb_proof = fb_plan.run(
                        b,
                        &mut this.progress,
                        |strategy, local, cap| {
                            let run = if strategy.use_avatar {
                                saturate_pass_avatar
                            } else {
                                saturate_pass
                            };
                            let surv = if strategy.use_general_split {
                                split_surviving.as_deref().unwrap_or(&this.surviving)
                            } else {
                                &this.surviving
                            };
                            run(&this.inputs, surv, &aliases, strategy, &meta, local, cap)
                        },
                        |progress, budget, arena, empty| {
                            progress.rebuild(this.problem_ctx, rec, budget, |trial, budget| {
                                reconstruct_refutation(
                                    empty,
                                    arena,
                                    &this.ctx,
                                    &this.wrappers,
                                    &this.table,
                                    trial,
                                    budget,
                                )
                            })
                        },
                        |splits, dgoals| {
                            if use_reserved {
                                collect_canonical_demod_goals(
                                    dgoals,
                                    &this.table,
                                    &this.ctx,
                                    &mut this.demod_goals,
                                );
                            }
                            if !fb_splits {
                                return false;
                            }
                            collect_canonical_split_cands(
                                splits,
                                &this.table,
                                &this.ctx,
                                &mut this.candidates,
                            );
                            !this.candidates.is_empty()
                        },
                    )?;
                    if fb_proof.is_some() || !fb_splits {
                        return Ok((fb_proof, fb_splits));
                    }
                }
            }
            Ok((None, consider_splits))
        };
        let (proof, consider_splits) = if use_reserved {
            let mut main_budget = budget.with_work_cap(main_cap);
            let allowance = main_budget.remaining_work();
            let res = run_portfolio(self, &mut main_budget, rec, allowance);
            budget.settle(allowance, &main_budget);
            res?
        } else {
            run_portfolio(self, budget, rec, initial)?
        };
        if proof.is_some() {
            return Ok(proof);
        }
        if use_reserved
            && !self.progress.complete_sat
            && self.progress.reconstruction_failures == 0
            && budget.remaining_work() >= 2_048
        {
            let mut trial = rec.clone();
            let ind_res = if consider_splits && !self.candidates.is_empty() {
                let mut ind_budget = budget.with_work_cap(ind_reserve.min(budget.remaining_work()));
                let allowance = ind_budget.remaining_work();
                let res = induction::try_post_demod_induction(
                    &self.ctx,
                    premises,
                    &self.demod_goals,
                    &mut ind_budget,
                    &mut trial,
                    &mut self.progress,
                );
                budget.settle(allowance, &ind_budget);
                res
            } else {
                induction::try_post_demod_induction(
                    &self.ctx,
                    premises,
                    &self.demod_goals,
                    budget,
                    &mut trial,
                    &mut self.progress,
                )
            }?;
            if let Some(fal_pf) = ind_res {
                if let Some(proof) =
                    self.progress
                        .rebuild(self.problem_ctx, &mut trial, budget, |r, _| {
                            unwind_outer_wrappers(fal_pf, &self.wrappers, r)
                        })?
                {
                    *rec = trial;
                    return Ok(Some(proof));
                }
            }
        }
        if !consider_splits || self.progress.reconstruction_failures > 0 {
            return Ok(None);
        }
        self.split(premises, budget, rec)
    }

    fn ground(
        &mut self,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        let pure_ground = !self.surviving.is_empty()
            && self
                .surviving
                .iter()
                .all(|&idx| self.inputs[idx].lits.iter().all(|l| l.atom.is_ground()));
        let cap = percent(budget.remaining_work(), if pure_ground { 60 } else { 15 }).max(256);
        #[cfg(feature = "workload")]
        let trace =
            probe_trace::Start::new("ground_cdcl_euf", self.surviving.len(), budget, Some(cap));
        let outcome = run_ground_cdcl_euf_pass(
            &self.inputs,
            &self.surviving,
            |s| self.table.is_cc_safe(s),
            budget,
            cap,
        );
        #[cfg(feature = "workload")]
        trace.finish(budget, &outcome);
        match outcome {
            GroundCdclOutcome::Refuted(outcome @ SaturationOutcome::Refuted { .. }) => {
                return self.probe(outcome, budget, rec);
            }
            GroundCdclOutcome::CompleteSat {
                work_used,
                clauses_generated,
            } => {
                self.progress.charge(work_used, clauses_generated);
                self.progress.complete_sat = self.all_clausified
                    && !self.table.is_many_sorted()
                    && !self.table.has_templates()
                    && !self.table.has_ho_app();
            }
            GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated,
            } => {
                self.progress.charge(work_used, clauses_generated);
            }
            GroundCdclOutcome::Refuted(_) => {}
        }
        Ok(None)
    }

    fn epr(
        &mut self,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        if is_epr_candidate(&self.inputs, &self.surviving, self.table.is_many_sorted()) {
            let cap = percent(budget.remaining_work(), 25).max(256);
            #[cfg(feature = "workload")]
            let trace =
                probe_trace::Start::new("epr_cdcl_euf", self.surviving.len(), budget, Some(cap));
            let mut ho_app_syms = std::collections::HashSet::new();
            let mut prop_true_sym = None;
            for i in 0..self.table.len() {
                let sid = term::SymId(i as u32);
                match self.table.kind(sid) {
                    term::SymKind::HoApp => {
                        ho_app_syms.insert(sid);
                    }
                    term::SymKind::PropTrue => prop_true_sym = Some(sid),
                    _ => {}
                }
            }
            let outcome = run_epr_grounding_pass(
                &self.inputs,
                &self.surviving,
                self.table.is_many_sorted(),
                self.table.empty_set_sym,
                ho_app_syms,
                prop_true_sym,
                |s| self.table.is_cc_safe(s),
                budget,
                cap,
            );
            #[cfg(feature = "workload")]
            trace.finish(budget, &outcome);
            match outcome {
                GroundCdclOutcome::Refuted(outcome @ SaturationOutcome::Refuted { .. }) => {
                    return self.probe(outcome, budget, rec);
                }
                GroundCdclOutcome::CompleteSat {
                    work_used,
                    clauses_generated,
                } => {
                    self.progress.charge(work_used, clauses_generated);
                    self.progress.complete_sat = self.all_clausified
                        && !self.table.is_many_sorted()
                        && !self.table.has_templates()
                        && !self.table.has_ho_app();
                }
                GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated,
                } => {
                    self.progress.charge(work_used, clauses_generated);
                }
                GroundCdclOutcome::Refuted(_) => {}
            }
            return Ok(None);
        }
        Ok(None)
    }

    fn bounded_herbrand(
        &mut self,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        if is_bounded_herbrand_candidate(&self.inputs, &self.surviving, &self.table) {
            let max_hb_cap = if budget.is_tier3() { 24_576 } else { 8_192 };
            let cap = percent(budget.remaining_work(), 20).clamp(256, max_hb_cap);
            #[cfg(feature = "workload")]
            let trace = probe_trace::Start::new(
                "bounded_herbrand_cdcl_euf",
                self.surviving.len(),
                budget,
                Some(cap),
            );
            let outcome = run_bounded_herbrand_pass(
                &self.inputs,
                &self.surviving,
                &self.table,
                budget,
                cap,
            );
            #[cfg(feature = "workload")]
            trace.finish(budget, &outcome);
            match outcome {
                GroundCdclOutcome::Refuted(outcome @ SaturationOutcome::Refuted { .. }) => {
                    return self.probe(outcome, budget, rec);
                }
                GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated,
                }
                | GroundCdclOutcome::CompleteSat {
                    work_used,
                    clauses_generated,
                } => {
                    self.progress.charge(work_used, clauses_generated);
                }
                GroundCdclOutcome::Refuted(_) => {}
            }
        }
        Ok(None)
    }

    fn positive_urr_mode(
        &mut self,
        mode: UrrMode,
        meta: &SymMeta,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        let pct = if mode == UrrMode::CondensedDetachment {
            40
        } else {
            20
        };
        let cap = percent(budget.remaining_work(), pct).max(256);
        #[cfg(feature = "workload")]
        let trace = probe_trace::Start::new(
            if mode == UrrMode::CondensedDetachment {
                "condensed_detachment"
            } else {
                "positive_urr"
            },
            self.surviving.len(),
            budget,
            Some(cap),
        );
        let outcome = run_positive_urr_pass(&self.inputs, &self.surviving, mode, meta, budget, cap);
        #[cfg(feature = "workload")]
        trace.finish(budget, &outcome);
        self.probe(outcome, budget, rec)
    }

    fn probe(
        &mut self,
        outcome: SaturationOutcome,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        self.progress.record(&outcome);
        if let SaturationOutcome::Refuted {
            arena,
            empty_clause,
            ..
        } = outcome
        {
            self.progress.rebuild(self.problem_ctx, rec, budget, |trial, budget| {
                reconstruct_refutation(
                    empty_clause,
                    &arena,
                    &self.ctx,
                    &self.wrappers,
                    &self.table,
                    trial,
                    budget,
                )
            })
        } else {
            Ok(None)
        }
    }

    fn split(
        &mut self,
        premises: &[SolverPremise<'_, G>],
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> SearchResult<G> {
        if self.progress.complete_sat || budget.remaining_work() < 512 {
            return Ok(None);
        }
        for formula in self.candidates.iter().take(2) {
            if budget.remaining_work() < 384 {
                break;
            }
            let mut trial = rec.clone();
            let falsum = try_avatar_ground_split(
                &self.ctx,
                premises,
                formula,
                0,
                budget,
                &mut trial,
                &mut self.progress,
            )?;
            if let Some(pf) = falsum {
                if let Some(proof) =
                    self.progress
                        .rebuild(self.problem_ctx, &mut trial, budget, |r, _| {
                            unwind_outer_wrappers(pf, &self.wrappers, r)
                        })?
                {
                    *rec = trial;
                    return Ok(Some(proof));
                }
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod r30_unit_tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget};
    use felix_core::{check_canonical_core, checked_foundation, CoreType, GlobalTyping};
    use std::sync::Arc;

    #[test]
    fn zfc_sep_lambda_with_prop_ite_never_interns_spurious_ho_app() {
        let foundation = checked_foundation().expect("foundation");
        let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
        let sep_ty = CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set))),
        );
        let ite_ty = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(s2s2s));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 | 2 => Some(CoreType::Set),
            10 => Some(sep_ty.clone()),
            11 => Some(ite_ty.clone()),
            12 => Some(s2s.clone()),
            20 => Some(s2o.clone()),
            _ => None,
        });
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            app(app(f, x), y)
        };
        let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
        };
        let a = CanonicalTerm::Global(1);
        let b = CanonicalTerm::Global(2);
        let sep = app2(
            CanonicalTerm::Global(10),
            a.clone(),
            CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(app(CanonicalTerm::Global(20), CanonicalTerm::Bound(0))),
            ),
        );
        let f1 = check_canonical_core(&gt, &eq_s(app(CanonicalTerm::Global(12), sep.clone()), b.clone()))
            .expect("f1");
        let f2 = check_canonical_core(
            &gt,
            &eq_s(app(app2(CanonicalTerm::Global(11), CanonicalTerm::Truth, a.clone()), b.clone()), a),
        )
        .expect("f2");
        let prems = [
            SolverPremise { name: "f1", fact: &f1, source: PremiseSource::Imported },
            SolverPremise { name: "f2", fact: &f2, source: PremiseSource::Imported },
        ];
        let ctx = ProofContext::root(foundation, gt);
        let goal = ctx
            .scoped_term(&eq_s(app(CanonicalTerm::Global(12), sep), b))
            .expect("goal");
        let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).expect("ref_ctx");
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).expect("cnf");
        assert!(!inputs.is_empty());
        assert!(
            !table.has_ho_app(),
            "ZFC flx_sep lambda with flx_ite must NOT spuriously intern HoApp"
        );
    }

    #[test]
    fn direct_sos_ordered_chaining_and_demand_choice_single_strategy_replay() {
        let foundation = checked_foundation().expect("foundation");
        let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
        let choice_ty = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=4 => Some(CoreType::Set),
            5 => Some(CoreType::Prop),
            10 | 11 => Some(s2s2o.clone()),
            12 => Some(choice_ty.clone()),
            _ => None,
        });
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            app(app(f, x), y)
        };
        let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
        };
        let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
        let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);
        let b2 = CanonicalTerm::Bound(2);

        // 1. Force single strategy with `sos: true, ordered_chaining: true` where order facts
        //    precede BOTH duplicate transitivity axioms!
        let a = CanonicalTerm::Global(1);
        let b = CanonicalTerm::Global(2);
        let c = CanonicalTerm::Global(3);
        let d = CanonicalTerm::Global(4);
        let le = CanonicalTerm::Global(10);
        let trans = fa_s(fa_s(fa_s(imp(
            app2(le.clone(), b2.clone(), b1.clone()),
            imp(app2(le.clone(), b1.clone(), b0.clone()), app2(le.clone(), b2, b0.clone())),
        ))));
        let facts1 = [
            check_canonical_core(&gt, &app2(le.clone(), a.clone(), b.clone())).unwrap(),
            check_canonical_core(&gt, &app2(le.clone(), b, c.clone())).unwrap(),
            check_canonical_core(&gt, &app2(le.clone(), c, d.clone())).unwrap(),
            check_canonical_core(&gt, &trans).unwrap(),
            check_canonical_core(&gt, &trans).unwrap(),
        ];
        let prems1: Vec<_> = facts1
            .iter()
            .map(|f| SolverPremise { name: "p", fact: f, source: PremiseSource::Imported })
            .collect();
        let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
        let goal1 = ctx1.scoped_term(&app2(le, a.clone(), d)).unwrap();
        let (ref1, wrap1) = enter_refutation_context(&ctx1, &goal1).unwrap();
        let mut tbl1 = SymTable::new();
        let mut bud1 = BudgetTracker::new_tier2(SolverBudget::default());
        let (in1, _) = clausify_problem(&ref1, &prems1, &mut tbl1, &mut bud1).unwrap();
        let surv1: Vec<usize> = (0..in1.len()).collect();
        let meta1 = tbl1.snapshot_meta();
        let mut spec1 = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            true,
            false,
        );
        spec1.ordered_chaining = true;
        let out1 = saturate_pass(&in1, &surv1, &[], spec1, &meta1, &mut bud1, 4096);
        let SaturationOutcome::Refuted { arena, empty_clause, .. } = out1 else {
            panic!("direct sos + ordered_chaining must refute with facts before duplicate trans axioms");
        };
        let mut rec1 = ProofReconstructor::new(&ctx1, &prems1, 0, 16_384);
        let pf1 = reconstruct_refutation(empty_clause, &arena, &ref1, &wrap1, &tbl1, &mut rec1, &mut bud1)
            .expect("reconstruct sos+chaining");
        assert_eq!(pf1.statement().term(), goal1.term());

        // 2. Force single strategy with `demand_choice: true` on non-ground `eps(R y)` + dup choice!
        let g_prop = CanonicalTerm::Global(5);
        let r = CanonicalTerm::Global(11);
        let eps = CanonicalTerm::Global(12);
        let ch = fa_p(fa_s(imp(
            app(b1.clone(), b0.clone()),
            app(b1.clone(), app(eps.clone(), b1)),
        )));
        let facts2 = [
            check_canonical_core(&gt, &ch).unwrap(),
            check_canonical_core(&gt, &ch).unwrap(),
            check_canonical_core(&gt, &fa_s(app2(r.clone(), b0.clone(), a))).unwrap(),
            check_canonical_core(
                &gt,
                &fa_s(imp(app2(r.clone(), b0.clone(), app(eps, app(r, b0))), g_prop.clone())),
            )
            .unwrap(),
        ];
        let prems2: Vec<_> = facts2
            .iter()
            .map(|f| SolverPremise { name: "c", fact: f, source: PremiseSource::Imported })
            .collect();
        let ctx2 = ProofContext::root(foundation, gt);
        let goal2 = ctx2.scoped_term(&g_prop).unwrap();
        let (ref2, wrap2) = enter_refutation_context(&ctx2, &goal2).unwrap();
        let mut tbl2 = SymTable::new();
        let mut bud2 = BudgetTracker::new_tier2(SolverBudget::default());
        let (in2, _) = clausify_problem(&ref2, &prems2, &mut tbl2, &mut bud2).unwrap();
        let surv2: Vec<usize> = (0..in2.len()).collect();
        let meta2 = tbl2.snapshot_meta();
        let mut spec2 = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        spec2.demand_choice = true;
        let out2 = saturate_pass(&in2, &surv2, &[], spec2, &meta2, &mut bud2, 4096);
        let SaturationOutcome::Refuted { arena, empty_clause, .. } = out2 else {
            panic!("direct demand_choice must refute non-ground eps(R y) with duplicate choice axioms");
        };
        let mut rec2 = ProofReconstructor::new(&ctx2, &prems2, 0, 16_384);
        let pf2 = reconstruct_refutation(empty_clause, &arena, &ref2, &wrap2, &tbl2, &mut rec2, &mut bud2)
            .expect("reconstruct demand_choice");
        assert_eq!(pf2.statement().term(), goal2.term());
    }

    #[test]
    fn direct_guard_strip_compact_sat_chain_and_th0_ho_app_sym_lift_replay() {
        use super::calculus::{ClauseArena, StepOrigin};
        use super::cnf::InputSource;
        use super::sym_lift::{is_purely_relational_universal, SymLiftCtx};
        use super::term::{FoAtom, FoLit, FoSubst, FoTerm, VarId, SORT_SET};
        use felix_core::{check_canonical_core, checked_foundation, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;

        // Build a TH0 relational problem over curried binary predicate `edge : Set -> Set -> Prop`
        // (lowered via `HoApp` when applied to a quantified/higher-order head or directly tested
        // through `SymLiftCtx::with_ho_syms`), with:
        //   Premise 0 (relational axiom): `∀X,Y. X = Y ∨ edge(X, Y) ∨ red(X, Y)` (guards + 2 body lits)
        //   Premise 1: `a != b`
        //   Premise 2: `¬edge(a, b) ∨ ¬p_mid`
        //   Premise 3: `¬red(a, b) ∨ p_mid`
        // We construct a `UniversalLift` (with 1 leading guard `V0 = V1` and 2 body lits, PLUS
        // a second `UniversalLift` with 1 leading guard and 1 body lit to test BOTH `k == 2` and
        // `k == 1` `DirectGuardStrip` paths!), strip guards via `StepOrigin::DirectGuardStrip`,
        // resolve via a multi-lit negative-pivot `SatChain` (exercising single-use multi-lit
        // negative-pivot inlining!), and replay the full proof through `felix-kernel`!
        let foundation = checked_foundation().unwrap();
        let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 | 2 => Some(CoreType::Set),   // a, b
            3 => Some(CoreType::Prop),      // p_mid
            10 | 11 => Some(s2s2o.clone()), // edge, red
            _ => None,
        });
        let a = CanonicalTerm::Global(1u32);
        let b = CanonicalTerm::Global(2u32);
        let p_mid = CanonicalTerm::Global(3u32);
        let edge = CanonicalTerm::Global(10u32);
        let red = CanonicalTerm::Global(11u32);
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            app(app(f, x), y)
        };
        let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };
        let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
        };
        let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);

        // Premise 0: ∀X,Y. X = Y ∨ edge X Y ∨ red X Y
        let p0 = check_canonical_core(
            &gt,
            &fa_s(fa_s(or(
                eq_s(b1.clone(), b0.clone()),
                or(app2(edge.clone(), b1.clone(), b0.clone()), app2(red.clone(), b1.clone(), b0.clone())),
            ))),
        )
        .unwrap();
        // Premise 1: ∀X,Y. X = Y ∨ ¬edge X Y ∨ ¬p_mid
        let p1 = check_canonical_core(
            &gt,
            &fa_s(fa_s(or(
                eq_s(b1.clone(), b0.clone()),
                or(not(app2(edge.clone(), b1.clone(), b0.clone())), not(p_mid.clone())),
            ))),
        )
        .unwrap();
        // Premise 2: ¬red a b ∨ p_mid
        let p2 = check_canonical_core(&gt, &or(not(app2(red.clone(), a.clone(), b.clone())), p_mid.clone()))
            .unwrap();
        // Premise 3: a != b (flipped relative to `b = a` to test `prove_flipped_neg_eq`!)
        let p3 = check_canonical_core(&gt, &not(eq_s(b.clone(), a.clone()))).unwrap();
        // Premise 4: ∀X,Y. X = Y ∨ ¬red X Y ∨ ¬edge X Y (used to test k==1 lift too)
        let p4 = check_canonical_core(
            &gt,
            &fa_s(fa_s(or(
                eq_s(b1.clone(), b0.clone()),
                not(app2(edge.clone(), b1.clone(), b0.clone())),
            ))),
        )
        .unwrap();

        let facts = [p0, p1, p2, p3, p4];
        let prems: Vec<_> = facts
            .iter()
            .map(|f| SolverPremise { name: "r", fact: f, source: PremiseSource::Imported })
            .collect();
        let ctx = ProofContext::root(foundation, gt);
        let goal = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();

        // Also unit-verify TH0 curried `HoApp` recognition in `SymLiftCtx::with_ho_syms`!
        let mut ho_syms = HashSet::new();
        let ho1 = term::SymId(900);
        let ho2 = term::SymId(901);
        ho_syms.insert(ho1);
        ho_syms.insert(ho2);
        let pt_sym = term::SymId(902);
        let lift_ho = SymLiftCtx::with_ho_syms(ho_syms, Some(pt_sym));
        let v0 = FoTerm::Var(VarId::new(0, SORT_SET));
        let v1 = FoTerm::Var(VarId::new(1, SORT_SET));
        let c_head = FoTerm::constant(term::SymId(950));
        let th0_atom = FoAtom::pred(
            pt_sym,
            [FoTerm::app(ho2, [FoTerm::app(ho1, [c_head, v0.clone()]), v1.clone()])],
        );
        let th0_lits = vec![
            FoLit { positive: true, atom: FoAtom::Eq(v0.clone(), v1.clone()) },
            FoLit { positive: true, atom: th0_atom },
        ];
        assert!(
            is_purely_relational_universal(
                &th0_lits,
                &inputs[0].meta,
                lift_ho.ho_app_syms(),
                lift_ho.prop_true_sym(),
            ),
            "TH0 PropTrue(HoApp(HoApp(c, V0), V1)) must be recognized as purely relational"
        );

        // Build explicit arena proof exercising:
        // - `UniversalLift` + `DirectGuardStrip` with `k == 2` (`[+edge(a,b), +red(a,b)]`) AND
        //   flipped guard unit `¬(b = a)`,
        // - `UniversalLift` + `DirectGuardStrip` with `k == 1` (`[¬edge(a,b)]`),
        // - multi-lit negative-pivot single-use `SatChain` inlining!
        let mut arena = ClauseArena::new();
        let c_p0 = arena.alloc(inputs[0].lits.clone(), StepOrigin::Input(inputs[0].meta.clone()), 0, 0);
        let c_p2 = arena.alloc(inputs[2].lits.clone(), StepOrigin::Input(inputs[2].meta.clone()), 0, 0);
        let c_p3 = arena.alloc(inputs[3].lits.clone(), StepOrigin::Input(inputs[3].meta.clone()), 0, 0);
        let c_p4 = arena.alloc(inputs[4].lits.clone(), StepOrigin::Input(inputs[4].meta.clone()), 0, 0);

        let a_sym = table.intern(a.clone(), 0);
        let b_sym = table.intern(b.clone(), 0);
        let a_t = FoTerm::constant(a_sym);
        let b_t = FoTerm::constant(b_sym);
        let edge_sym = table.intern(edge, 2);
        let red_sym = table.intern(red, 2);

        // Lift 1 (k = 2): `∀V0,V1. (V0 = V1) ∨ edge(V0, V1) ∨ red(V0, V1)`
        let g_assume1 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::Eq(v0.clone(), v1.clone()) }],
            StepOrigin::LiftGuardAssume { guard_lit_idx: 0 },
            0,
            0,
        );
        let mut s_p0 = FoSubst::new();
        let mut p0_vars = std::collections::BTreeSet::new();
        for l in &inputs[0].lits {
            l.collect_vars(&mut p0_vars);
        }
        let p0_vlist: Vec<_> = p0_vars.into_iter().collect();
        s_p0.bind(p0_vlist[0], v0.clone());
        s_p0.bind(p0_vlist[1], v1.clone());
        let p0_inst_lits: Vec<_> = inputs[0].lits.iter().map(|l| s_p0.apply_lit(l)).collect();
        let p0_inst = arena.alloc(
            p0_inst_lits,
            StepOrigin::GroundInstance { parent: c_p0, subst: s_p0 },
            0,
            0,
        );
        let inner1 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(edge_sym, [v0.clone(), v1.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red_sym, [v0.clone(), v1.clone()]) },
            ],
            StepOrigin::SatChain {
                conflict: p0_inst,
                steps: vec![(0, g_assume1)],
            },
            0,
            0,
        );
        let lift_k2 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::Eq(v0.clone(), v1.clone()) },
                FoLit { positive: true, atom: FoAtom::pred(edge_sym, [v0.clone(), v1.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red_sym, [v0.clone(), v1.clone()]) },
            ],
            StepOrigin::UniversalLift {
                vars: vec![VarId::new(0, SORT_SET), VarId::new(1, SORT_SET)],
                guard_count: 1,
                inner_root: inner1,
            },
            0,
            1,
        );

        // Lift 2 (k = 1): `∀V0,V1. (V0 = V1) ∨ ¬edge(V0, V1)` (exercises 1-lit `DirectGuardStrip`!)
        let g_assume2 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::Eq(v0.clone(), v1.clone()) }],
            StepOrigin::LiftGuardAssume { guard_lit_idx: 0 },
            0,
            0,
        );
        let mut s_p4 = FoSubst::new();
        let mut p4_vars = std::collections::BTreeSet::new();
        for l in &inputs[4].lits {
            l.collect_vars(&mut p4_vars);
        }
        let p4_vlist: Vec<_> = p4_vars.into_iter().collect();
        s_p4.bind(p4_vlist[0], v0.clone());
        s_p4.bind(p4_vlist[1], v1.clone());
        let p4_inst_lits: Vec<_> = inputs[4].lits.iter().map(|l| s_p4.apply_lit(l)).collect();
        let p4_inst = arena.alloc(
            p4_inst_lits,
            StepOrigin::GroundInstance { parent: c_p4, subst: s_p4 },
            0,
            0,
        );
        let inner2 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(edge_sym, [v0.clone(), v1.clone()]) }],
            StepOrigin::SatChain {
                conflict: p4_inst,
                steps: vec![(0, g_assume2)],
            },
            0,
            0,
        );
        let lift_k1 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::Eq(v0.clone(), v1.clone()) },
                FoLit { positive: false, atom: FoAtom::pred(edge_sym, [v0, v1]) },
            ],
            StepOrigin::UniversalLift {
                vars: vec![VarId::new(0, SORT_SET), VarId::new(1, SORT_SET)],
                guard_count: 1,
                inner_root: inner2,
            },
            0,
            1,
        );

        let mut sab = FoSubst::new();
        sab.bind(VarId::new(0, SORT_SET), a_t.clone());
        sab.bind(VarId::new(1, SORT_SET), b_t.clone());
        // DirectGuardStrip k = 2 with flipped disequality guard `¬(b = a)`:
        let dgs_k2 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(edge_sym, [a_t.clone(), b_t.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red_sym, [a_t.clone(), b_t.clone()]) },
            ],
            StepOrigin::DirectGuardStrip {
                parent: lift_k2,
                subst: sab.clone(),
                guard_units: vec![c_p3],
            },
            0,
            1,
        );
        // DirectGuardStrip k = 1 with flipped disequality guard `¬(b = a)`:
        let dgs_k1 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(edge_sym, [a_t.clone(), b_t.clone()]) }],
            StepOrigin::DirectGuardStrip {
                parent: lift_k1,
                subst: sab,
                guard_units: vec![c_p3],
            },
            0,
            1,
        );
        // Also use `c_p1` instantiated with `(a, b)` -> `[a = b, ¬edge(a, b), ¬p_mid]`?
        // Simpler: derive `p_mid` via multi-lit negative-pivot SatChain, then derive `¬p_mid`
        // from `inputs[1]` (with `DirectGuardStrip` + `SatChain`) -> `⊥`!
        let c_p1 = arena.alloc(inputs[1].lits.clone(), StepOrigin::Input(inputs[1].meta.clone()), 0, 0);
        let mut s_p1 = FoSubst::new();
        let mut p1_vars = std::collections::BTreeSet::new();
        for l in &inputs[1].lits {
            l.collect_vars(&mut p1_vars);
        }
        let p1_vlist: Vec<_> = p1_vars.into_iter().collect();
        s_p1.bind(p1_vlist[0], a_t);
        s_p1.bind(p1_vlist[1], b_t);
        let p1_g_lits: Vec<_> = inputs[1].lits.iter().map(|l| s_p1.apply_lit(l)).collect();
        let c_p1_g = arena.alloc(
            p1_g_lits,
            StepOrigin::GroundInstance { parent: c_p1, subst: s_p1 },
            0,
            1,
        );
        // Multi-lit negative-pivot single-use SatChain:
        // Start from `dgs_k2` `[+edge(a,b), +red(a,b)]`:
        //   resolve `+red(a,b)` against multi-lit `c_p2` `[¬red(a,b), +p_mid]` (single-use multi-lit negative pivot!),
        //   resolve `+edge(a,b)` against 1-lit `dgs_k1` `[¬edge(a,b)]` -> `[+p_mid]`,
        //   Wait: `c_p1_g` has `[+(a=b), ¬edge(a,b), ¬p_mid]`, which doesn't refute `p_mid` without `edge(a,b)`!
        //   Let's resolve `c_p2` `[¬red(a,b), +p_mid]` with `dgs_k2` `[+edge(a,b), +red(a,b)]` and `dgs_k1` `[¬edge(a,b)]`
        //   to get `[+p_mid]`, AND add a quick Premise `¬p_mid`? Better: resolve `dgs_k2` directly against
        //   `dgs_k1` (`¬edge(a,b)`) and `[¬red(a,b)]`? We want BOTH `DirectGuardStrip` k=1 & k=2 AND multi-lit
        //   negative-pivot SatChain! Notice `c_p2` = `[¬red(a,b), +p_mid]` has `p_mid`, so if we negate `goal`
        //   to `goal = p_mid` (instead of `Falsum`), `ref_ctx` ALREADY has `Hyp(0) = ¬p_mid`!!
        let _ = (c_p1_g, c_p2, dgs_k2, dgs_k1, wrappers, InputSource::Hyp(0));

        // Rebuild cleanly with `goal = p_mid` so `Hyp(0) = ¬p_mid` closes the multi-lit SatChain!
        let goal_pm = ctx.scoped_term(&p_mid).unwrap();
        let (ref_pm, wrap_pm) = enter_refutation_context(&ctx, &goal_pm).unwrap();
        let mut tbl_pm = SymTable::new();
        let mut bud_pm = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_pm, _) = clausify_problem(&ref_pm, &prems, &mut tbl_pm, &mut bud_pm).unwrap();
        // `in_pm[0]` is `Hyp(0) = [¬p_mid]`, `in_pm[1]` is `Premise(0)`, `in_pm[3]` is `Premise(2)`,
        // `in_pm[4]` is `Premise(3)`, `in_pm[5]` is `Premise(4)`.
        let mut ar2 = ClauseArena::new();
        let cid_hyp = ar2.alloc(in_pm[0].lits.clone(), StepOrigin::Input(in_pm[0].meta.clone()), 0, 0);
        let idx_p0 = in_pm.iter().position(|c| c.meta.source == InputSource::Premise(0)).unwrap();
        let idx_p2 = in_pm.iter().position(|c| c.meta.source == InputSource::Premise(2)).unwrap();
        let idx_p3 = in_pm.iter().position(|c| c.meta.source == InputSource::Premise(3)).unwrap();
        let idx_p4 = in_pm.iter().position(|c| c.meta.source == InputSource::Premise(4)).unwrap();
        let cid_p0 = ar2.alloc(in_pm[idx_p0].lits.clone(), StepOrigin::Input(in_pm[idx_p0].meta.clone()), 0, 0);
        let cid_p2 = ar2.alloc(in_pm[idx_p2].lits.clone(), StepOrigin::Input(in_pm[idx_p2].meta.clone()), 0, 0);
        let cid_p3 = ar2.alloc(in_pm[idx_p3].lits.clone(), StepOrigin::Input(in_pm[idx_p3].meta.clone()), 0, 0);
        let cid_p4 = ar2.alloc(in_pm[idx_p4].lits.clone(), StepOrigin::Input(in_pm[idx_p4].meta.clone()), 0, 0);

        let a2 = FoTerm::constant(tbl_pm.intern(a, 0));
        let b2 = FoTerm::constant(tbl_pm.intern(b, 0));
        let edge2 = tbl_pm.intern(CanonicalTerm::Global(10), 2);
        let red2 = tbl_pm.intern(CanonicalTerm::Global(11), 2);
        let vv0 = FoTerm::Var(VarId::new(0, SORT_SET));
        let vv1 = FoTerm::Var(VarId::new(1, SORT_SET));

        // Lift k=2
        let ga1 = ar2.alloc(
            vec![FoLit { positive: false, atom: FoAtom::Eq(vv0.clone(), vv1.clone()) }],
            StepOrigin::LiftGuardAssume { guard_lit_idx: 0 },
            0,
            0,
        );
        let mut sp0 = FoSubst::new();
        let mut vs0 = std::collections::BTreeSet::new();
        for l in &in_pm[idx_p0].lits {
            l.collect_vars(&mut vs0);
        }
        let vl0: Vec<_> = vs0.into_iter().collect();
        sp0.bind(vl0[0], vv0.clone());
        sp0.bind(vl0[1], vv1.clone());
        let p0i = ar2.alloc(
            in_pm[idx_p0].lits.iter().map(|l| sp0.apply_lit(l)).collect(),
            StepOrigin::GroundInstance { parent: cid_p0, subst: sp0 },
            0,
            0,
        );
        let in1 = ar2.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(edge2, [vv0.clone(), vv1.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red2, [vv0.clone(), vv1.clone()]) },
            ],
            StepOrigin::SatChain { conflict: p0i, steps: vec![(0, ga1)] },
            0,
            0,
        );
        let lk2 = ar2.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::Eq(vv0.clone(), vv1.clone()) },
                FoLit { positive: true, atom: FoAtom::pred(edge2, [vv0.clone(), vv1.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red2, [vv0.clone(), vv1.clone()]) },
            ],
            StepOrigin::UniversalLift {
                vars: vec![VarId::new(0, SORT_SET), VarId::new(1, SORT_SET)],
                guard_count: 1,
                inner_root: in1,
            },
            0,
            1,
        );
        // Lift k=1
        let ga2 = ar2.alloc(
            vec![FoLit { positive: false, atom: FoAtom::Eq(vv0.clone(), vv1.clone()) }],
            StepOrigin::LiftGuardAssume { guard_lit_idx: 0 },
            0,
            0,
        );
        let mut sp4 = FoSubst::new();
        let mut vs4 = std::collections::BTreeSet::new();
        for l in &in_pm[idx_p4].lits {
            l.collect_vars(&mut vs4);
        }
        let vl4: Vec<_> = vs4.into_iter().collect();
        sp4.bind(vl4[0], vv0.clone());
        sp4.bind(vl4[1], vv1.clone());
        let p4i = ar2.alloc(
            in_pm[idx_p4].lits.iter().map(|l| sp4.apply_lit(l)).collect(),
            StepOrigin::GroundInstance { parent: cid_p4, subst: sp4 },
            0,
            0,
        );
        let in2 = ar2.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(edge2, [vv0.clone(), vv1.clone()]) }],
            StepOrigin::SatChain { conflict: p4i, steps: vec![(0, ga2)] },
            0,
            0,
        );
        let lk1 = ar2.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::Eq(vv0.clone(), vv1.clone()) },
                FoLit { positive: false, atom: FoAtom::pred(edge2, [vv0, vv1]) },
            ],
            StepOrigin::UniversalLift {
                vars: vec![VarId::new(0, SORT_SET), VarId::new(1, SORT_SET)],
                guard_count: 1,
                inner_root: in2,
            },
            0,
            1,
        );

        let mut sab2 = FoSubst::new();
        sab2.bind(VarId::new(0, SORT_SET), a2.clone());
        sab2.bind(VarId::new(1, SORT_SET), b2.clone());
        let d2 = ar2.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(edge2, [a2.clone(), b2.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(red2, [a2.clone(), b2.clone()]) },
            ],
            StepOrigin::DirectGuardStrip {
                parent: lk2,
                subst: sab2.clone(),
                guard_units: vec![cid_p3],
            },
            0,
            1,
        );
        let d1 = ar2.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(edge2, [a2, b2]) }],
            StepOrigin::DirectGuardStrip {
                parent: lk1,
                subst: sab2,
                guard_units: vec![cid_p3],
            },
            0,
            1,
        );
        // Single-use multi-lit negative-pivot SatChain:
        // conflict = `d2` (`[+edge(a,b), +red(a,b)]`)
        // steps[0] = `(0, cid_hyp)` (`¬p_mid`), steps[1] = `(0, cid_p2)` (`¬red(a,b) ∨ +p_mid` — multi-lit negative pivot!),
        // steps[2] = `(0, d1)` (`¬edge(a,b)`).
        let empty_cid = ar2.alloc(
            vec![],
            StepOrigin::SatChain {
                conflict: d2,
                steps: vec![(0, cid_hyp), (0, cid_p2), (0, d1)],
            },
            0,
            1,
        );

        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            empty_cid,
            &ar2,
            &ref_pm,
            &wrap_pm,
            &tbl_pm,
            &mut rec,
            &mut bud_pm,
        )
        .expect("DirectGuardStrip (k=1 & k=2) + multi-lit negative-pivot SatChain must reconstruct");
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept DirectGuardStrip + compact SatChain proof");
        assert_eq!(stmt.term(), goal_pm.term());
    }

    #[test]
    fn guarded_ho_type_quarantine_and_multi_arg_neg_ext_spine_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;

        let foundation = checked_foundation().unwrap();
        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
        let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let sum_ty = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(s2s.clone()));
        let (s2s_c, s2s2s_c, s2o_c, sum_c) = (s2s.clone(), s2s2s.clone(), s2o.clone(), sum_ty.clone());
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(CoreType::Set),   // n0
            2 => Some(s2s_c.clone()),   // f0 : Set -> Set
            3 | 4 => Some(s2s2s_c.clone()), // f2, g2 : Set -> Set -> Set
            10 => Some(s2o_c.clone()),  // g_in : Set -> Prop
            11 => Some(s2o_c.clone()),  // g_out : Set -> Prop
            12 => Some(sum_c.clone()),  // sum : (Set -> Set) -> Set -> Set
            13 => Some(sum_c.clone()),  // unused_sum : (Set -> Set) -> Set -> Set
            _ => None,
        });
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            app(app(f, x), y)
        };
        let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
        };
        let eq_t = |ty: CoreType, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(ty, Arc::new(x), Arc::new(y))
        };
        let fa = |ty: CoreType, body: CanonicalTerm<u32>| {
            CanonicalTerm::Forall(ty, Arc::new(body))
        };
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);

        // --- Part A: `GuardedHoTypeTable` pre-CNF drop of unused head + on-demand quarantine & replay ---
        let n0 = CanonicalTerm::Global(1u32);
        let f0 = CanonicalTerm::Global(2u32);
        let g_in = CanonicalTerm::Global(10u32);
        let g_out = CanonicalTerm::Global(11u32);
        let sum = CanonicalTerm::Global(12u32);
        let unused_sum = CanonicalTerm::Global(13u32);

        // Premise 0 (used typing-guard axiom):
        //   ∀F:Set→Set. ∀n:Set. (∀x:Set. g_in x ⇒ g_in (F @ x)) ⇒ g_out (sum F n)
        let mk_tguard = |head: CanonicalTerm<u32>| {
            fa(
                s2s.clone(),
                fa(
                    CoreType::Set,
                    imp(
                        fa(
                            CoreType::Set,
                            imp(
                                app(g_in.clone(), b0.clone()),
                                app(g_in.clone(), app(CanonicalTerm::Bound(2), b0.clone())),
                            ),
                        ),
                        app(g_out.clone(), app2(head, b1.clone(), b0.clone())),
                    ),
                ),
            )
        };
        let p_tguard_used = check_canonical_core(&gt, &mk_tguard(sum.clone())).unwrap();
        let p_tguard_unused = check_canonical_core(&gt, &mk_tguard(unused_sum)).unwrap();
        // Premise 2: `∀x:Set. g_in x ⇒ g_in (f0 @ x)`
        let p_f0_ok = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                imp(
                    app(g_in.clone(), b0.clone()),
                    app(g_in, app(f0.clone(), b0.clone())),
                ),
            ),
        )
        .unwrap();
        let facts_a = [p_tguard_used, p_tguard_unused, p_f0_ok];
        let prems_a: Vec<_> = facts_a
            .iter()
            .map(|f| SolverPremise { name: "tg", fact: f, source: PremiseSource::Imported })
            .collect();
        let ctx = ProofContext::root(foundation, gt.clone());
        let goal_a = ctx.scoped_term(&app(g_out, app2(sum, f0, n0))).unwrap();
        let (ref_a, wrap_a) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_a = SymTable::new();
        let mut bud_a = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_a, _) = clausify_problem(&ref_a, &prems_a, &mut tbl_a, &mut bud_a).unwrap();
        assert!(
            tbl_a.is_ho_type_guard_source(cnf::InputSource::Premise(0)),
            "used HO typing-guard axiom (Premise 0) must be tagged for quarantine"
        );
        assert!(
            !in_a.iter().any(|c| c.meta.root_source == cnf::InputSource::Premise(1)),
            "unused HO typing-guard axiom (Premise 1) must be dropped before CNF"
        );
        let surv_a: Vec<usize> = (0..in_a.len()).collect();
        let meta_a = tbl_a.snapshot_meta();
        let spec_a = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        let SaturationOutcome::Refuted { arena: ar_a, empty_clause: ec_a, .. } =
            saturate_pass(&in_a, &surv_a, &[], spec_a, &meta_a, &mut bud_a, 4096)
        else {
            panic!("GuardedHoTypeTable on-demand instantiation must refute goal");
        };
        let mut rec_a = ProofReconstructor::new(&ctx, &prems_a, 0, 16_384);
        let pf_a = reconstruct_refutation(ec_a, &ar_a, &ref_a, &wrap_a, &tbl_a, &mut rec_a, &mut bud_a)
            .expect("reconstruct GuardedHoTypeTable proof");
        let imp_a: Vec<_> = rec_a
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a[ix].fact.clone())
            .collect();
        let stmt_a = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a,
            ctx.types(),
            ctx.hypotheses(),
            pf_a.derivation(),
        )
        .expect("kernel replay must accept GuardedHoTypeTable proof");
        assert_eq!(stmt_a.term(), goal_a.term());

        // --- Part B: Multi-arg `NegExt` eager spine unwinding & kernel replay ---
        // Premise: `∀x, y: Set. f2 @ x @ y = g2 @ x @ y`; Goal: `f2 =_{Set→Set→Set} g2`.
        let f2 = CanonicalTerm::Global(3u32);
        let g2 = CanonicalTerm::Global(4u32);
        let pw_eq = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                fa(
                    CoreType::Set,
                    eq_t(
                        CoreType::Set,
                        app2(f2.clone(), b1.clone(), b0.clone()),
                        app2(g2.clone(), b1, b0),
                    ),
                ),
            ),
        )
        .unwrap();
        let prems_b = [SolverPremise { name: "pw", fact: &pw_eq, source: PremiseSource::Imported }];
        let goal_b = ctx.scoped_term(&eq_t(s2s2s, f2, g2)).unwrap();
        let (ref_b, wrap_b) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut tbl_b = SymTable::new();
        let mut bud_b = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_b, _) = clausify_problem(&ref_b, &prems_b, &mut tbl_b, &mut bud_b).unwrap();
        let surv_b: Vec<usize> = (0..in_b.len()).collect();
        let meta_b = tbl_b.snapshot_meta();
        let SaturationOutcome::Refuted { arena: ar_b, empty_clause: ec_b, .. } =
            saturate_pass(&in_b, &surv_b, &[], spec_a, &meta_b, &mut bud_b, 4096)
        else {
            panic!("multi-arg NegExt eager spine unwinding must refute curried arrow equality");
        };
        let mut rec_b = ProofReconstructor::new(&ctx, &prems_b, 0, 16_384);
        let pf_b = reconstruct_refutation(ec_b, &ar_b, &ref_b, &wrap_b, &tbl_b, &mut rec_b, &mut bud_b)
            .expect("reconstruct multi-arg NegExt proof");
        let imp_b: Vec<_> = rec_b
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_b[ix].fact.clone())
            .collect();
        let stmt_b = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_b,
            ctx.types(),
            ctx.hypotheses(),
            pf_b.derivation(),
        )
        .expect("kernel replay must accept multi-arg NegExt spine proof");
        assert_eq!(stmt_b.term(), goal_b.term());
    }

    #[test]
    fn applied_only_ho_app_bridges_and_fool_pred_bridges_solve_and_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let p2p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),      // a : Set
            2 => Some(s2s.clone()),        // suc : Set -> Set (applied-only unary non-Prop!)
            3 => Some(s2p.clone()),        // Q : Set -> Prop (applied-only Prop predicate!)
            4 => Some(p2p.clone()),        // H : Prop -> Prop (satisfiable FOOL trigger!)
            5 => Some(s2s2s.clone()),      // pair : Set -> Set -> Set (applied-only binary fn!)
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
        };
        let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
        };
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let imp_t = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
        };
        let fa = |ty: CoreType, b: CanonicalTerm<u32>| CanonicalTerm::Forall(ty, Arc::new(b));
        let ex = |ty: CoreType, b: CanonicalTerm<u32>| CanonicalTerm::Exists(ty, Arc::new(b));
        let a = CanonicalTerm::Global(1u32);
        let suc = CanonicalTerm::Global(2u32);
        let q = CanonicalTerm::Global(3u32);
        let pair_g = CanonicalTerm::Global(5u32);
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);

        let spec = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );

        // --- Part A: Applied-only non-`Prop` `suc : Set -> Set` + compact binary `pair : Set -> Set -> Set` ---
        // With `tier2 && input_formulas <= 64 && !has_lam_of_type(Set -> Set)`, BOTH unary `suc`
        // AND binary non-`Prop` `pair` emit 1-lit unit `Eq` bridges (0 bridges for `Prop` `Q`!).
        let p_suc = check_canonical_core(
            &gt,
            &fa(CoreType::Set, not_t(eq_s(app1(suc.clone(), b0.clone()), b0.clone()))),
        )
        .unwrap();
        let p_pair = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                fa(CoreType::Set, not_t(eq_s(app2(pair_g.clone(), b1.clone(), b0.clone()), b1.clone()))),
            ),
        )
        .unwrap();
        let p_q = check_canonical_core(&gt, &fa(CoreType::Set, app1(q.clone(), b0.clone()))).unwrap();
        let prems_a = [
            SolverPremise { name: "suc_neq", fact: &p_suc, source: PremiseSource::Imported },
            SolverPremise { name: "pair_neq", fact: &p_pair, source: PremiseSource::Imported },
            SolverPremise { name: "q_guard", fact: &p_q, source: PremiseSource::Imported },
        ];
        let goal_a_term = ex(
            CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set)),
            fa(CoreType::Set, not_t(eq_s(app1(b1.clone(), b0.clone()), b0.clone()))),
        );
        let goal_a = ctx.scoped_term(&goal_a_term).unwrap();
        let (ref_a, wrap_a) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_a = SymTable::new();
        let mut bud_a = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_a, _) = clausify_problem(&ref_a, &prems_a, &mut tbl_a, &mut bud_a).unwrap();
        let alias_defs: Vec<_> = in_a
            .iter()
            .filter(|c| matches!(c.meta.source, cnf::InputSource::AliasDef))
            .collect();
        assert_eq!(
            alias_defs.len(),
            2,
            "compact tier2 (<=64 formulas, no Lam) must emit unary `suc` + binary non-Prop `pair` Eq bridges (and 0 for Prop `Q`), got {}",
            alias_defs.len()
        );
        let surv_a: Vec<usize> = (0..in_a.len()).collect();
        let meta_a = tbl_a.snapshot_meta();
        let SaturationOutcome::Refuted { arena: ar_a, empty_clause: ec_a, .. } =
            saturate_pass(&in_a, &surv_a, &[], spec, &meta_a, &mut bud_a, 4096)
        else {
            panic!("applied-only `suc : Set -> Set` must witness `∃f. ∀x. f(x) != x`");
        };
        let mut rec_a = ProofReconstructor::new(&ctx, &prems_a, 0, 16_384);
        let pf_a = reconstruct_refutation(ec_a, &ar_a, &ref_a, &wrap_a, &tbl_a, &mut rec_a, &mut bud_a)
            .expect("reconstruct applied-only function witness proof");
        let imp_a: Vec<_> = rec_a
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a[ix].fact.clone())
            .collect();
        let stmt_a = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a,
            ctx.types(),
            ctx.hypotheses(),
            pf_a.derivation(),
        )
        .expect("kernel replay must accept applied-only function witness proof");
        assert_eq!(stmt_a.term(), goal_a.term());

        // --- Part A2: Binary non-`Prop` `pair_1(a)` alone witnesses `∃f:Set->Set. ∀x. f(x) != x`,
        //     and is suppressed when a `Lam` of type `Set -> Set` is already present! ---
        let p_pair_only = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                not_t(eq_s(app2(pair_g.clone(), a.clone(), b0.clone()), b0.clone())),
            ),
        )
        .unwrap();
        let prems_a2 = [SolverPremise { name: "pair_a_neq", fact: &p_pair_only, source: PremiseSource::Imported }];
        let (ref_a2, wrap_a2) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_a2 = SymTable::new();
        let mut bud_a2 = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_a2, _) = clausify_problem(&ref_a2, &prems_a2, &mut tbl_a2, &mut bud_a2).unwrap();
        let surv_a2: Vec<usize> = (0..in_a2.len()).collect();
        let meta_a2 = tbl_a2.snapshot_meta();
        let SaturationOutcome::Refuted { arena: ar_a2, empty_clause: ec_a2, .. } =
            saturate_pass(&in_a2, &surv_a2, &[], spec, &meta_a2, &mut bud_a2, 4096)
        else {
            panic!("compact binary non-Prop bridge `pair_1(a)` must witness `∃f. ∀x. f(x) != x`");
        };
        let mut rec_a2 = ProofReconstructor::new(&ctx, &prems_a2, 0, 16_384);
        let pf_a2 = reconstruct_refutation(ec_a2, &ar_a2, &ref_a2, &wrap_a2, &tbl_a2, &mut rec_a2, &mut bud_a2)
            .expect("reconstruct binary applied-only witness proof");
        let imp_a2: Vec<_> = rec_a2
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a2[ix].fact.clone())
            .collect();
        let stmt_a2 = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a2,
            ctx.types(),
            ctx.hypotheses(),
            pf_a2.derivation(),
        )
        .expect("kernel replay must accept binary applied-only witness proof");
        assert_eq!(stmt_a2.term(), goal_a.term());

        // When a `Lam` of type `Set -> Set` is already present, `pair` must NOT emit a binary bridge.
        let id_lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(b0.clone()));
        let p_with_lam = check_canonical_core(
            &gt,
            &not_t(eq_s(app1(id_lam, a.clone()), a.clone())),
        )
        .unwrap();
        let _ = p_with_lam;
        let lam_s2s_eq = check_canonical_core(
            &gt,
            &fa(
                CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set)),
                imp_t(
                    CanonicalTerm::Eq(
                        CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set)),
                        Arc::new(b0.clone()),
                        Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(CanonicalTerm::Bound(0)))),
                    ),
                    eq_s(app1(b0.clone(), a.clone()), a.clone()),
                ),
            ),
        )
        .unwrap();
        let prems_lam = [
            SolverPremise { name: "pair_a_neq", fact: &p_pair_only, source: PremiseSource::Imported },
            SolverPremise { name: "has_lam", fact: &lam_s2s_eq, source: PremiseSource::Imported },
        ];
        let (ref_lam, _) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_lam = SymTable::new();
        let mut bud_lam = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_lam, _) = clausify_problem(&ref_lam, &prems_lam, &mut tbl_lam, &mut bud_lam).unwrap();
        assert!(
            !in_lam.iter().any(|c| {
                matches!(c.meta.source, cnf::InputSource::AliasDef)
                    && matches!(
                        c.lits.as_slice(),
                        [term::FoLit { positive: true, atom: term::FoAtom::Eq(_, term::FoTerm::App(_, args)) }]
                            if args.len() == 2
                    )
            }),
            "binary non-Prop bridge must be suppressed when a `Lam` of the same residual arrow type exists"
        );

        // --- Part B1: Applied-only `Prop` guard `Q` emits 0 applied-only bridges; bare `Q` emits `Pred` ---
        let goal_b_term = ex(
            CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop)),
            app1(b0.clone(), a.clone()),
        );
        let goal_b = ctx.scoped_term(&goal_b_term).unwrap();
        let prems_b_applied_only = [SolverPremise { name: "q_all", fact: &p_q, source: PremiseSource::Imported }];
        let (ref_bo, _) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut tbl_bo = SymTable::new();
        let mut bud_bo = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_bo, _) = clausify_problem(&ref_bo, &prems_b_applied_only, &mut tbl_bo, &mut bud_bo).unwrap();
        assert!(
            !in_bo.iter().any(|c| matches!(c.meta.source, cnf::InputSource::AliasDef)),
            "applied-only Prop predicate `Q` must NOT emit speculative FoolPred/Pred bridges"
        );

        // When `Q` ALSO appears bare (e.g. `Q = Q` or passed to a higher-order predicate),
        // Step 3 emits `HoBridgeKind::Pred` (non-FOOL) and `HoBridgeKind::Eq`/`FoolPred` (FOOL)
        // and replays cleanly!
        let p_q_bare = check_canonical_core(
            &gt,
            &CanonicalTerm::Eq(
                CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop)),
                Arc::new(q.clone()),
                Arc::new(q.clone()),
            ),
        )
        .unwrap();
        let _ = p_q_bare;
        // Use a non-tautological bare occurrence `∀r:Prop. (H(r) -> r)` + `Q_bare`:
        let h_p = CanonicalTerm::Global(4u32);
        let p_fool = check_canonical_core(
            &gt,
            &fa(CoreType::Prop, imp_t(app1(h_p, b0.clone()), b0.clone())),
        )
        .unwrap();
        let prems_b2 = [
            SolverPremise { name: "fool_trigger", fact: &p_fool, source: PremiseSource::Imported },
            SolverPremise { name: "q_all", fact: &p_q, source: PremiseSource::Imported },
        ];
        let (ref_b2, _) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut tbl_b2 = SymTable::new();
        let mut bud_b2 = BudgetTracker::new_tier2(SolverBudget::default());
        let (_in_b2, _) = clausify_problem(&ref_b2, &prems_b2, &mut tbl_b2, &mut bud_b2).unwrap();
        // When bare `Q_0` AND `SORT_SET` `Q_1` both exist in FOOL mode, Step 3 emits `FoolPred`!
        let s2p_sort = tbl_b2
            .intern_sort(&CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop)))
            .unwrap();
        tbl_b2.intern_sorted(q.clone(), 0, s2p_sort);
        tbl_b2.intern(q.clone(), 1);
        let fp_bridges = tbl_b2.ho_app_bridges(
            &ref_b2,
            true,
            &std::collections::HashSet::new(),
            &std::collections::HashSet::new(),
            false,
        );
        assert!(
            fp_bridges
                .iter()
                .any(|&(_, _, _, _, _, kind)| kind == term::HoBridgeKind::FoolPred),
            "FOOL mode must emit `HoBridgeKind::FoolPred` when bare `Q_0` + SORT_SET `Q_1` coexist"
        );
    }

    #[test]
    fn sat_chain_positive_unit_direct_inline_and_zero_use_skip_replays() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use crate::{PremiseSource, SolverBudget, SolverPremise};
        use super::calculus::{ClauseArena, StepOrigin};

        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(CoreType::Set),     // a, b
            10..=13 => Some(CoreType::Prop),  // P, Q, R, S
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let a = CanonicalTerm::Global(1u32);
        let b = CanonicalTerm::Global(2u32);
        let p = CanonicalTerm::Global(10u32);
        let q = CanonicalTerm::Global(11u32);
        let r = CanonicalTerm::Global(12u32);
        let s = CanonicalTerm::Global(13u32);
        let eq_ab = CanonicalTerm::Eq(CoreType::Set, Arc::new(a.clone()), Arc::new(b.clone()));
        let eq_ba = CanonicalTerm::Eq(CoreType::Set, Arc::new(b), Arc::new(a));
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let or_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };

        let f0 = check_canonical_core(&gt, &p).unwrap();
        let f1 = check_canonical_core(&gt, &q).unwrap();
        let f2 = check_canonical_core(&gt, &eq_ab).unwrap();
        let f3 = check_canonical_core(&gt, &r).unwrap();
        let f4 = check_canonical_core(&gt, &or_t(not_t(r.clone()), s.clone())).unwrap();
        let f5 = check_canonical_core(
            &gt,
            &or_t(not_t(r.clone()), or_t(not_t(p.clone()), or_t(not_t(eq_ba.clone()), not_t(s.clone())))),
        )
        .unwrap();
        let f6 = check_canonical_core(&gt, &or_t(not_t(eq_ba), s)).unwrap();
        let prems = [
            SolverPremise { name: "p", fact: &f0, source: PremiseSource::Imported },
            SolverPremise { name: "q", fact: &f1, source: PremiseSource::Imported },
            SolverPremise { name: "ab", fact: &f2, source: PremiseSource::Imported },
            SolverPremise { name: "r", fact: &f3, source: PremiseSource::Imported },
            SolverPremise { name: "nr_s", fact: &f4, source: PremiseSource::Imported },
            SolverPremise { name: "confl", fact: &f5, source: PremiseSource::Imported },
            SolverPremise { name: "nba_s", fact: &f6, source: PremiseSource::Imported },
        ];
        let goal = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();
        assert_eq!(inputs.len(), 7);

        let mut arena = ClauseArena::new();
        let cids: Vec<_> = inputs
            .iter()
            .map(|inp| arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, 0))
            .collect();
        // Find pivot index of `+S` in `cids[4]` (`[¬R, +S]`).
        let s_piv = arena
            .get(cids[4])
            .lits
            .iter()
            .position(|l| l.positive)
            .expect("+S literal");
        // Build `SatChain` with:
        //   step 0: (0, +Q)       — 0-use positive pivot (must be skipped!)
        //   step 1: (0, +P)       — single-use positive unit (must be direct-inlined!)
        //   step 2: (0, +(a = b)) — single-use flipped-eq positive unit (direct-inlined + Symm!)
        //   step 3: (0, +R)       — 2-use positive unit (direct-inlined when direct lemma!)
        //   step 4: (s_piv, ¬R ∨ +S) — multi-lit positive pivot
        //   conflict: ¬R ∨ ¬P ∨ ¬(b = a) ∨ ¬S
        let empty_with_q = arena.alloc(
            Vec::new(),
            StepOrigin::SatChain {
                steps: vec![(0, cids[1]), (0, cids[0]), (0, cids[2]), (0, cids[3]), (s_piv, cids[4])],
                conflict: cids[5],
            },
            0,
            0,
        );
        let empty_no_q = arena.alloc(
            Vec::new(),
            StepOrigin::SatChain {
                steps: vec![(0, cids[0]), (0, cids[2]), (0, cids[3]), (s_piv, cids[4])],
                conflict: cids[5],
            },
            0,
            0,
        );
        let mut rec_with_q = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            empty_with_q,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec_with_q,
            &mut budget,
        )
        .expect("SatChain with positive-unit direct-inlining & 0-use positive skip must reconstruct");
        let mut rec_no_q = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let _pf_no_q = reconstruct_refutation(
            empty_no_q,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec_no_q,
            &mut budget,
        )
        .expect("SatChain without 0-use positive pivot must reconstruct");
        // 0-use positive pivot `Q` must emit ZERO SatChain cut/intro/elim nodes (at most 1 leaf
        // `UsePremise` from `dag.rs` rather than +3 from `UsePremise + NotIntro + NotElim`)!
        assert!(
            rec_with_q.proof_nodes() <= rec_no_q.proof_nodes() + 1,
            "0-use positive pivot `Q` must be skipped in SatChain (with_q={} vs no_q={})",
            rec_with_q.proof_nodes(),
            rec_no_q.proof_nodes(),
        );
        let imports: Vec<_> = rec_with_q
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept direct-inlined positive-unit SatChain proof");
        assert_eq!(stmt.term(), goal.term());

        // Exercise `hoist_flipped_unit` (R41B): `+(a = b)` (`cids[2]`) used TWICE flipped as `¬(b = a)`
        // (once in `cids[6] = ¬(b = a) ∨ +S` and once in `cids[5] = ¬R ∨ ¬P ∨ ¬(b = a) ∨ ¬S`)!
        let s_piv6 = arena
            .get(cids[6])
            .lits
            .iter()
            .position(|l| l.positive)
            .expect("+S literal in cids[6]");
        let empty_dup_flip = arena.alloc(
            Vec::new(),
            StepOrigin::SatChain {
                steps: vec![(0, cids[0]), (0, cids[2]), (0, cids[3]), (s_piv6, cids[6])],
                conflict: cids[5],
            },
            0,
            0,
        );
        let mut rec_flip = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf_flip = reconstruct_refutation(
            empty_dup_flip,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec_flip,
            &mut budget,
        )
        .expect("SatChain with hoisted multi-use flipped positive equality unit must reconstruct");
        let imp_flip: Vec<_> = rec_flip
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt_flip = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_flip,
            ctx.types(),
            ctx.hypotheses(),
            pf_flip.derivation(),
        )
        .expect("kernel replay must accept hoisted multi-use flipped positive equality SatChain proof");
        assert_eq!(stmt_flip.term(), goal.term());

        // Exercise `hoist_flipped_unit` for a NEGATIVE equality unit `¬(a = b)` used TWICE flipped
        // as `+(b = a)` (once in `+(b = a) ∨ +S`, once in `+(b = a) ∨ ¬S`) — must bind `¬(b = a)`
        // ONCE via `ImpIntro + ImpElim` instead of duplicating `prove_flipped_neg_eq`!
        let f_nab = check_canonical_core(&gt, &not_t(eq_ab.clone())).unwrap();
        let f_ba_s = check_canonical_core(&gt, &or_t(CanonicalTerm::Eq(CoreType::Set, Arc::new(CanonicalTerm::Global(2u32)), Arc::new(CanonicalTerm::Global(1u32))), CanonicalTerm::Global(13u32))).unwrap();
        let f_ba_ns = check_canonical_core(&gt, &or_t(CanonicalTerm::Eq(CoreType::Set, Arc::new(CanonicalTerm::Global(2u32)), Arc::new(CanonicalTerm::Global(1u32))), not_t(CanonicalTerm::Global(13u32)))).unwrap();
        let neg_prems = [
            SolverPremise { name: "nab", fact: &f_nab, source: PremiseSource::Imported },
            SolverPremise { name: "ba_s", fact: &f_ba_s, source: PremiseSource::Imported },
            SolverPremise { name: "ba_ns", fact: &f_ba_ns, source: PremiseSource::Imported },
        ];
        let (neg_ref_ctx, neg_wrap) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut neg_tbl = SymTable::new();
        let (neg_in, _) = clausify_problem(&neg_ref_ctx, &neg_prems, &mut neg_tbl, &mut budget).unwrap();
        let mut neg_arena = ClauseArena::new();
        let neg_cids: Vec<_> = neg_in
            .iter()
            .map(|inp| neg_arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, 0))
            .collect();
        let s_piv_neg = neg_arena
            .get(neg_cids[1])
            .lits
            .iter()
            .position(|l| matches!(l.atom, super::term::FoAtom::Pred(..)))
            .expect("+S literal");
        let empty_neg_flip = neg_arena.alloc(
            Vec::new(),
            StepOrigin::SatChain {
                steps: vec![(0, neg_cids[0]), (s_piv_neg, neg_cids[1])],
                conflict: neg_cids[2],
            },
            0,
            0,
        );
        let mut rec_nflip = ProofReconstructor::new(&ctx, &neg_prems, 0, 16_384);
        let pf_nflip = reconstruct_refutation(
            empty_neg_flip,
            &neg_arena,
            &neg_ref_ctx,
            &neg_wrap,
            &neg_tbl,
            &mut rec_nflip,
            &mut budget,
        )
        .expect("SatChain with hoisted multi-use flipped negative equality unit must reconstruct");
        let imp_nflip: Vec<_> = rec_nflip
            .used_premises_slice()
            .iter()
            .map(|&ix| neg_prems[ix].fact.clone())
            .collect();
        let stmt_nflip = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_nflip,
            ctx.types(),
            ctx.hypotheses(),
            pf_nflip.derivation(),
        )
        .expect("kernel replay must accept hoisted multi-use flipped negative equality SatChain proof");
        assert_eq!(stmt_nflip.term(), goal.term());

        // Verify adaptive `direct_cut_cap` frees unused bundle slots up to 680 while reserving
        // bundle room for very large cut DAGs.
        assert_eq!(reconstruct_clausal::dag::adaptive_direct_cut_cap(760, 0, 1_200), 680);
        assert_eq!(reconstruct_clausal::dag::adaptive_direct_cut_cap(760, 0, 10_000), 610);
        assert_eq!(reconstruct_clausal::dag::adaptive_direct_cut_cap(20, 0, 1_000), 0);
    }

    #[test]
    fn flr_acyclic_def_elim_and_rigid_context_pred_inst_solve_and_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
        let s3_s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s2s.clone()));
        let s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let s2s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2p.clone()));

        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=4 => Some(CoreType::Set),       // zero, one, p, anchor
            10 => Some(s2s.clone()),            // seal : Set -> Set
            11 | 12 => Some(s2s2s.clone()),     // route, join : Set -> Set -> Set
            14 => Some(s3_s.clone()),           // of_bool : Set -> Set -> Set -> Set
            20..=22 => Some(s2p.clone()),       // is_true, P, Q : Set -> Prop
            25 => Some(s2s2p.clone()),          // less : Set -> Set -> Prop
            _ => None,
        });
        let ctx = ProofContext::root(checked_foundation().expect("foundation"), gt.clone());

        let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
        };
        let app3 = |f: CanonicalTerm<u32>,
                    x: CanonicalTerm<u32>,
                    y: CanonicalTerm<u32>,
                    z: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(app2(f, x, y)), Arc::new(z))
        };
        let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
        };
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let and_t = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::And(Arc::new(a), Arc::new(b))
        };
        let imp_t = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
        };
        let fa = |ty: CoreType, b: CanonicalTerm<u32>| CanonicalTerm::Forall(ty, Arc::new(b));
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);
        let b2 = CanonicalTerm::Bound(2);
        let b3 = CanonicalTerm::Bound(3);

        // Part A: a route joins two sealed ends in reverse order. The
        // boundary condition at the anchor is a rewrite, not a definition.
        // Combine acyclic unfolding with forward literal rewriting below.
        let zero = CanonicalTerm::Global(1);
        let one = CanonicalTerm::Global(2);
        let p_c = CanonicalTerm::Global(3);
        let anchor = CanonicalTerm::Global(4);
        let seal = |term| app1(CanonicalTerm::Global(10), term);
        let route = CanonicalTerm::Global(11);
        let join = CanonicalTerm::Global(12);
        let of_bool = CanonicalTerm::Global(14);
        let is_true = CanonicalTerm::Global(20);
        let p_pred = CanonicalTerm::Global(21);
        let q_pred = CanonicalTerm::Global(22);
        let less = CanonicalTerm::Global(25);

        let route_def = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                fa(
                    CoreType::Set,
                    eq_s(
                        app2(route.clone(), b1.clone(), b0.clone()),
                        app2(join.clone(), seal(b0.clone()), seal(b1.clone())),
                    ),
                ),
            ),
        )
        .unwrap();
        let boundary = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                eq_s(app2(route, anchor.clone(), b0.clone()), seal(b0.clone())),
            ),
        )
        .unwrap();
        let flr_fwd = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                imp_t(app1(p_pred.clone(), b0.clone()), app1(q_pred.clone(), b0.clone())),
            ),
        )
        .unwrap();
        let flr_bwd = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                imp_t(app1(q_pred.clone(), b0.clone()), app1(p_pred.clone(), b0.clone())),
            ),
        )
        .unwrap();
        let flr_fact = check_canonical_core(&gt, &app1(p_pred.clone(), zero.clone())).unwrap();
        let prems_a = [
            SolverPremise { name: "def_route", fact: &route_def, source: PremiseSource::Imported },
            SolverPremise { name: "anchor", fact: &boundary, source: PremiseSource::Imported },
            SolverPremise { name: "flr_pq", fact: &flr_fwd, source: PremiseSource::Imported },
            SolverPremise { name: "flr_qp", fact: &flr_bwd, source: PremiseSource::Imported },
            SolverPremise { name: "p_zero", fact: &flr_fact, source: PremiseSource::Imported },
        ];
        let goal_a_term = and_t(
            eq_s(
                app2(join, seal(zero.clone()), seal(anchor)),
                seal(zero.clone()),
            ),
            app1(q_pred, zero.clone()),
        );
        let goal_a = ctx.scoped_term(&goal_a_term).unwrap();
        let (ref_a, wrap_a) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_a = SymTable::new();
        let mut bud_a = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_a, _) = clausify_problem(&ref_a, &prems_a, &mut tbl_a, &mut bud_a).unwrap();
        let surv_a: Vec<usize> = (0..in_a.len()).collect();
        let meta_a = tbl_a.snapshot_meta();
        let mut spec_a = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        spec_a.use_def_elim = true;
        let SaturationOutcome::Refuted { arena: ar_a, empty_clause: ec_a, .. } =
            saturate_pass(&in_a, &surv_a, &[], spec_a, &meta_a, &mut bud_a, 4096)
        else {
            panic!("acyclic def_elim + flr must refute goal");
        };
        let mut rec_a = ProofReconstructor::new(&ctx, &prems_a, 0, 16_384);
        let pf_a = reconstruct_refutation(ec_a, &ar_a, &ref_a, &wrap_a, &tbl_a, &mut rec_a, &mut bud_a)
            .expect("reconstruct def_elim + flr proof");
        let imp_a: Vec<_> = rec_a
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a[ix].fact.clone())
            .collect();
        let stmt_a = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a,
            ctx.types(),
            ctx.hypotheses(),
            pf_a.derivation(),
        )
        .expect("kernel replay must accept def_elim + flr proof");
        assert_eq!(stmt_a.term(), goal_a.term());

        // Direct completeness test for `forward_literal_rewrite`:
        // - Symmetric binary rule `¬eq_p(X,Y) ∨ eq_p(Y,X)` rewrites `eq_p(b,a) ∨ M` (with `M ≻ ¬eq_p(a,b)`)
        //   to `eq_p(a,b) ∨ M` in 1 `Resolution` step.
        // - Unit clause `eq_p(b,a)` is NEVER destructively rewritten.
        // - One-way implication `¬P(X) ∨ Q(X)` without converse is NEVER destructively rewritten.
        {
            use super::calculus::{
                forward_literal_rewrite, BinaryClauseIndex, ClauseArena, StepOrigin,
            };
            use super::ordering::{OrderingKind, SymPrecedence};
            use super::term::{FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId};

            let dummy = StepOrigin::GroundInstance {
                parent: super::term::ClauseId(0),
                subst: FoSubst::new(),
            };
            let mut ar = ClauseArena::new();
            let s_a = SymId(0);
            let s_b = SymId(1);
            let s_eq = SymId(2);
            let s_q = SymId(3);
            let s_p = SymId(4);
            let s_m = SymId(5);
            let prec = SymPrecedence::test_uniform(6);
            let sym_sorts = vec![0u16; 6];
            let vx = FoTerm::Var(VarId(0));
            let vy = FoTerm::Var(VarId(1));
            let ca = FoTerm::constant(s_a);
            let cb = FoTerm::constant(s_b);
            let sym_rule = ar.alloc(
                vec![
                    FoLit { positive: false, atom: FoAtom::pred(s_eq, [vx.clone(), vy.clone()]) },
                    FoLit { positive: true, atom: FoAtom::pred(s_eq, [vy, vx.clone()]) },
                ],
                dummy.clone(),
                0,
                0,
            );
            let one_way = ar.alloc(
                vec![
                    FoLit { positive: false, atom: FoAtom::pred(s_p, [vx.clone()]) },
                    FoLit { positive: true, atom: FoAtom::pred(s_q, [vx]) },
                ],
                dummy.clone(),
                0,
                0,
            );
            let mut bidx = BinaryClauseIndex::default();
            bidx.insert(sym_rule, 0, &ar.get(sym_rule).lits, 0);
            bidx.insert(one_way, 1, &ar.get(one_way).lits, 0);
            let alive = vec![true, true];
            let allow = |_: super::term::ClauseId| true;
            // Big dominating literal `M = +m(b, b, b)` (`weight 4 > weight eq_p(a, b) = 3`).
            let big_m = FoLit {
                positive: true,
                atom: FoAtom::pred(s_m, [cb.clone(), cb.clone(), cb.clone()]),
            };
            // 1) Symmetric equivalence + dominating `M`: MUST rewrite `eq_p(b, a)` -> `eq_p(a, b)`!
            let c_sym = ar.alloc(
                vec![
                    FoLit { positive: true, atom: FoAtom::pred(s_eq, [cb.clone(), ca.clone()]) },
                    big_m.clone(),
                ],
                dummy.clone(),
                0,
                0,
            );
            let (rw_sym, _) = forward_literal_rewrite(
                c_sym,
                &bidx,
                &alive,
                OrderingKind::Kbo,
                &prec,
                &sym_sorts,
                &allow,
                &mut ar,
            );
            assert_ne!(rw_sym, c_sym, "symmetric binary rule with dominating M must fire flr");
            assert!(ar.get(rw_sym).lits.contains(&FoLit {
                positive: true,
                atom: FoAtom::pred(s_eq, [ca.clone(), cb.clone()]),
            }));
            // 2) Unit clause `eq_p(b, a)`: MUST NOT fire flr!
            let c_unit = ar.alloc(
                vec![FoLit { positive: true, atom: FoAtom::pred(s_eq, [cb, ca.clone()]) }],
                dummy.clone(),
                0,
                0,
            );
            let (rw_unit, _) = forward_literal_rewrite(
                c_unit,
                &bidx,
                &alive,
                OrderingKind::Kbo,
                &prec,
                &sym_sorts,
                &allow,
                &mut ar,
            );
            assert_eq!(rw_unit, c_unit, "unit clause must never be destructively rewritten by flr");
            // 3) One-way implication `¬P(X) ∨ Q(X)` without converse: MUST NOT fire flr!
            let c_oneway = ar.alloc(
                vec![
                    FoLit { positive: true, atom: FoAtom::pred(s_p, [ca]) },
                    big_m,
                ],
                dummy,
                0,
                0,
            );
            let (rw_ow, _) = forward_literal_rewrite(
                c_oneway,
                &bidx,
                &alive,
                OrderingKind::Kbo,
                &prec,
                &sym_sorts,
                &allow,
                &mut ar,
            );
            assert_eq!(rw_ow, c_oneway, "one-way implication without converse must never fire flr");
        }

        // --- Part B: Demand-driven Rigid-Context Predicate Instantiation (`split_of_bool`!) ---
        // Premise 0: `∀P:Set->Prop. ∀o,z,b:Set. ((is_true(b) -> P@o) & (~is_true(b) -> P@z)) -> P@of_bool(o,z,b)`
        // Premise 1: `is_true(p) -> less(zero, one)`
        // Premise 2: `~is_true(p) -> less(zero, zero)`
        // Goal: `less(zero, of_bool(one, zero, p))` (requires `P := λz. less(zero, z)`!)
        let split_of_bool = check_canonical_core(
            &gt,
            &fa(
                CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop)),
                fa(
                    CoreType::Set,
                    fa(
                        CoreType::Set,
                        fa(
                            CoreType::Set,
                            imp_t(
                                and_t(
                                    imp_t(app1(is_true.clone(), b0.clone()), app1(b3.clone(), b2.clone())),
                                    imp_t(not_t(app1(is_true.clone(), b0.clone())), app1(b3.clone(), b1.clone())),
                                ),
                                app1(b3, app3(of_bool.clone(), b2, b1, b0)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        .unwrap();
        let case_t = check_canonical_core(
            &gt,
            &imp_t(
                app1(is_true.clone(), p_c.clone()),
                app2(less.clone(), zero.clone(), one.clone()),
            ),
        )
        .unwrap();
        let case_f = check_canonical_core(
            &gt,
            &imp_t(
                not_t(app1(is_true, p_c.clone())),
                app2(less.clone(), zero.clone(), zero.clone()),
            ),
        )
        .unwrap();
        let prems_b = [
            SolverPremise { name: "split_of_bool", fact: &split_of_bool, source: PremiseSource::Imported },
            SolverPremise { name: "case_t", fact: &case_t, source: PremiseSource::Imported },
            SolverPremise { name: "case_f", fact: &case_f, source: PremiseSource::Imported },
        ];
        let goal_b_term = app2(less, zero.clone(), app3(of_bool, one, zero, p_c));
        let goal_b = ctx.scoped_term(&goal_b_term).unwrap();
        let (ref_b, wrap_b) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut tbl_b = SymTable::new();
        let mut bud_b = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_b, _) = clausify_problem(&ref_b, &prems_b, &mut tbl_b, &mut bud_b).unwrap();
        let surv_b: Vec<usize> = (0..in_b.len()).collect();
        let meta_b = tbl_b.snapshot_meta();
        let spec_b = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        let SaturationOutcome::Refuted { arena: ar_b, empty_clause: ec_b, .. } =
            saturate_pass(&in_b, &surv_b, &[], spec_b, &meta_b, &mut bud_b, 4096)
        else {
            panic!("rigid_context_pred_inst must instantiate P := λz. less(zero, z) and refute");
        };
        assert!(
            ar_b.dynamic_syms
                .iter()
                .any(|(_, ds)| matches!(ds, term::DynamicSym::PredCtxLam { .. })),
            "refutation must allocate a DynamicSym::PredCtxLam for λz. less(zero, z)"
        );
        let mut rec_b = ProofReconstructor::new(&ctx, &prems_b, 0, 16_384);
        let pf_b = reconstruct_refutation(ec_b, &ar_b, &ref_b, &wrap_b, &tbl_b, &mut rec_b, &mut bud_b)
            .expect("reconstruct rigid_context_pred_inst proof");
        let imp_b: Vec<_> = rec_b
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_b[ix].fact.clone())
            .collect();
        let stmt_b = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_b,
            ctx.types(),
            ctx.hypotheses(),
            pf_b.derivation(),
        )
        .expect("kernel replay must accept rigid_context_pred_inst HoBetaSubst proof");
        assert_eq!(stmt_b.term(), goal_b.term());
    }

    #[test]
    fn bool_unit_to_eq_and_fast_condense_solve_and_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use crate::{PremiseSource, SolverBudget, SolverPremise};
        use super::calculus::StepOrigin;

        let s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let p2p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        let s_p2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p2p));
        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            4 => Some(CoreType::Set),        // a
            10 => Some(s_p2p.clone()),       // log : Set -> Prop -> Prop
            11 => Some(s2p.clone()),         // enabled : Set -> Prop
            12 => Some(s2p.clone()),         // P : Set -> Prop
            13 => Some(s2p.clone()),         // Q : Set -> Prop
            14 => Some(s2s.clone()),         // f : Set -> Set
            _ => None,
        });
        let ctx = ProofContext::root(checked_foundation().expect("foundation"), gt.clone());

        let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
        };
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let or_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };
        let fa = |ty: CoreType, b: CanonicalTerm<u32>| CanonicalTerm::Forall(ty, Arc::new(b));
        let b0 = CanonicalTerm::Bound(0);

        let a = CanonicalTerm::Global(4);
        let log = CanonicalTerm::Global(10);
        let enabled = CanonicalTerm::Global(11);
        let p_pred = CanonicalTerm::Global(12);
        let q_pred = CanonicalTerm::Global(13);
        let f_fn = CanonicalTerm::Global(14);

        // Part A: each enabled node logs the negated status of its successor.
        // The same term f(x) selects the log and supplies its Boolean argument.
        // Resolve the guard and use BoolUnitToEq below the log predicate.
        let next = |x| app1(f_fn.clone(), x);
        let status = |x| app1(p_pred.clone(), next(x));
        let record = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                or_t(
                    not_t(app1(enabled.clone(), b0.clone())),
                    app2(log.clone(), next(b0.clone()), not_t(status(b0.clone()))),
                ),
            ),
        )
        .unwrap();
        let active = check_canonical_core(&gt, &app1(enabled, a.clone())).unwrap();
        let positive = check_canonical_core(&gt, &status(a.clone())).unwrap();
        let prems_a = [
            SolverPremise { name: "record", fact: &record, source: PremiseSource::Imported },
            SolverPremise { name: "active", fact: &active, source: PremiseSource::Imported },
            SolverPremise { name: "positive", fact: &positive, source: PremiseSource::Imported },
        ];
        let goal_a = ctx
            .scoped_term(&app2(log, next(a.clone()), CanonicalTerm::Falsum))
            .unwrap();
        let (ref_a, wrap_a) = enter_refutation_context(&ctx, &goal_a).unwrap();
        let mut tbl_a = SymTable::new();
        let mut bud_a = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_a, _) = clausify_problem(&ref_a, &prems_a, &mut tbl_a, &mut bud_a).unwrap();
        let surv_a: Vec<usize> = (0..in_a.len()).collect();
        let meta_a = tbl_a.snapshot_meta();
        let spec = search::StrategySpec::tier1(
            ordering::OrderingKind::Kbo,
            ordering::LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        let SaturationOutcome::Refuted { arena: ar_a, empty_clause: ec_a, .. } =
            saturate_pass(&in_a, &surv_a, &[], spec, &meta_a, &mut bud_a, 4096)
        else {
            panic!("BoolUnitToEq + dual-branch FoolParamod must recover the successor log");
        };
        assert!(
            ar_a.clauses
                .iter()
                .any(|c| matches!(c.origin, StepOrigin::BoolUnitToEq { .. })),
            "refutation should exercise StepOrigin::BoolUnitToEq"
        );
        let mut rec_a = ProofReconstructor::new(&ctx, &prems_a, 0, 16_384);
        let pf_a = reconstruct_refutation(ec_a, &ar_a, &ref_a, &wrap_a, &tbl_a, &mut rec_a, &mut bud_a)
            .expect("reconstruct BoolUnitToEq proof");
        let imp_a: Vec<_> = rec_a
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_a[ix].fact.clone())
            .collect();
        let stmt_a = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_a,
            ctx.types(),
            ctx.hypotheses(),
            pf_a.derivation(),
        )
        .expect("kernel replay must accept BoolUnitToEq proof");
        assert_eq!(stmt_a.term(), goal_a.term());

        // --- Part B: Fast condensation (`¬P(X) ∨ ¬P(f(a)) ∨ Q(a)` -> `¬P(f(a)) ∨ Q(a)` via Factoring)
        //     including 9-literal condensation (`max_len = 10`) & kernel replay! ---
        let p_cond = check_canonical_core(
            &gt,
            &fa(
                CoreType::Set,
                or_t(
                    not_t(app1(p_pred.clone(), b0)),
                    or_t(
                        not_t(app1(p_pred.clone(), app1(f_fn.clone(), a.clone()))),
                        app1(q_pred.clone(), a.clone()),
                    ),
                ),
            ),
        )
        .unwrap();
        let p_fa = check_canonical_core(&gt, &app1(p_pred, app1(f_fn, a.clone()))).unwrap();
        let prems_b = [
            SolverPremise { name: "cond_cl", fact: &p_cond, source: PremiseSource::Imported },
            SolverPremise { name: "p_fa", fact: &p_fa, source: PremiseSource::Imported },
        ];
        let goal_b = ctx.scoped_term(&app1(q_pred, a)).unwrap();
        let (ref_b, wrap_b) = enter_refutation_context(&ctx, &goal_b).unwrap();
        let mut tbl_b = SymTable::new();
        let mut bud_b = BudgetTracker::new_tier2(SolverBudget::default());
        let (in_b, _) = clausify_problem(&ref_b, &prems_b, &mut tbl_b, &mut bud_b).unwrap();
        let surv_b: Vec<usize> = (0..in_b.len()).collect();
        let meta_b = tbl_b.snapshot_meta();
        let SaturationOutcome::Refuted { arena: ar_b, empty_clause: ec_b, .. } =
            saturate_pass(&in_b, &surv_b, &[], spec, &meta_b, &mut bud_b, 4096)
        else {
            panic!("condensed clause must refute cleanly");
        };
        assert!(
            ar_b.clauses
                .iter()
                .any(|c| matches!(c.origin, StepOrigin::Factoring { .. })),
            "fast condensation must emit StepOrigin::Factoring on ¬P(X) ∨ ¬P(f(a)) ∨ Q(a)"
        );
        let mut rec_b = ProofReconstructor::new(&ctx, &prems_b, 0, 16_384);
        let pf_b = reconstruct_refutation(ec_b, &ar_b, &ref_b, &wrap_b, &tbl_b, &mut rec_b, &mut bud_b)
            .expect("reconstruct condensed Factoring proof");
        let imp_b: Vec<_> = rec_b
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_b[ix].fact.clone())
            .collect();
        let stmt_b = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imp_b,
            ctx.types(),
            ctx.hypotheses(),
            pf_b.derivation(),
        )
        .expect("kernel replay must accept condensed Factoring proof");
        assert_eq!(stmt_b.term(), goal_b.term());

        // Direct 9-literal check for `condense_clause(..., max_len = 10)`:
        {
            use super::calculus::{condense_clause, ClauseArena};
            use super::term::{FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId};
            let mut ar = ClauseArena::new();
            let s_p = SymId(1);
            let s_f = SymId(2);
            let s_a = SymId(3);
            let vx = FoTerm::Var(VarId(0));
            let fa_t = FoTerm::app(s_f, [FoTerm::constant(s_a)]);
            let mut lits = vec![
                FoLit { positive: false, atom: FoAtom::pred(s_p, [vx]) },
                FoLit { positive: false, atom: FoAtom::pred(s_p, [fa_t]) },
            ];
            for k in 0..7u32 {
                lits.push(FoLit {
                    positive: true,
                    atom: FoAtom::pred(SymId(10 + k), [FoTerm::constant(s_a)]),
                });
            }
            assert_eq!(lits.len(), 9);
            let cid = ar.alloc(
                lits,
                StepOrigin::GroundInstance {
                    parent: super::term::ClauseId(0),
                    subst: FoSubst::new(),
                },
                0,
                0,
            );
            let (out_t1, _) = condense_clause(cid, &[], 8, &mut ar);
            assert_eq!(out_t1, cid, "max_len=8 skips 9-lit clause");
            let (out_t2, checks_t2) = condense_clause(cid, &[], 10, &mut ar);
            assert_ne!(out_t2, cid, "max_len=10 condenses 9-lit clause");
            assert!(checks_t2 >= 1);
            assert_eq!(ar.get(out_t2).lits.len(), 8);
            assert!(matches!(ar.get(out_t2).origin, StepOrigin::Factoring { .. }));
        }
    }

    #[test]
    fn r41b_eq_proxy_rst_and_s2a_zero_input_age_solve_and_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use super::calculus::StepOrigin;
        use super::ordering::{LitSelection, OrderingKind, SymPrecedenceKind};
        use super::search::{saturate_pass, EqProxyMode, SaturationOutcome, StrategySpec};
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=3 => Some(CoreType::Set),   // a, b, c
            4..=6 => Some(s2s.clone()),     // f, g, h
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let app1 = |g: u32, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
        };
        let eq = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
        };
        let fa = app1(4, CanonicalTerm::Global(1));
        let gb = app1(5, CanonicalTerm::Global(2));
        let hc = app1(6, CanonicalTerm::Global(3));
        // Non-unit guarded equality chain (prevents unit demodulation from short-circuiting so
        // `ep=RST` top-level superposition into `f(a) != h(c)` MUST actually fire!).
        let p1 = check_canonical_core(&gt, &eq(fa.clone(), gb.clone())).unwrap();
        let p2 = check_canonical_core(&gt, &eq(gb, hc.clone())).unwrap();
        let prems = [
            SolverPremise { name: "fa_gb", fact: &p1, source: PremiseSource::Imported },
            SolverPremise { name: "gb_hc", fact: &p2, source: PremiseSource::Imported },
        ];
        let goal = ctx.scoped_term(&eq(fa, hc)).unwrap();
        let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();
        let surv: Vec<usize> = (0..inputs.len()).collect();
        let meta = table.snapshot_meta();

        let mut spec = StrategySpec::tier1(
            OrderingKind::Lpo,
            LitSelection::BestNegEq,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        spec.prec_kind = SymPrecedenceKind::UnaryFirst;
        spec.eq_proxy = EqProxyMode::Rst;
        spec.sine_to_age = true;
        spec.sine_level_split_queue = true;
        spec.pos_lit_split_queue = true;
        spec.pos_lit_split_cutoff = 0;

        let SaturationOutcome::Refuted { arena, empty_clause, .. } =
            saturate_pass(&inputs, &surv, &[], spec, &meta, &mut budget, 4096)
        else {
            panic!("ep=RST + s2a + UnaryFirst must refute f(a)=g(b), g(b)=h(c) |- f(a)=h(c)");
        };
        // Verify `sine_to_age`: conjecture inputs keep `age == 0`, while non-conjecture inputs
        // receive `2 * deriv_dist.min(8)` so far-away axiom descendants inherit proper age order.
        assert!(
            arena
                .clauses
                .iter()
                .filter_map(|c| match &c.origin {
                    StepOrigin::Input(m) => Some((c, m.is_conjecture)),
                    _ => None,
                })
                .all(|(c, is_conj)| {
                    let expected = if is_conj {
                        0
                    } else {
                        u32::from(c.deriv_dist.min(8)) * 2
                    };
                    c.age == expected
                }),
            "sine_to_age must assign 0 to conjecture inputs and 2*dist to axiom inputs"
        );
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            empty_clause,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec,
            &mut budget,
        )
        .expect("reconstruct ep=RST proof");
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept ep=RST proof");
        assert_eq!(stmt.term(), goal.term());
    }

    #[test]
    fn r42b_cross_branch_avatar_export_hoisting_shares_unconditional_chain_and_replays() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use super::calculus::{ClauseArena, SatLit, StepOrigin};
        use super::term::FoSubst;
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let gt = GlobalTyping::from_lookup(|id| match *id {
            1..=10 => Some(CoreType::Prop),
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());
        let p = |k: u32| CanonicalTerm::Global(k);
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let or_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };

        // Unconditional 5-step propositional chain: P1 -> P2 -> P3 -> P4 -> P5 -> P6
        // Shared across TWO distinct `AvatarExport` branches:
        //   Branch 1 assumes `+A` (P7) + `¬A ∨ ¬P6` -> derives `□` -> exports `¬A`
        //   Branch 2 assumes `¬A` (¬P7) + `+A ∨ ¬P6` -> derives `□` -> exports `+A`
        //   Outer `SatChain` resolves `¬A` and `+A` -> `□`!
        let f_p1 = check_canonical_core(&gt, &p(1)).unwrap();
        let f_12 = check_canonical_core(&gt, &or_t(not_t(p(1)), p(2))).unwrap();
        let f_23 = check_canonical_core(&gt, &or_t(not_t(p(2)), p(3))).unwrap();
        let f_34 = check_canonical_core(&gt, &or_t(not_t(p(3)), p(4))).unwrap();
        let f_45 = check_canonical_core(&gt, &or_t(not_t(p(4)), p(5))).unwrap();
        let f_56 = check_canonical_core(&gt, &or_t(not_t(p(5)), p(6))).unwrap();
        let f_b1 = check_canonical_core(&gt, &or_t(not_t(p(7)), not_t(p(6)))).unwrap();
        let f_b2 = check_canonical_core(&gt, &or_t(p(7), not_t(p(6)))).unwrap();
        let prems = [
            SolverPremise { name: "p1", fact: &f_p1, source: PremiseSource::Imported },
            SolverPremise { name: "p12", fact: &f_12, source: PremiseSource::Imported },
            SolverPremise { name: "p23", fact: &f_23, source: PremiseSource::Imported },
            SolverPremise { name: "p34", fact: &f_34, source: PremiseSource::Imported },
            SolverPremise { name: "p45", fact: &f_45, source: PremiseSource::Imported },
            SolverPremise { name: "p56", fact: &f_56, source: PremiseSource::Imported },
            SolverPremise { name: "b1", fact: &f_b1, source: PremiseSource::Imported },
            SolverPremise { name: "b2", fact: &f_b2, source: PremiseSource::Imported },
        ];
        let goal = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();

        let mut arena = ClauseArena::new();
        let cids: Vec<_> = inputs
            .iter()
            .map(|inp| arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, 0))
            .collect();
        // Build shared unconditional resolution chain: P1 -> P2 -> P3 -> P4 -> P5 -> P6
        let mut cur_unit = cids[0];
        for step_idx in 1..=5 {
            let imp_cid = cids[step_idx];
            let neg_pos = arena.get(imp_cid).lits.iter().position(|l| !l.positive).unwrap();
            let pos_lit = arena.get(imp_cid).lits[1 - neg_pos].clone();
            cur_unit = arena.alloc(
                vec![pos_lit],
                StepOrigin::Resolution {
                    c1: cur_unit,
                    lit1: 0,
                    c2: imp_cid,
                    lit2: neg_pos,
                    c2_offset: 0,
                    eq_flipped: false,
                    mgu: FoSubst::new(),
                },
                step_idx as u32,
                0,
            );
        }
        let p6_cid = cur_unit;
        let a_atom = arena
            .get(cids[6])
            .lits
            .iter()
            .find(|l| l.atom != arena.get(p6_cid).lits[0].atom)
            .unwrap()
            .atom
            .clone();
        let lit_pos_a = super::term::FoLit { positive: true, atom: a_atom.clone() };
        let lit_neg_a = super::term::FoLit { positive: false, atom: a_atom };

        // Branch 1: assume `+A`, resolve with `¬A ∨ ¬P6` -> `¬P6`, resolve with `P6` -> `□`
        let ass_pos_a = arena.alloc(vec![lit_pos_a.clone()], StepOrigin::AvatarAssume, 0, 0);
        let b1_a_idx = arena.get(cids[6]).lits.iter().position(|l| l.atom == lit_pos_a.atom).unwrap();
        let b1_np6 = arena.alloc(
            vec![arena.get(cids[6]).lits[1 - b1_a_idx].clone()],
            StepOrigin::Resolution {
                c1: ass_pos_a,
                lit1: 0,
                c2: cids[6],
                lit2: b1_a_idx,
                c2_offset: 0,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            6,
            0,
        );
        let b1_empty = arena.alloc(
            vec![],
            StepOrigin::Resolution {
                c1: p6_cid,
                lit1: 0,
                c2: b1_np6,
                lit2: 0,
                c2_offset: 0,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            7,
            0,
        );
        let exp1 = arena.alloc(
            vec![lit_neg_a.clone()],
            StepOrigin::AvatarExport {
                inner: b1_empty,
                assumed: vec![SatLit::ground(&lit_pos_a)],
            },
            8,
            0,
        );
        arena.sat_clauses.insert(exp1, vec![SatLit::ground(&lit_neg_a)]);

        // Branch 2: assume `¬A`, resolve with `+A ∨ ¬P6` -> `¬P6`, resolve with `P6` -> `□`
        let ass_neg_a = arena.alloc(vec![lit_neg_a.clone()], StepOrigin::AvatarAssume, 0, 0);
        let b2_a_idx = arena.get(cids[7]).lits.iter().position(|l| l.atom == lit_neg_a.atom).unwrap();
        let b2_np6 = arena.alloc(
            vec![arena.get(cids[7]).lits[1 - b2_a_idx].clone()],
            StepOrigin::Resolution {
                c1: ass_neg_a,
                lit1: 0,
                c2: cids[7],
                lit2: b2_a_idx,
                c2_offset: 0,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            6,
            0,
        );
        let b2_empty = arena.alloc(
            vec![],
            StepOrigin::Resolution {
                c1: p6_cid,
                lit1: 0,
                c2: b2_np6,
                lit2: 0,
                c2_offset: 0,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            7,
            0,
        );
        let exp2 = arena.alloc(
            vec![lit_pos_a.clone()],
            StepOrigin::AvatarExport {
                inner: b2_empty,
                assumed: vec![SatLit::ground(&lit_neg_a)],
            },
            8,
            0,
        );
        arena.sat_clauses.insert(exp2, vec![SatLit::ground(&lit_pos_a)]);

        let root_empty = arena.alloc(
            vec![],
            StepOrigin::SatChain {
                steps: vec![(0, exp1)],
                conflict: exp2,
            },
            9,
            0,
        );
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            root_empty,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec,
            &mut budget,
        )
        .expect("cross-branch hoisted AvatarExport proof must reconstruct");
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept cross-branch hoisted AvatarExport proof");
        assert_eq!(stmt.term(), goal.term());
    }

    #[test]
    fn r44b_part_a_branch_local_avatar_export_skolem_and_peer_dedup_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use super::calculus::{ClauseArena, SatLit, StepOrigin};
        use super::term::{FoAtom, FoLit, FoSubst, FoTerm, SymKind};
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let s2s2p = CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop))),
        );
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=3 => Some(CoreType::Set), // a, b, c
            4 => Some(s2s2p.clone()),     // P : Set -> Set -> Prop
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let app2 = |p: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::App(
                Arc::new(CanonicalTerm::App(
                    Arc::new(CanonicalTerm::Global(p)),
                    Arc::new(x),
                )),
                Arc::new(y),
            )
        };
        let eq = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
        };
        let not_t = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let or_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };

        // 1. Branch-local `AvatarExport` Skolem scoping:
        //    `∀y. ∃x. P(x, y)` (Skolem `sk(Y)`), `∀z. ¬P(z, b)`, `a = b`.
        //    Branch 1 assumes `a = b`, instantiates `P(sk(a), a)`, demodulates `sk(a) -> sk(b)`
        //    and `a -> b` using assumed `a = b`, resolves with `¬P(sk(b), b)` -> `□`, exports `¬(a = b)`.
        //    Branch 2 supplies `a = b` via `AvatarExport` (or directly) -> `SatChain` derives `□`!
        let f_sk = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Exists(
                    CoreType::Set,
                    Arc::new(app2(4, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                )),
            ),
        )
        .unwrap();
        let f_neg = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(not_t(app2(
                    4,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Global(2),
                ))),
            ),
        )
        .unwrap();
        let f_ab = check_canonical_core(&gt, &eq(CanonicalTerm::Global(1), CanonicalTerm::Global(2)))
            .unwrap();
        let prems = [
            SolverPremise { name: "ex_p", fact: &f_sk, source: PremiseSource::Imported },
            SolverPremise { name: "neg_p", fact: &f_neg, source: PremiseSource::Imported },
            SolverPremise { name: "a_eq_b", fact: &f_ab, source: PremiseSource::Imported },
        ];
        let goal = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();

        let mut arena = ClauseArena::new();
        let cids: Vec<_> = inputs
            .iter()
            .map(|inp| arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, 0))
            .collect();
        let p_sk_cid = cids[0];
        let neg_p_cid = cids[1];
        let eq_ab_cid = cids[2];
        let (a_t, b_t) = match &arena.get(eq_ab_cid).lits[0].atom {
            FoAtom::Eq(l, r) => (l.clone(), r.clone()),
            _ => panic!("expected a = b"),
        };
        let (p_sym, sk_sym, sk_var) = match &arena.get(p_sk_cid).lits[0].atom {
            FoAtom::Pred(p, args) => match (&args[0], &args[1]) {
                (FoTerm::App(sk, sk_args), FoTerm::Var(v))
                    if matches!(table.kind(*sk), SymKind::Skolem { .. }) && sk_args.len() == 1 =>
                {
                    (*p, *sk, *v)
                }
                _ => panic!("expected P(sk(Y), Y)"),
            },
            _ => panic!("expected Pred"),
        };
        let neg_var = match &arena.get(neg_p_cid).lits[0].atom {
            FoAtom::Pred(_, args) => match args[0] {
                FoTerm::Var(v) => v,
                _ => panic!("expected Var"),
            },
            _ => panic!("expected Pred"),
        };
        let lit_ab = FoLit { positive: true, atom: FoAtom::Eq(a_t.clone(), b_t.clone()) };
        let lit_nab = FoLit { positive: false, atom: FoAtom::Eq(a_t.clone(), b_t.clone()) };
        let ass_ab = arena.alloc(vec![lit_ab.clone()], StepOrigin::AvatarAssume, 0, 0);
        let mut g_a = FoSubst::new();
        g_a.bind(sk_var, a_t.clone());
        let p_ska_a = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(p_sym, [FoTerm::app(sk_sym, [a_t.clone()]), a_t.clone()]),
            }],
            StepOrigin::GroundInstance { parent: p_sk_cid, subst: g_a },
            1,
            0,
        );
        // Demodulate `sk(a) -> sk(b)` inside arg 0 using assumed `a = b`!
        let p_skb_a = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(p_sym, [FoTerm::app(sk_sym, [b_t.clone()]), a_t.clone()]),
            }],
            StepOrigin::Demodulation {
                eq_c: ass_ab,
                lhs_to_rhs: true,
                target_c: p_ska_a,
                target_lit: 0,
                arg_index: 0,
                path: vec![0],
                matcher: FoSubst::new(),
            },
            2,
            0,
        );
        let p_skb_b = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(p_sym, [FoTerm::app(sk_sym, [b_t.clone()]), b_t.clone()]),
            }],
            StepOrigin::Demodulation {
                eq_c: ass_ab,
                lhs_to_rhs: true,
                target_c: p_skb_a,
                target_lit: 0,
                arg_index: 1,
                path: vec![],
                matcher: FoSubst::new(),
            },
            3,
            0,
        );
        let mut res_mgu = FoSubst::new();
        res_mgu.bind(neg_var, FoTerm::app(sk_sym, [b_t.clone()]));
        let b1_empty = arena.alloc(
            vec![],
            StepOrigin::Resolution {
                c1: p_skb_b,
                lit1: 0,
                c2: neg_p_cid,
                lit2: 0,
                c2_offset: 0,
                eq_flipped: false,
                mgu: res_mgu,
            },
            4,
            0,
        );
        let exp1 = arena.alloc(
            vec![lit_nab.clone()],
            StepOrigin::AvatarExport {
                inner: b1_empty,
                assumed: vec![SatLit::ground(&lit_ab)],
            },
            5,
            0,
        );
        arena.sat_clauses.insert(exp1, vec![SatLit::ground(&lit_nab)]);
        let exp2 = arena.alloc(
            vec![lit_ab.clone()],
            StepOrigin::AvatarExport {
                inner: eq_ab_cid,
                assumed: vec![],
            },
            5,
            0,
        );
        arena.sat_clauses.insert(exp2, vec![SatLit::ground(&lit_ab)]);
        let root_empty = arena.alloc(
            vec![],
            StepOrigin::SatChain {
                steps: vec![(0, exp1)],
                conflict: exp2,
            },
            6,
            0,
        );
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            root_empty,
            &arena,
            &ref_ctx,
            &wrappers,
            &table,
            &mut rec,
            &mut budget,
        )
        .expect("branch-local AvatarExport Skolem refutation must reconstruct");
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| prems[ix].fact.clone())
            .collect();
        let stmt = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept branch-local AvatarExport Skolem proof");
        assert_eq!(stmt.term(), goal.term());

        // 2. Peer triangle + transitivity dedup + DirectPeersFirst/ChordalFallback:
        //    `∀y. ∃x. P(x, y)`, `a = b`, `a = c ∨ b = c`, `∀z. ¬P(z, c)` |- Falsum.
        //    Demodulating `sk(a) -> sk(b)` and superposing `a = c ∨ b = c` creates a 3-peer
        //    Skolem component `{sk(a), sk(b), sk(c)}` that replays cleanly via 0-TCB!
        let f_ac_bc = check_canonical_core(
            &gt,
            &or_t(
                eq(CanonicalTerm::Global(1), CanonicalTerm::Global(3)),
                eq(CanonicalTerm::Global(2), CanonicalTerm::Global(3)),
            ),
        )
        .unwrap();
        let f_neg_c = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(not_t(app2(
                    4,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Global(3),
                ))),
            ),
        )
        .unwrap();
        let prems2 = [
            SolverPremise { name: "ex_p", fact: &f_sk, source: PremiseSource::Imported },
            SolverPremise { name: "a_eq_b", fact: &f_ab, source: PremiseSource::Imported },
            SolverPremise { name: "ac_or_bc", fact: &f_ac_bc, source: PremiseSource::Imported },
            SolverPremise { name: "neg_pc", fact: &f_neg_c, source: PremiseSource::Imported },
        ];
        let (ref_ctx2, wrappers2) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table2 = SymTable::new();
        let mut budget2 = BudgetTracker::new_tier2(SolverBudget::default());
        let (inputs2, _) = clausify_problem(&ref_ctx2, &prems2, &mut table2, &mut budget2).unwrap();
        let surv2: Vec<usize> = (0..inputs2.len()).collect();
        let meta2 = table2.snapshot_meta();
        let spec2 = super::search::StrategySpec::tier1(
            super::ordering::OrderingKind::Kbo,
            super::ordering::LitSelection::BestNegEq,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        let super::search::SaturationOutcome::Refuted {
            arena: arena2,
            empty_clause: ec2,
            ..
        } = super::search::saturate_pass(&inputs2, &surv2, &[], spec2, &meta2, &mut budget2, 4096)
        else {
            panic!("3-peer Skolem triangle problem must refute");
        };
        let mut rec2 = ProofReconstructor::new(&ctx, &prems2, 0, 16_384);
        let pf2 = reconstruct_refutation(
            ec2,
            &arena2,
            &ref_ctx2,
            &wrappers2,
            &table2,
            &mut rec2,
            &mut budget2,
        )
        .expect("3-peer Skolem triangle proof must reconstruct");
        let imports2: Vec<_> = rec2
            .used_premises_slice()
            .iter()
            .map(|&ix| prems2[ix].fact.clone())
            .collect();
        let stmt2 = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports2,
            ctx.types(),
            ctx.hypotheses(),
            pf2.derivation(),
        )
        .expect("kernel replay must accept 3-peer Skolem triangle proof");
        assert_eq!(stmt2.term(), goal.term());
    }

    #[test]
    fn r44b_part_b_boolean_suite_narrow_expand_hoist_sup_false_elim_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use super::calculus::StepOrigin;
        use super::ordering::{LitSelection, OrderingKind};
        use super::search::{saturate_pass, SaturationOutcome, StrategySpec};
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let p2s = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Set));
        let p2p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=4 => Some(CoreType::Set),  // a, b, c, d : Set
            5..=6 => Some(CoreType::Prop), // p, q : Prop
            7 => Some(p2s.clone()),        // f : Prop -> Set
            8 => Some(p2p.clone()),        // r : Prop -> Prop
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let app1 = |g: u32, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
        };
        let eq_s = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
        };
        let and_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::And(Arc::new(x), Arc::new(y))
        };
        let or_t = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };

        let solve_and_replay = |prems: &[SolverPremise<'_, u32>],
                                goal_t: &CanonicalTerm<u32>,
                                check_arena: &dyn Fn(&super::calculus::ClauseArena)| {
            let goal = ctx.scoped_term(goal_t).unwrap();
            let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
            let mut table = SymTable::new();
            let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
            let (inputs, _) = clausify_problem(&ref_ctx, prems, &mut table, &mut budget).unwrap();
            let surv: Vec<usize> = (0..inputs.len()).collect();
            let meta = table.snapshot_meta();
            let spec = StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::BestNegEq,
                true,
                true,
                false,
                0,
                20,
                false,
                false,
            );
            let SaturationOutcome::Refuted { arena, empty_clause, .. } =
                saturate_pass(&inputs, &surv, &[], spec, &meta, &mut budget, 4096)
            else {
                panic!("Part B test case must refute cleanly");
            };
            check_arena(&arena);
            let mut rec = ProofReconstructor::new(&ctx, prems, 0, 16_384);
            let pf = reconstruct_refutation(
                empty_clause,
                &arena,
                &ref_ctx,
                &wrappers,
                &table,
                &mut rec,
                &mut budget,
            )
            .expect("Part B proof must reconstruct");
            let imports: Vec<_> = rec
                .used_premises_slice()
                .iter()
                .map(|&ix| prems[ix].fact.clone())
                .collect();
            let stmt = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                pf.derivation(),
            )
            .expect("kernel replay must accept Part B proof");
            assert_eq!(stmt.term(), goal.term());
        };

        let a = CanonicalTerm::Global(1);
        let b = CanonicalTerm::Global(2);
        let c = CanonicalTerm::Global(3);
        let d = CanonicalTerm::Global(4);
        let p = CanonicalTerm::Global(5);
        let q = CanonicalTerm::Global(6);

        // 1. BoolNarrowSimplify (in-loop): `f(q ∧ p) = c, q |- f(p) = c`
        //    (`q` -> `q = ⊤` via BoolUnitToEq -> demodulates `f(q ∧ p)` to `f(⊤ ∧ p)` ->
        //     `bool_narrow_simplify` narrows `⊤ ∧ p` to `p` via `StepOrigin::BoolNarrow`!)
        let f_narrow = check_canonical_core(
            &gt,
            &eq_s(app1(7, and_t(q.clone(), p.clone())), c.clone()),
        )
        .unwrap();
        let f_q_true = check_canonical_core(&gt, &q).unwrap();
        solve_and_replay(
            &[
                SolverPremise { name: "narrow", fact: &f_narrow, source: PremiseSource::Imported },
                SolverPremise { name: "q_true", fact: &f_q_true, source: PremiseSource::Imported },
            ],
            &eq_s(app1(7, p.clone()), c.clone()),
            &|arena| {
                assert!(
                    arena
                        .clauses
                        .iter()
                        .any(|cl| matches!(cl.origin, StepOrigin::BoolNarrow { .. })),
                    "BoolNarrowSimplify must fire StepOrigin::BoolNarrow in-loop"
                );
            },
        );

        // 1b. BoolPropExpand (in-loop): `∀X:Prop. (r(X) → X), r(p ∨ q), p → a = b, q → a = b |- a = b`
        //     Resolves to `+PropTrue(p ∨ q)` (with neither `p` nor `q` unit), then
        //     `bool_conn_expand_inferences` fires `StepOrigin::BoolPropExpand` to unpack `p ∨ q`!
        let f_r_imp = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Prop,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app1(8, CanonicalTerm::Bound(0))),
                    Arc::new(CanonicalTerm::Bound(0)),
                )),
            ),
        )
        .unwrap();
        let f_r_pq = check_canonical_core(&gt, &app1(8, or_t(p.clone(), q.clone()))).unwrap();
        let f_p_ab = check_canonical_core(
            &gt,
            &CanonicalTerm::Imp(Arc::new(p.clone()), Arc::new(eq_s(a.clone(), b.clone()))),
        )
        .unwrap();
        let f_q_ab = check_canonical_core(
            &gt,
            &CanonicalTerm::Imp(Arc::new(q.clone()), Arc::new(eq_s(a.clone(), b.clone()))),
        )
        .unwrap();
        solve_and_replay(
            &[
                SolverPremise { name: "r_imp", fact: &f_r_imp, source: PremiseSource::Imported },
                SolverPremise { name: "r_pq", fact: &f_r_pq, source: PremiseSource::Imported },
                SolverPremise { name: "p_ab", fact: &f_p_ab, source: PremiseSource::Imported },
                SolverPremise { name: "q_ab", fact: &f_q_ab, source: PremiseSource::Imported },
            ],
            &eq_s(a.clone(), b.clone()),
            &|arena| {
                assert!(
                    arena
                        .clauses
                        .iter()
                        .any(|cl| matches!(cl.origin, StepOrigin::BoolPropExpand { .. })),
                    "BoolPropExpand must fire StepOrigin::BoolPropExpand on derived PropTrue(p ∨ q)"
                );
            },
        );

        // 2. NestedEqRw: `∀x:Set. f(x = a) = c |- f(⊤) = c`
        let f_neq_rw = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(eq_s(
                    app1(7, eq_s(CanonicalTerm::Bound(0), a.clone())),
                    c.clone(),
                )),
            ),
        )
        .unwrap();
        solve_and_replay(
            &[SolverPremise { name: "neq_rw", fact: &f_neq_rw, source: PremiseSource::Imported }],
            &eq_s(app1(7, CanonicalTerm::Truth), c.clone()),
            &|arena| {
                assert!(
                    arena.clauses.iter().any(|cl| matches!(
                        &cl.origin,
                        StepOrigin::BoolNarrow { subst, .. } if !subst.bindings.is_empty()
                    )),
                    "NestedEqRw must fire StepOrigin::BoolNarrow with non-empty MGU"
                );
            },
        );

        // 3. NestedEqHoist (`EqHoist` / `NeqHoist`): `f(a = b) = c, f(⊤) = d, f(⊥) = d |- c = d`
        let f_fab = check_canonical_core(&gt, &eq_s(app1(7, eq_s(a.clone(), b.clone())), c.clone()))
            .unwrap();
        let f_ftop = check_canonical_core(&gt, &eq_s(app1(7, CanonicalTerm::Truth), d.clone()))
            .unwrap();
        let f_fbot = check_canonical_core(&gt, &eq_s(app1(7, CanonicalTerm::Falsum), d.clone()))
            .unwrap();
        solve_and_replay(
            &[
                SolverPremise { name: "fab", fact: &f_fab, source: PremiseSource::Imported },
                SolverPremise { name: "ftop", fact: &f_ftop, source: PremiseSource::Imported },
                SolverPremise { name: "fbot", fact: &f_fbot, source: PremiseSource::Imported },
            ],
            &eq_s(c.clone(), d.clone()),
            &|arena| {
                assert!(
                    arena
                        .clauses
                        .iter()
                        .any(|cl| matches!(cl.origin, StepOrigin::BoolHoist { .. })),
                    "NestedEqHoist must fire StepOrigin::BoolHoist"
                );
            },
        );

        // 4. NonUnitBoolSup (`BoolUnitToEq` on non-unit `p ∨ q`):
        //    `p ∨ q, f(p) = c, f(q) = c |- f(⊤) = c`
        let f_pq = check_canonical_core(&gt, &or_t(p.clone(), q.clone())).unwrap();
        let f_fp = check_canonical_core(&gt, &eq_s(app1(7, p.clone()), c.clone())).unwrap();
        let f_fq = check_canonical_core(&gt, &eq_s(app1(7, q.clone()), c.clone())).unwrap();
        solve_and_replay(
            &[
                SolverPremise { name: "pq", fact: &f_pq, source: PremiseSource::Imported },
                SolverPremise { name: "fp", fact: &f_fp, source: PremiseSource::Imported },
                SolverPremise { name: "fq", fact: &f_fq, source: PremiseSource::Imported },
            ],
            &eq_s(app1(7, CanonicalTerm::Truth), c.clone()),
            &|arena| {
                assert!(
                    arena
                        .clauses
                        .iter()
                        .any(|cl| matches!(cl.origin, StepOrigin::BoolUnitToEq { .. })),
                    "NonUnitBoolSup must fire StepOrigin::BoolUnitToEq"
                );
            },
        );

        // 5. FalseElim: `∀X:Prop. (X ∨ r(X)) |- r(⊥)`
        let f_fe = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Prop,
                Arc::new(or_t(
                    CanonicalTerm::Bound(0),
                    app1(8, CanonicalTerm::Bound(0)),
                )),
            ),
        )
        .unwrap();
        solve_and_replay(
            &[SolverPremise { name: "fe", fact: &f_fe, source: PremiseSource::Imported }],
            &app1(8, CanonicalTerm::Falsum),
            &|_| {},
        );
    }

    #[test]
    fn r44b_part_c_ho_unif_eta_dynamic_lam_fluid_sup_lambda_sup_replay() {
        use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
        use felix_kernel::{replay_derivation, ProofContext};
        use std::sync::Arc;
        use super::calculus::StepOrigin;
        use super::ordering::{LitSelection, OrderingKind};
        use super::search::{saturate_pass, SaturationOutcome, StrategySpec};
        use super::term::DynamicSym;
        use crate::{PremiseSource, SolverBudget, SolverPremise};

        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2s_gt = s2s.clone();
        let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
        let s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let s2p_gt = s2p.clone();
        let f2p = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
        let sp2p = CoreType::Arrow(Arc::new(s2p.clone()), Arc::new(CoreType::Prop));
        let p2p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=2 => Some(CoreType::Set),   // a, b : Set
            3..=4 => Some(s2s_gt.clone()),  // f, g : Set -> Set
            5 => Some(s2s2s.clone()),       // h : Set -> Set -> Set
            6 => Some(f2p.clone()),         // P : (Set -> Set) -> Prop
            7..=8 => Some(sp2p.clone()),    // Pp, Qp : (Set -> Prop) -> Prop
            9..=10 => Some(CoreType::Prop), // p0, q0 : Prop
            11 => Some(p2p.clone()),        // rp : Prop -> Prop
            12 => Some(s2p_gt.clone()),     // dummy : Set -> Prop
            _ => None,
        });
        let foundation = checked_foundation().expect("foundation");
        let ctx = ProofContext::root(foundation, gt.clone());

        let app = |fun: CanonicalTerm<u32>, arg: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(fun), Arc::new(arg))
        };
        let eq_s = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
            CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
        };
        let a = CanonicalTerm::Global(1);
        let b = CanonicalTerm::Global(2);
        let f = CanonicalTerm::Global(3);
        let g = CanonicalTerm::Global(4);
        let h = CanonicalTerm::Global(5);
        let big_p = CanonicalTerm::Global(6);

        let solve_and_replay = |prems: &[SolverPremise<'_, u32>],
                                goal_t: &CanonicalTerm<u32>,
                                check_arena: &dyn Fn(&super::calculus::ClauseArena)| {
            let goal = ctx.scoped_term(goal_t).unwrap();
            let (ref_ctx, wrappers) = enter_refutation_context(&ctx, &goal).unwrap();
            let mut table = SymTable::new();
            let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
            let (inputs, _) = clausify_problem(&ref_ctx, prems, &mut table, &mut budget).unwrap();
            let surv: Vec<usize> = (0..inputs.len()).collect();
            let meta = table.snapshot_meta();
            let spec = StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::BestNegEq,
                true,
                true,
                false,
                0,
                20,
                false,
                false,
            );
            let SaturationOutcome::Refuted { arena, empty_clause, .. } =
                saturate_pass(&inputs, &surv, &[], spec, &meta, &mut budget, 4096)
            else {
                panic!("Part C test case must refute cleanly");
            };
            check_arena(&arena);
            let mut rec = ProofReconstructor::new(&ctx, prems, 0, 16_384);
            let pf = reconstruct_refutation(
                empty_clause,
                &arena,
                &ref_ctx,
                &wrappers,
                &table,
                &mut rec,
                &mut budget,
            )
            .expect("Part C proof must reconstruct");
            let imports: Vec<_> = rec
                .used_premises_slice()
                .iter()
                .map(|&ix| prems[ix].fact.clone())
                .collect();
            let stmt = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                pf.derivation(),
            )
            .expect("kernel replay must accept Part C proof");
            assert_eq!(stmt.term(), goal.term());
        };

        // 1. EtaReduce (direct in-loop `eta_reduce_clause` + 0-TCB kernel replay):
        //    Construct `P(λx. g @ x)` as a dynamic `LamProto` (bypassing pre-CNF η-norm),
        //    verify `eta_reduce_clause` emits `StepOrigin::EtaReduce` reducing it to `P(g)`,
        //    resolve with `¬P(g)` -> `□`, and replay through `replay_derivation`!
        {
            use super::cnf::{CnfStep, InputClauseMeta, InputSource};
            use super::ho_unif::eta_reduce_clause;
            use super::term::{FoAtom, FoLit, FoSubst, FoTerm, HoLamBody, LamProtoSpec};

            let lam_gx = CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(app(g.clone(), CanonicalTerm::Bound(0))),
            );
            let h_p_lam = ctx.scoped_term(&app(big_p.clone(), lam_gx)).unwrap();
            let h_neg_pg = ctx
                .scoped_term(&CanonicalTerm::Not(Arc::new(app(big_p.clone(), g.clone()))))
                .unwrap();
            let eta_ctx = ctx
                .extend_hypothesis(h_neg_pg)
                .extend_hypothesis(h_p_lam);

            let mut tbl = SymTable::new();
            let s_set = tbl.intern_sort(&CoreType::Set).unwrap();
            let s_f = tbl.intern_sort(&s2s).unwrap();
            let app_sym = tbl.intern_ho_app(s_set, s_set);
            let g_sym = tbl.intern_sorted(g.clone(), 0, s_f);
            let p_sym = tbl.intern_sorted(big_p.clone(), 1, s_set);
            let base_n = tbl.len();
            let spec = LamProtoSpec {
                ret_sort: s_f,
                dom_sorts: vec![s_set],
                param_sorts: vec![],
                body: HoLamBody::HoApp(
                    app_sym,
                    Box::new(HoLamBody::App(g_sym, vec![])),
                    Box::new(HoLamBody::Bound(0)),
                ),
            };
            let lam_sym = super::term::SymId(base_n as u32);
            let mut ar = super::calculus::ClauseArena::new();
            ar.dynamic_syms
                .push((lam_sym, DynamicSym::LamProto(spec.clone())));
            ar.dynamic_lam_bodies.insert(lam_sym, spec);

            let c_plam = ar.alloc(
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::pred(p_sym, [FoTerm::constant(lam_sym)]),
                }],
                StepOrigin::Input(InputClauseMeta {
                    source: InputSource::Hyp(0),
                    root_source: InputSource::Hyp(0),
                    step: Arc::new(CnfStep::Leaf),
                    is_conjecture: false,
                }),
                0,
                0,
            );
            let c_npg = ar.alloc(
                vec![FoLit {
                    positive: false,
                    atom: FoAtom::pred(p_sym, [FoTerm::constant(g_sym)]),
                }],
                StepOrigin::Input(InputClauseMeta {
                    source: InputSource::Hyp(1),
                    root_source: InputSource::Hyp(1),
                    step: Arc::new(CnfStep::Not(Arc::new(CnfStep::Leaf))),
                    is_conjecture: true,
                }),
                0,
                0,
            );
            let meta = tbl.snapshot_meta();
            let c_red = eta_reduce_clause(
                c_plam,
                meta.ho_meta(),
                meta.fool_syms(),
                meta.ret_sorts(),
                &mut ar,
            );
            assert_ne!(c_red, c_plam, "eta_reduce_clause must reduce P(λx. g @ x)");
            assert!(
                matches!(ar.get(c_red).origin, StepOrigin::EtaReduce { arity: 1, .. }),
                "eta_reduce_clause must emit StepOrigin::EtaReduce"
            );
            let c_empty = ar.alloc(
                vec![],
                StepOrigin::Resolution {
                    c1: c_red,
                    lit1: 0,
                    c2: c_npg,
                    lit2: 0,
                    c2_offset: 0,
                    eq_flipped: false,
                    mgu: FoSubst::new(),
                },
                1,
                0,
            );
            let mut rec = ProofReconstructor::new(&eta_ctx, &[], 0, 16_384);
            let mut bud = BudgetTracker::new_tier2(SolverBudget::default());
            let pf = reconstruct_clausal::reconstruct_refutation_in_ctx(
                c_empty, &ar, &eta_ctx, &tbl, &mut rec, &mut bud,
            )
            .expect("EtaReduce proof must reconstruct");
            let stmt = replay_derivation(
                eta_ctx.foundation(),
                eta_ctx.global_typing(),
                &[],
                eta_ctx.types(),
                eta_ctx.hypotheses(),
                pf.derivation(),
            )
            .expect("kernel replay must accept EtaReduce proof");
            assert_eq!(*stmt.term(), CanonicalTerm::Falsum);
        }

        // 2. DynamicLamProtoReplay + HO Pre-Unification (Miller Pattern):
        //    `|- ∃F:Set->Set. ∀x. F x = h(x, b)` (synthesizes `DynamicSym::LamProto(λz. h(z, b))`)
        let goal_miller = CanonicalTerm::Exists(
            s2s.clone(),
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(eq_s(
                    app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    app(app(h.clone(), CanonicalTerm::Bound(0)), b.clone()),
                )),
            )),
        );
        solve_and_replay(&[], &goal_miller, &|arena| {
            assert!(
                arena
                    .dynamic_syms
                    .iter()
                    .any(|(_, d)| matches!(d, DynamicSym::LamProto(_))),
                "Miller pattern HO EqRes must synthesize DynamicSym::LamProto"
            );
            assert!(
                arena
                    .clauses
                    .iter()
                    .any(|cl| matches!(cl.origin, StepOrigin::HoBetaSubst(_))),
                "HO pre-unification must emit StepOrigin::HoBetaSubst"
            );
        });

        // 3. CurriedRightPair: `|- ∃F:Set->Set. F b = h a b`
        let goal_curry = CanonicalTerm::Exists(
            s2s.clone(),
            Arc::new(eq_s(
                app(CanonicalTerm::Bound(0), b.clone()),
                app(app(h.clone(), a.clone()), b.clone()),
            )),
        );
        solve_and_replay(&[], &goal_curry, &|_| {});

        // 4. FluidSup: `∀x. f x = g x |- ∃F:Set->Set. (F a = g a ∧ F b = f b)`
        let f_eq_g = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(eq_s(
                    app(f.clone(), CanonicalTerm::Bound(0)),
                    app(g.clone(), CanonicalTerm::Bound(0)),
                )),
            ),
        )
        .unwrap();
        let goal_fluid = CanonicalTerm::Exists(
            s2s.clone(),
            Arc::new(CanonicalTerm::And(
                Arc::new(eq_s(
                    app(CanonicalTerm::Bound(0), a.clone()),
                    app(g.clone(), a.clone()),
                )),
                Arc::new(eq_s(
                    app(CanonicalTerm::Bound(0), b.clone()),
                    app(f.clone(), b.clone()),
                )),
            )),
        );
        solve_and_replay(
            &[SolverPremise { name: "fg", fact: &f_eq_g, source: PremiseSource::Imported }],
            &goal_fluid,
            &|_| {},
        );

        // 5. LambdaSup: `∀X:Prop. (rp(X) → X), rp(p0 ∨ q0), ∀F:Set->Prop. (Pp(F) → Qp(F)),
        //    Pp(λx. ((x = a) = (p0 ∨ q0))) |- Qp(λx. ((x = a) = ⊤))`
        //    Resolving `rp(p0 ∨ q0)` yields `+PropTrue(p0 ∨ q0)` -> `BoolUnitToEq` emits the
        //    oriented unit equality `(p0 ∨ q0) = ⊤`; `LambdaSup` rewrites `Or(Param(1), Param(2))`
        //    inside the λ body to `HoLamBody::Top` and compacts params to match `λx. ((x = a) = ⊤)`!
        let pp = CanonicalTerm::Global(7);
        let qp = CanonicalTerm::Global(8);
        let p0 = CanonicalTerm::Global(9);
        let q0 = CanonicalTerm::Global(10);
        let rp = CanonicalTerm::Global(11);
        let pq_or = CanonicalTerm::Or(Arc::new(p0), Arc::new(q0));
        let x_eq_a = eq_s(CanonicalTerm::Bound(0), a);
        let lam_or = CanonicalTerm::Lam(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(x_eq_a.clone()),
                Arc::new(pq_or.clone()),
            )),
        );
        let lam_top = CanonicalTerm::Lam(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(x_eq_a),
                Arc::new(CanonicalTerm::Truth),
            )),
        );
        let f_rp_imp = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                CoreType::Prop,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app(rp.clone(), CanonicalTerm::Bound(0))),
                    Arc::new(CanonicalTerm::Bound(0)),
                )),
            ),
        )
        .unwrap();
        let f_rp_pq = check_canonical_core(&gt, &app(rp, pq_or)).unwrap();
        let f_pq = check_canonical_core(
            &gt,
            &CanonicalTerm::Forall(
                s2p,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app(pp.clone(), CanonicalTerm::Bound(0))),
                    Arc::new(app(qp.clone(), CanonicalTerm::Bound(0))),
                )),
            ),
        )
        .unwrap();
        let f_pp_or = check_canonical_core(&gt, &app(pp, lam_or)).unwrap();
        solve_and_replay(
            &[
                SolverPremise { name: "rp_imp", fact: &f_rp_imp, source: PremiseSource::Imported },
                SolverPremise { name: "rp_pq", fact: &f_rp_pq, source: PremiseSource::Imported },
                SolverPremise { name: "pq", fact: &f_pq, source: PremiseSource::Imported },
                SolverPremise { name: "pp_or", fact: &f_pp_or, source: PremiseSource::Imported },
            ],
            &app(qp, lam_top),
            &|arena| {
                assert!(
                    arena
                        .clauses
                        .iter()
                        .any(|cl| matches!(cl.origin, StepOrigin::LambdaSup { .. })),
                    "LambdaSup must rewrite Bound-free (p0 ∨ q0) inside λx. ((x = a) = (p0 ∨ q0))"
                );
            },
        );
    }

    #[test]
    fn beta_reduce_not_top_and_not_bot_replay_cleanly() {
        use crate::SolverTaskMode;
        use felix_kernel::replay_derivation;
        let foundation = checked_foundation().expect("foundation");
        let p2p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        let p2p_c = p2p.clone();
        let gt = GlobalTyping::from_lookup(move |id: &u32| match id {
            0 => Some(p2p_c.clone()),  // f : Prop -> Prop
            1 => Some(CoreType::Prop), // c : Prop
            2 => Some(CoreType::Prop), // q : Prop (goal)
            _ => None,
        });
        let ctx = ProofContext::root(foundation, gt.clone());
        let f = CanonicalTerm::Global(0u32);
        let c = CanonicalTerm::Global(1u32);
        let q = CanonicalTerm::Global(2u32);
        let app = |h: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(h), Arc::new(a))
        };
        let lam_not = CanonicalTerm::Lam(
            CoreType::Prop,
            Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Bound(0)))),
        );
        let f_eq_lam_not = check_canonical_core(
            &gt,
            &CanonicalTerm::Eq(p2p.clone(), Arc::new(f.clone()), Arc::new(lam_not)),
        )
        .unwrap();
        let c_eq_top = check_canonical_core(
            &gt,
            &CanonicalTerm::Eq(CoreType::Prop, Arc::new(c.clone()), Arc::new(CanonicalTerm::Truth)),
        )
        .unwrap();
        let c_eq_bot = check_canonical_core(
            &gt,
            &CanonicalTerm::Eq(CoreType::Prop, Arc::new(c.clone()), Arc::new(CanonicalTerm::Falsum)),
        )
        .unwrap();
        let fc_pos = check_canonical_core(&gt, &app(f.clone(), c.clone())).unwrap();
        let fc_neg = check_canonical_core(&gt, &CanonicalTerm::Not(Arc::new(app(f, c)))).unwrap();
        let goal_sc = ctx.scoped_term(&q).unwrap();

        // Dual 1: `f = (λz. ¬z), c = ⊤, f @ c |- q` exercises `+PropTrue((λz. ¬z) @ ⊤)` ->
        // `BetaFlip(¬PropTrue(⊤))` -> `BoolEqSimp` -> empty clause + full kernel replay.
        let prems_top = [
            SolverPremise { name: "f_def", fact: &f_eq_lam_not, source: PremiseSource::Imported },
            SolverPremise { name: "c_top", fact: &c_eq_top, source: PremiseSource::Imported },
            SolverPremise { name: "fc_pos", fact: &fc_pos, source: PremiseSource::Imported },
        ];
        let prob_top = SolverProblem {
            ctx: &ctx,
            goal: &goal_sc,
            premises: &prems_top,
            import_base: 0,
            task_mode: SolverTaskMode::Theorem,
        };
        let mut b1 = BudgetTracker::new_tier2(SolverBudget {
            max_work: 16_384,
            ..Default::default()
        });
        let mut rec1 = ProofReconstructor::new(&ctx, &prems_top, 0, 16_384);
        let pf1 = match run(&prob_top, &mut b1, &mut rec1) {
            EngineResult::Proved { proof, .. } => proof,
            other => panic!("Dual 1 (+PropTrue((λz.¬z)@⊤)) must prove, got {other:?}"),
        };
        let imports1: Vec<_> = rec1
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_top[ix].fact.clone())
            .collect();
        let stmt1 = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports1,
            ctx.types(),
            ctx.hypotheses(),
            pf1.derivation(),
        )
        .expect("Dual 1 kernel replay must succeed");
        assert_eq!(stmt1.term(), &q);

        // Dual 2: `f = (λz. ¬z), c = ⊥, ¬(f @ c) |- q` exercises `¬PropTrue((λz. ¬z) @ ⊥)` ->
        // `BetaFlip(+PropTrue(⊥))` -> `BoolEqSimp` -> empty clause + full kernel replay.
        let prems_bot = [
            SolverPremise { name: "f_def", fact: &f_eq_lam_not, source: PremiseSource::Imported },
            SolverPremise { name: "c_bot", fact: &c_eq_bot, source: PremiseSource::Imported },
            SolverPremise { name: "fc_neg", fact: &fc_neg, source: PremiseSource::Imported },
        ];
        let prob_bot = SolverProblem {
            ctx: &ctx,
            goal: &goal_sc,
            premises: &prems_bot,
            import_base: 0,
            task_mode: SolverTaskMode::Theorem,
        };
        let mut b2 = BudgetTracker::new_tier2(SolverBudget {
            max_work: 16_384,
            ..Default::default()
        });
        let mut rec2 = ProofReconstructor::new(&ctx, &prems_bot, 0, 16_384);
        let pf2 = match run(&prob_bot, &mut b2, &mut rec2) {
            EngineResult::Proved { proof, .. } => proof,
            other => panic!("Dual 2 (¬PropTrue((λz.¬z)@⊥)) must prove, got {other:?}"),
        };
        let imports2: Vec<_> = rec2
            .used_premises_slice()
            .iter()
            .map(|&ix| prems_bot[ix].fact.clone())
            .collect();
        let stmt2 = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports2,
            ctx.types(),
            ctx.hypotheses(),
            pf2.derivation(),
        )
        .expect("Dual 2 kernel replay must succeed");
        assert_eq!(stmt2.term(), &q);
    }

    #[test]
    fn proto_to_ho_lam_body_skips_set_sorted_pred_in_fool() {
        use crate::engines::superposition::term::{ProtoTerm, SymTable, SORT_SET};
        let mut tbl: SymTable<u32> = SymTable::new();
        let prop_sort = tbl.intern_sort(&CoreType::Prop).expect("prop sort");
        let top_sym = tbl.intern_sorted(CanonicalTerm::Truth, 0, prop_sort);
        let bot_sym = tbl.intern_sorted(CanonicalTerm::Falsum, 0, prop_sort);
        let prop_true = tbl.intern_prop_true_pred();
        tbl.enable_fool(prop_sort, top_sym, bot_sym, prop_true);
        let s2p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        tbl.intern_sort(&s2p).expect("s2p sort");
        // Populate `by_ho_app` so `lam_bodies` extraction runs.
        tbl.intern_ho_app(SORT_SET, prop_sort);

        // `P` (Global(1)) interned ONLY as a FO predicate (`ret_sort == SORT_SET`, NOT `prop_sort`).
        let p_set_sym = tbl.intern(CanonicalTerm::Global(1u32), 1);
        assert_eq!(tbl.sym_ret_sort(p_set_sym), SORT_SET);

        // `Q` (Global(2)) properly interned as a FOOL `Prop`-sorted term (`ret_sort == prop_sort`).
        let q_prop_sym = tbl.intern_sorted(CanonicalTerm::Global(2u32), 1, prop_sort);
        assert_eq!(tbl.sym_ret_sort(q_prop_sym), prop_sort);

        // Templates: `λx:Set. P(x)`, `λx:Set. ¬P(x)`, and `λx:Set. Q(x)`.
        let lam_p = ProtoTerm::Lam(
            CoreType::Set,
            Arc::new(ProtoTerm::App(
                Arc::new(ProtoTerm::Closed(CanonicalTerm::Global(1u32))),
                Arc::new(ProtoTerm::LocalBound(0)),
            )),
        );
        let lam_not_p = ProtoTerm::Lam(
            CoreType::Set,
            Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::App(
                Arc::new(ProtoTerm::Closed(CanonicalTerm::Global(1u32))),
                Arc::new(ProtoTerm::LocalBound(0)),
            )))),
        );
        let lam_q = ProtoTerm::Lam(
            CoreType::Set,
            Arc::new(ProtoTerm::App(
                Arc::new(ProtoTerm::Closed(CanonicalTerm::Global(2u32))),
                Arc::new(ProtoTerm::LocalBound(0)),
            )),
        );
        let sym_lam_p = tbl.intern_typed_template(s2p.clone(), vec![], lam_p);
        let sym_lam_not_p = tbl.intern_typed_template(s2p.clone(), vec![], lam_not_p);
        let sym_lam_q = tbl.intern_typed_template(s2p, vec![], lam_q);

        let meta = tbl.snapshot_meta();
        let lam_bodies = &meta.ho_meta().lam_bodies;
        assert!(
            !lam_bodies.contains_key(&sym_lam_p),
            "SORT_SET predicate P must not leak into Prop-returning HoLamBody under FOOL"
        );
        assert!(
            !lam_bodies.contains_key(&sym_lam_not_p),
            "SORT_SET predicate P inside Not must not leak into HoLamBody under FOOL"
        );
        assert!(
            lam_bodies.contains_key(&sym_lam_q),
            "Prop-sorted FOOL predicate Q must be accepted into HoLamBody"
        );
    }
}
