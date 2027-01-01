//! One given-clause driver for ordinary saturation and AVATAR. The branch
//! policy owns model changes or set-of-support selection. It never updates a
//! second retained count. The proof arena keeps the original parent IDs.
#[cfg(any(feature = "workload", feature = "guidance"))]
mod features;
#[cfg(test)]
pub(crate) mod fixture;
#[cfg(feature = "workload")]
mod observer;
mod ordinary;
mod seeds;
use super::super::calculus::{
    binary_resolve_inferences, detect_ac_axiom, is_equational_tautology, superpose_inferences,
    ClauseArena, FoClause, StepOrigin, UnitEqRule,
};
use super::super::ho_infer::is_bool_tautology;
use super::super::ho_unif::{
    collect_flex_subterms, collect_lambda_sup_plans, extract_pred_ho_term, ho_pre_unify,
    is_flex_pred_atom, lookup_lam_spec, materialize_ho_beta_subst, needs_ho_pre_unify,
    HoUnifBudget, LamRegistry,
};
use super::super::cnf::RawInputClause;
use super::super::ordering::{orient_eq, SymPrecedence};
use super::super::term::{
    term_sort, ClauseId, DynamicSym, FoAtom, FoLit, FoSubst, FoTerm, LamProtoSpec, PredCtxTarget,
    SymId, SymMeta, SORT_PROP, VAR_ID_MASK,
};
use super::inferences::{Derived, Mode, Stop};
use super::inputs::{clause_limits, detect_opaque_witness_heads, prepare, PassInputs};
use super::live::{Branch, LiveSet, Selection};
use super::residence::Queue;
use super::split::{extract_demod_goal_lits, extract_split_candidates};
use super::{EqProxyMode, ProblemAnalysis, SaturationOutcome, StrategySpec};
use crate::engines::BudgetTracker;
use std::collections::HashMap;

const MAX_DYNAMIC_ALIASES: usize = 12;
const MIN_DYNAMIC_ALIAS_WEIGHT: usize = 6;

pub(in crate::engines::superposition) use ordinary::saturate_pass;

#[derive(Debug)]
pub(crate) enum End {
    Refuted(ClauseId),
    Limit,
    Work,
}

impl From<Stop> for End {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Arena => Self::Limit,
            Stop::Work => Self::Work,
        }
    }
}

pub(crate) trait Policy {
    const AVATAR: bool;
    fn remember(&mut self, id: ClauseId, arena: &ClauseArena) -> bool;
    fn forget(&mut self, id: ClauseId, arena: &ClauseArena);
    fn incomplete_seen(&self) -> bool {
        false
    }
    fn eligible(&self, old: ClauseId, new: ClauseId) -> bool;
    fn infer(&mut self, pass: &mut Pass<'_>, id: ClauseId, age: u32) -> Result<Derived, End>;

    fn refresh(&mut self, _: &ClauseArena) {}
    fn valid(&mut self, _: &mut Pass<'_>, _: ClauseId) -> bool {
        true
    }
    /// Whether `other` is active in the current branch and may simplify a clause.
    fn valid_reducer(&self, _other: ClauseId) -> bool {
        true
    }
    /// Whether `id` carries zero AVATAR branch assertions (globally unconditional).
    fn unconditional(&self, _id: ClauseId) -> bool {
        true
    }
    /// Vampire-style reduction freezing: if simplifying `old` into `new` depended on
    /// branch assertions not present on `old`, preserve `old` in dormant storage so it
    /// wakes automatically if the SAT model flips.
    fn freeze_reduced(&mut self, _pass: &mut Pass<'_>, _old: ClauseId, _new: ClauseId) {}
    fn reserve(&mut self, _: &mut Pass<'_>) {}
    fn empty(&mut self, _: &mut Pass<'_>, id: ClauseId) -> Result<(), End> {
        Err(End::Refuted(id))
    }
    fn split(&mut self, _: &mut Pass<'_>, _: ClauseId) -> Result<bool, End> {
        Ok(false)
    }
    /// Notify AVATAR of a newly admitted ground unit clause so ground EUF propagation
    /// can detect conflicts on derived unit equalities/disequalities.
    fn observe_ground_unit(&mut self, _: &mut Pass<'_>, _: ClauseId) -> Result<(), End> {
        Ok(())
    }
}

pub(crate) struct Pass<'a> {
    pub arena: ClauseArena,
    pub live: LiveSet,
    exhaust: super::exhaust::ExhaustIndex,
    opaque_witness_heads: Vec<bool>,
    skolem_free_term: Vec<bool>,
    base_sym_count: usize,
    dynamic_alias_map: HashMap<FoTerm, SymId>,
    dynamic_pred_ctx_map: HashMap<(u16, u16, Vec<u16>, PredCtxTarget), SymId>,
    dynamic_lam_map: HashMap<LamProtoSpec, SymId>,
    /// Bounded table of active flex clauses `(active_slot, cid)` (capped at 16, strictly empty
    /// on FOF / non-HO problems) enabling two-directional `HoBinRes` & `FluidSup`.
    active_flex_clauses: Vec<(usize, ClauseId)>,
    rev_ho_emitted: usize,
    pub complete: bool,
    policy: Selection<'a>,
    #[cfg(feature = "workload")]
    pub(super) tier: u8,
    max_weight: usize,
    lrs_max_weight: usize,
    lrs_grace_until: usize,
    step: usize,
    max_length: usize,
    penalize: bool,
    max_arena: usize,
    pub max_retained: usize,
    work: Work<'a>,
    generated: usize,
    simplified: usize,
    checks: usize,
    #[cfg(feature = "guidance")]
    neural_confirmed: bool,
    #[cfg(feature = "guidance")]
    neural_disabled: bool,
    #[cfg(feature = "guidance")]
    neural_abstains: u8,
}

struct Work<'a> {
    budget: &'a mut BudgetTracker,
    cap: usize,
    used: usize,
}

impl Work<'_> {
    fn charge(&mut self, units: usize) -> bool {
        if units > self.cap - self.used || !self.budget.consume_work(units) {
            return false;
        }
        self.used += units;
        true
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run<P: Policy>(
    mut branch: P,
    inputs: &[RawInputClause],
    surviving: &[usize],
    aliases: &[RawInputClause],
    strategy: StrategySpec,
    table: &SymMeta,
    budget: &mut BudgetTracker,
    cap: usize,
) -> SaturationOutcome {
    let prepared = prepare(inputs, surviving, aliases, &strategy, table);
    let active = &prepared.active_inputs;
    let analysis = ProblemAnalysis::compute(active, table);
    let tier2 = budget.is_tier2();
    let precedence = SymPrecedence::by_kind(
        strategy.prec_kind,
        table,
        &analysis.sym_freqs,
        &analysis.is_pred,
        active,
        tier2,
        strategy.demote_tseitin,
        strategy.cap_ground_defs,
    );
    let skolem: Vec<_> = (0..table.len())
        .map(|i| table.is_skolem(super::super::term::SymId(i as u32)))
        .collect();
    let def_elim_protected: Vec<bool> = if strategy.use_def_elim {
        (0..table.len())
            .map(|i| {
                let s = super::super::term::SymId(i as u32);
                table.is_skolem(s)
                    || table.is_structural(s)
                    || table.is_tseitin(s)
                    || table.is_alias(s)
                    || table.is_fool_const(s)
            })
            .collect()
    } else {
        Vec::new()
    };
    let cc_safe: Vec<_> = if P::AVATAR {
        (0..table.len())
            .map(|i| table.is_cc_safe(super::super::term::SymId(i as u32)))
            .collect()
    } else {
        Vec::new()
    };
    let is_original: Vec<_> = if !table.ho_meta().ho_app_by_sym.is_empty() {
        (0..table.len())
            .map(|i| table.is_original(super::super::term::SymId(i as u32)))
            .collect()
    } else {
        Vec::new()
    };
    let opaque_witness_heads = if tier2 && analysis.has_conjecture {
        detect_opaque_witness_heads(active, None, table)
    } else {
        Vec::new()
    };
    let skolem_free_term = if !opaque_witness_heads.is_empty() {
        (0..table.len())
            .map(|i| table.is_skolem_free_term_sym(SymId(i as u32)))
            .collect()
    } else {
        Vec::new()
    };
    let base_sym_count = table.len();
    let eff_cap = cap.min(budget.remaining_work());
    let deep = budget.is_tier3();
    let (max_weight, max_length) = clause_limits(active, tier2 || P::AVATAR);
    let max_retained = budget.max_clauses();
    let max_arena = if deep {
        max_retained.saturating_mul(8).max(8192)
    } else if P::AVATAR {
        max_retained.saturating_mul(6).max(4096)
    } else {
        max_retained.saturating_mul(4).max(2048)
    };
    let mut pass = Pass {
        policy: Selection {
            strategy,
            analysis,
            precedence,
            skolem: &skolem,
            def_elim_protected: &def_elim_protected,
            cc_safe: &cc_safe,
            is_original: &is_original,
            sym_sorts: table.ret_sorts().to_vec(),
            fool: table.fool_syms(),
            arg_cong: table.arg_cong(),
            ho: table.ho_meta(),
            ho_cong_sources: table.ho_cong_sources(),
            ho_type_guard_sources: table.ho_type_guard_sources(),
            tier2,
            deep,
        },
        penalize: active.len() >= 64 || strategy.soft_sine,
        complete: !prepared.filtered_unused
            && !prepared.filtered_by_sine
            && strategy.eq_proxy == EqProxyMode::Off,
        #[cfg(feature = "workload")]
        tier: budget.tier(),
        max_weight,
        lrs_max_weight: max_weight,
        lrs_grace_until: 0,
        step: 0,
        max_length,
        max_retained,
        max_arena,
        live: LiveSet::default(),
        exhaust: super::exhaust::ExhaustIndex::default(),
        opaque_witness_heads,
        skolem_free_term,
        base_sym_count,
        dynamic_alias_map: HashMap::new(),
        dynamic_pred_ctx_map: HashMap::new(),
        dynamic_lam_map: HashMap::new(),
        active_flex_clauses: Vec::new(),
        rev_ho_emitted: 0,
        arena: ClauseArena::new(),
        work: Work {
            cap: eff_cap,
            budget,
            used: 0,
        },
        generated: 0,
        simplified: 0,
        checks: 0,
        #[cfg(feature = "guidance")]
        neural_confirmed: false,
        #[cfg(feature = "guidance")]
        neural_disabled: !crate::guidance::scores_clauses(),
        #[cfg(feature = "guidance")]
        neural_abstains: 0,
    };
    #[cfg(feature = "workload")]
    let mut observation = observer::Observer::start(&pass, active.len(), P::AVATAR);
    let result = pass.seed(&mut branch, prepared).and_then(|()| {
        pass.drive(
            &mut branch,
            #[cfg(feature = "workload")]
            observation.as_mut(),
        )
    });
    if branch.incomplete_seen() {
        pass.complete = false;
    }
    #[cfg(feature = "workload")]
    if let Some(observer) = observation {
        observer.finish(&pass, &result);
    }
    pass.finish(result, table, P::AVATAR, |cid| branch.unconditional(cid))
}

impl Pass<'_> {
    #[inline]
    pub(crate) fn is_tier2(&self) -> bool {
        self.policy.tier2
    }

    #[inline]
    pub(crate) fn is_deep(&self) -> bool {
        self.policy.deep
    }

    #[inline]
    pub(crate) fn is_cc_safe(&self, sym: super::super::term::SymId) -> bool {
        self.policy
            .cc_safe
            .get(sym.0 as usize)
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    pub(crate) fn is_skolem(&self, sym: super::super::term::SymId) -> bool {
        self.policy
            .skolem
            .get(sym.0 as usize)
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    pub(crate) fn has_arena_room(&self) -> bool {
        self.arena.len() < self.max_arena
    }

    #[inline]
    pub(crate) fn remaining_work(&self) -> usize {
        self.work
            .cap
            .saturating_sub(self.work.used)
            .min(self.work.budget.remaining_work())
    }

    #[inline]
    pub(crate) fn max_sat_clauses(&self) -> usize {
        self.max_arena.max(4096)
    }

    #[inline]
    pub(crate) fn reset_lrs(&mut self) {
        self.lrs_max_weight = self.max_weight;
        self.lrs_grace_until = self.step.saturating_add(64);
    }

    #[inline]
    pub(crate) fn has_room(&self) -> bool {
        self.live.residence.retained() < self.max_retained
    }

    pub(crate) fn charge(&mut self, units: usize) -> Result<(), End> {
        self.work.charge(units).then_some(()).ok_or(End::Work)
    }

    fn charge_checks(&mut self, checks: usize) -> Result<(), End> {
        if checks > 0 && (self.policy.strategy.cost_normalize || self.is_deep()) {
            let div = if self.is_deep() { 64 } else { 256 };
            self.checks += checks;
            let units = self.checks / div;
            self.checks %= div;
            if units > 0 {
                self.charge(units)?;
            }
        }
        Ok(())
    }

    pub(crate) fn enqueue(&mut self, id: ClauseId, priority: bool) -> Result<(), End> {
        if self.live.residence.contains(id) {
            return Ok(());
        }
        if self.live.residence.retained() >= self.max_retained {
            return Err(End::Limit);
        }
        let inserted = self.live.residence.enqueue(
            id,
            priority,
            &self.arena,
            &self.policy.analysis,
            self.penalize,
            &self.policy.strategy,
        );
        #[cfg(feature = "guidance")]
        if !self.neural_disabled && crate::guidance::scores_clauses() {
            if let Some((ticket, len)) = inserted {
                if priority {
                    if self.neural_confirmed {
                        self.live.residence.push_neural(ticket, len, i32::MAX);
                    } else {
                        self.live
                            .residence
                            .buffer_unscored(id, ticket, len, true);
                    }
                } else if let Some(score) = self.live.residence.cached_neural_score(id) {
                    self.live.residence.push_neural(ticket, len, score);
                } else {
                    self.live
                        .residence
                        .buffer_unscored(id, ticket, len, false);
                }
            }
        }
        #[cfg(not(feature = "guidance"))]
        let _ = inserted;
        Ok(())
    }

    fn reserve(&mut self, branch: &mut impl Policy) -> Result<(), End> {
        if self.live.residence.retained() >= self.max_retained {
            branch.reserve(self);
        }
        if self.live.residence.retained() >= self.max_retained || self.arena.len() >= self.max_arena
        {
            return Err(End::Limit);
        }
        Ok(())
    }

    fn drive<P: Policy>(
        &mut self,
        branch: &mut P,
        #[cfg(feature = "workload")] mut observation: Option<&mut observer::Observer>,
    ) -> Result<(), End> {
        let mut step = 0;
        let mut age = 1_u32;
        loop {
            self.reserve(branch)?;
            #[cfg(feature = "guidance")]
            self.flush_neural_scores(step);
            let queue = Queue::choose(
                &self.policy.strategy,
                self.policy.analysis.has_conjecture,
                self.policy.analysis.has_ho_app(),
                step,
                #[cfg(feature = "guidance")]
                self.live.residence.has_neural(),
            );
            let Some(old) = self.live.residence.select(queue) else {
                return Ok(());
            };
            #[cfg(feature = "workload")]
            if let Some(observer) = observation.as_deref_mut() {
                observer.selected(self, old, old, queue, step);
            }
            step += 1;
            self.step = step;
            self.charge(1)?;
            if self.policy.tier2 {
                if self.live.residence.passive_count() <= 512 {
                    self.lrs_max_weight = self.max_weight;
                } else if step >= 128 && step >= self.lrs_grace_until && step % 64 == 0 {
                    let work_pressure = self.work.used >= self.work.cap / 4;
                    let mem_pressure =
                        self.live.residence.retained().saturating_mul(2) >= self.max_retained;
                    if work_pressure || mem_pressure {
                        let work_est = if work_pressure {
                            let rem = self.work.cap.saturating_sub(self.work.used);
                            ((rem as u128).saturating_mul(step as u128)
                                / (self.work.used.max(1) as u128))
                                .min(usize::MAX as u128) as usize
                        } else {
                            usize::MAX
                        };
                        let mem_est = if mem_pressure {
                            (self.max_retained / 4).max(512)
                        } else {
                            usize::MAX
                        };
                        let lim = self.live.residence.lrs_weight_limit(work_est.min(mem_est));
                        self.lrs_max_weight = lim.max(32).min(self.max_weight);
                    } else {
                        self.lrs_max_weight = self.max_weight;
                    }
                }
            }
            let Some(id) = self.prepare_given(branch, old)? else {
                continue;
            };
            #[cfg(feature = "workload")]
            if let Some(observer) = observation.as_deref_mut() {
                observer.activated(id);
            }
            let derived = branch.infer(self, id, age)?;
            if derived.truncated {
                self.complete = false;
            }
            age = age.saturating_add(1);
            branch.refresh(&self.arena);
            self.generated = self
                .generated
                .saturating_add(derived.clauses.len() + derived.simplified.len());
            if let Some(empty) = derived.empty {
                branch.empty(self, empty)?;
                continue;
            }
            for cid in derived.simplified {
                self.reserve(branch)?;
                self.candidate(branch, cid, false)?;
            }
            for cid in derived.clauses {
                self.reserve(branch)?;
                self.candidate(branch, cid, true)?;
            }
            // The local retry already specializes higher-order premises.
            // Reserve its saturation work for the resulting clauses instead
            // of generating another round of predicate and lambda instances.
            if !self.work.budget.local_retry
                && !self.policy.ho.ho_app_by_sym.is_empty()
                && !self.policy.is_original.is_empty()
            {
                self.maybe_rigid_context_pred_inst(branch, id, age)?;
                if self.policy.tier2 {
                    self.maybe_ho_preunif_and_lambda_sup(branch, id, age)?;
                }
            }
            if P::AVATAR && self.policy.tier2 && !self.exhaust.is_empty() {
                self.maybe_exhaust_split(branch, id, age)?;
            }
        }
    }

    fn maybe_rigid_context_pred_inst<P: Policy>(
        &mut self,
        branch: &mut P,
        id: ClauseId,
        age: u32,
    ) -> Result<(), End> {
        if !self.live.rigid_ctx.has_room() || !self.has_arena_room() {
            return Ok(());
        }
        let sel = self
            .live
            .active
            .last()
            .filter(|e| e.cid == id)
            .map(|e| e.selected.clone())
            .unwrap_or_default();
        let uncond = branch.unconditional(id);
        let plans = self.live.rigid_ctx.collect_plans_for_given(
            id,
            &sel,
            uncond,
            &self.arena,
            self.policy.ho,
            self.policy.is_original,
            self.policy.fool,
            &self.policy.sym_sorts,
        );
        if plans.is_empty() {
            return Ok(());
        }
        for plan in plans {
            if !self.has_arena_room() {
                break;
            }
            let ret_sort = plan.var.sort();
            let key = (
                ret_sort,
                plan.dom_sort,
                plan.param_sorts.clone(),
                plan.target.clone(),
            );
            let t_ctx_sym = if let Some(&existing) = self.dynamic_pred_ctx_map.get(&key) {
                existing
            } else {
                if self.dynamic_pred_ctx_map.len() >= 32 {
                    continue;
                }
                let sym = SymId((self.base_sym_count + self.arena.dynamic_syms.len()) as u32);
                self.policy.precedence.register_dynamic_alias(sym);
                self.policy.analysis.register_dynamic_alias();
                if !self.policy.sym_sorts.is_empty() {
                    self.policy.sym_sorts.push(ret_sort);
                }
                self.arena.dynamic_syms.push((
                    sym,
                    DynamicSym::PredCtxLam {
                        ret_sort,
                        dom_sort: plan.dom_sort,
                        param_sorts: plan.param_sorts.clone(),
                        target: plan.target.clone(),
                    },
                ));
                self.dynamic_pred_ctx_map.insert(key, sym);
                sym
            };
            if let Some(new_cid) = self.live.rigid_ctx.materialize_plan(
                plan,
                t_ctx_sym,
                self.policy.ho,
                self.policy.fool,
                age,
                &mut self.arena,
            ) {
                self.charge(1)?;
                self.generated = self.generated.saturating_add(1);
                branch.refresh(&self.arena);
                self.reserve(branch)?;
                self.candidate(branch, new_cid, true)?;
            }
        }
        Ok(())
    }

    /// Deduplicated pass-local allocator for `DynamicSym::LamProto(spec)` (capped at 64/pass),
    /// reusing any matching static `ho.lam_bodies` symbol before allocating a dynamic symbol.
    fn alloc_dynamic_lam(&mut self, spec: LamProtoSpec) -> Option<SymId> {
        if let Some((&static_sym, _)) = self
            .policy
            .ho
            .lam_bodies
            .iter()
            .find(|(_, s)| *s == &spec)
        {
            return Some(static_sym);
        }
        if let Some(&existing) = self.dynamic_lam_map.get(&spec) {
            return Some(existing);
        }
        if self.dynamic_lam_map.len() >= 64 {
            return None;
        }
        let sym = SymId((self.base_sym_count + self.arena.dynamic_syms.len()) as u32);
        self.policy.precedence.register_dynamic_alias(sym);
        self.policy.analysis.register_dynamic_alias();
        if !self.policy.sym_sorts.is_empty() {
            self.policy.sym_sorts.push(spec.ret_sort);
        }
        self.arena
            .dynamic_lam_bodies
            .insert(sym, spec.clone());
        self.arena
            .dynamic_syms
            .push((sym, DynamicSym::LamProto(spec.clone())));
        self.dynamic_lam_map.insert(spec, sym);
        Some(sym)
    }

    /// Synchronous pass-local `LamRegistry` view over `Pass` fields so `ho_pre_unify` sees
    /// newly allocated `LamProtoSpec` sorts and bodies immediately during recursive solving.
    fn run_ho_pre_unify(
        &mut self,
        t1: &FoTerm,
        t2: &FoTerm,
        next_var: &mut u32,
        budget: &mut HoUnifBudget,
    ) -> Vec<FoSubst> {
        struct PassLamReg<'b> {
            base_sym_count: usize,
            static_lams: &'b std::collections::BTreeMap<SymId, LamProtoSpec>,
            dynamic_lam_map: &'b mut HashMap<LamProtoSpec, SymId>,
            dynamic_syms: &'b mut Vec<(SymId, DynamicSym)>,
            dynamic_lam_bodies: &'b mut HashMap<SymId, LamProtoSpec>,
            precedence: &'b mut SymPrecedence,
            analysis: &'b mut ProblemAnalysis,
            sym_sorts: &'b mut Vec<u16>,
        }
        impl LamRegistry for PassLamReg<'_> {
            #[inline]
            fn sym_sorts(&self) -> &[u16] {
                self.sym_sorts
            }
            #[inline]
            fn lookup_dynamic_lam(&self, sym: SymId) -> Option<&LamProtoSpec> {
                self.dynamic_lam_bodies.get(&sym)
            }
            fn alloc_lam(&mut self, spec: LamProtoSpec) -> Option<SymId> {
                if let Some((&static_sym, _)) =
                    self.static_lams.iter().find(|(_, s)| *s == &spec)
                {
                    return Some(static_sym);
                }
                if let Some(&existing) = self.dynamic_lam_map.get(&spec) {
                    return Some(existing);
                }
                if self.dynamic_lam_map.len() >= 64 {
                    return None;
                }
                let sym = SymId((self.base_sym_count + self.dynamic_syms.len()) as u32);
                self.precedence.register_dynamic_alias(sym);
                self.analysis.register_dynamic_alias();
                if !self.sym_sorts.is_empty() {
                    self.sym_sorts.push(spec.ret_sort);
                }
                self.dynamic_lam_bodies.insert(sym, spec.clone());
                self.dynamic_syms
                    .push((sym, DynamicSym::LamProto(spec.clone())));
                self.dynamic_lam_map.insert(spec, sym);
                Some(sym)
            }
        }
        let ho = self.policy.ho;
        let fool = self.policy.fool;
        let is_original = self.policy.is_original;
        let mut reg = PassLamReg {
            base_sym_count: self.base_sym_count,
            static_lams: &ho.lam_bodies,
            dynamic_lam_map: &mut self.dynamic_lam_map,
            dynamic_syms: &mut self.arena.dynamic_syms,
            dynamic_lam_bodies: &mut self.arena.dynamic_lam_bodies,
            precedence: &mut self.policy.precedence,
            analysis: &mut self.policy.analysis,
            sym_sorts: &mut self.policy.sym_sorts,
        };
        ho_pre_unify(t1, t2, ho, fool, is_original, &mut reg, next_var, budget)
    }

    /// Native higher-order pre-unification (`HoEqRes`, `HoBinRes`, bounded `FluidSup`) and
    /// `LambdaSup` (strictly gated on `!self.policy.ho.ho_app_by_sym.is_empty()`, 0 ns on FOF).
    fn maybe_ho_preunif_and_lambda_sup<P: Policy>(
        &mut self,
        branch: &mut P,
        id: ClauseId,
        age: u32,
    ) -> Result<(), End> {
        if !self.has_arena_room() {
            return Ok(());
        }
        let Some((active_slot, sel)) = self
            .live
            .active
            .len()
            .checked_sub(1)
            .filter(|&slot| self.live.active[slot].cid == id)
            .map(|slot| (slot, self.live.active[slot].selected.clone()))
        else {
            return Ok(());
        };
        if sel.is_empty() {
            return Ok(());
        }
        let (cl_len, cl_max_var, cl_dist, cl_age) = {
            let cl = self.arena.get(id);
            (cl.lits.len(), cl.max_var(), cl.deriv_dist, cl.age)
        };
        if cl_len > 6 || cl_max_var >= VAR_ID_MASK || cl_dist > 4 || cl_age > 32 {
            return Ok(());
        }

        let mut derived: Vec<ClauseId> = Vec::new();
        let has_ho_app = !self.policy.ho.ho_app_by_sym.is_empty();
        let mut given_has_flex = false;

        // 1. HO Equality Resolution on selected negative flex-rigid / curried-mismatch equalities.
        let neg_eq_pairs: Vec<(FoTerm, FoTerm)> = if has_ho_app {
            let cl = self.arena.get(id);
            sel.iter()
                .filter_map(|&idx| {
                    let lit = &cl.lits[idx];
                    if lit.positive {
                        return None;
                    }
                    let FoAtom::Eq(l, r) = &lit.atom else {
                        return None;
                    };
                    needs_ho_pre_unify(l, r, self.policy.ho, &self.policy.sym_sorts)
                        .then(|| (l.clone(), r.clone()))
                })
                .take(3)
                .collect()
        } else {
            Vec::new()
        };
        let mut eq_res_substs: Vec<FoSubst> = Vec::new();
        let mut next_var = cl_max_var;
        for (l, r) in &neg_eq_pairs {
            if eq_res_substs.len() >= 4 {
                break;
            }
            let mut budget = HoUnifBudget {
                steps_left: 48,
                max_solutions: 3,
                max_depth: 2,
            };
            let sols = self.run_ho_pre_unify(l, r, &mut next_var, &mut budget);
            for s in sols {
                if eq_res_substs.len() < 4 {
                    eq_res_substs.push(s);
                }
            }
        }
        for subst in eq_res_substs {
            if !self.has_arena_room() {
                break;
            }
            if let Some((new_cid, _)) = materialize_ho_beta_subst(
                id,
                subst,
                self.policy.ho,
                self.policy.fool,
                &mut self.arena,
                age,
                cl_dist,
            ) {
                derived.push(new_cid);
            }
        }

        // 2. HO Binary Resolution on selected flex-headed `±PropTrue(F @ s̄)` / `±HoApp(F, s)`
        //    against up to 24 alive goal-connected opposite-polarity active rigid partners.
        //    Skip non-unit pure-variable flex literals (`F @ X_1..X_k` with all bare vars, such as
        //    `IN(x, f) <=> f @ x` or `cong_m_*`) which trivially match every rigid predicate.
        let flex_term_has_nonvar_arg = |t: &FoTerm, ho: &super::super::term::HoMeta| -> bool {
            let mut cur = t;
            while let FoTerm::App(sym, args) = cur {
                if args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
                    if !matches!(args[1], FoTerm::Var(_)) {
                        return true;
                    }
                    cur = &args[0];
                } else {
                    break;
                }
            }
            false
        };
        if has_ho_app && cl_age <= 24 && cl_len <= 4 && cl_dist <= 2 && self.has_arena_room() {
            let flex_lits: Vec<(usize, bool, FoTerm)> = {
                let cl = self.arena.get(id);
                sel.iter()
                    .filter_map(|&idx| {
                        let lit = &cl.lits[idx];
                        if is_flex_pred_atom(&lit.atom, self.policy.ho, self.policy.fool) {
                            extract_pred_ho_term(&lit.atom, self.policy.ho, self.policy.fool)
                                .filter(|t| {
                                    cl_len == 1 || flex_term_has_nonvar_arg(t, self.policy.ho)
                                })
                                .map(|t| (idx, lit.positive, t))
                        } else {
                            None
                        }
                    })
                    .take(2)
                    .collect()
            };
            if !flex_lits.is_empty() {
                given_has_flex = true;
                let mut partner_pairs: Vec<(usize, ClauseId, usize, u32, FoTerm, FoTerm)> =
                    Vec::new();
                let mut partners_checked = 0usize;
                let offset = cl_max_var;
                for (slot, entry) in self.live.active.iter().enumerate() {
                    if !self.live.alive[slot] || entry.cid == id || entry.lit_len > 4 {
                        continue;
                    }
                    if !branch.eligible(entry.cid, id) {
                        continue;
                    }
                    if offset.saturating_add(entry.max_var) >= VAR_ID_MASK {
                        continue;
                    }
                    let pcl = self.arena.get(entry.cid);
                    if pcl.deriv_dist > 2 {
                        continue;
                    }
                    let mut matched_partner = false;
                    for &(f_idx, f_pos, ref f_term) in &flex_lits {
                        for &p_idx in &entry.selected {
                            let plit = &pcl.lits[p_idx];
                            if plit.positive == f_pos
                                || is_flex_pred_atom(&plit.atom, self.policy.ho, self.policy.fool)
                            {
                                continue;
                            }
                            let Some(p_term_raw) =
                                extract_pred_ho_term(&plit.atom, self.policy.ho, self.policy.fool)
                            else {
                                continue;
                            };
                            matched_partner = true;
                            partner_pairs.push((
                                f_idx,
                                entry.cid,
                                p_idx,
                                offset + entry.max_var,
                                f_term.clone(),
                                p_term_raw.rename(offset),
                            ));
                        }
                    }
                    if matched_partner {
                        partners_checked += 1;
                        if partners_checked >= 24 {
                            break;
                        }
                    }
                }
                let mut res_plans: Vec<(usize, ClauseId, usize, FoSubst)> = Vec::new();
                for (f_idx, p_cid, p_idx, mut nv, f_term, p_term) in partner_pairs {
                    if res_plans.len() >= 10 {
                        break;
                    }
                    let mut budget = HoUnifBudget {
                        steps_left: 32,
                        max_solutions: 2,
                        max_depth: 1,
                    };
                    let sols = self.run_ho_pre_unify(&f_term, &p_term, &mut nv, &mut budget);
                    for sol in sols {
                        let mut id_sub = FoSubst::new();
                        for (v, rhs) in sol.bindings {
                            if v.index() < offset {
                                id_sub.bind(v, rhs);
                            }
                        }
                        if !id_sub.bindings.is_empty() {
                            res_plans.push((f_idx, p_cid, p_idx, id_sub));
                            if res_plans.len() >= 10 {
                                break;
                            }
                        }
                    }
                }
                for (f_idx, p_cid, p_idx, id_sub) in res_plans {
                    if !self.has_arena_room() || derived.len() >= 16 {
                        break;
                    }
                    if let Some((inst_cid, lit_map)) = materialize_ho_beta_subst(
                        id,
                        id_sub,
                        self.policy.ho,
                        self.policy.fool,
                        &mut self.arena,
                        age,
                        cl_dist,
                    ) {
                        if let Some(mapped_idx) = lit_map.get(f_idx).copied().flatten() {
                            let inst_max = self.arena.get(inst_cid).max_var();
                            let before = derived.len();
                            binary_resolve_inferences(
                                inst_cid,
                                &[mapped_idx],
                                inst_max,
                                p_cid,
                                &[p_idx],
                                &self.policy.sym_sorts,
                                &mut self.arena,
                                age,
                                &mut derived,
                            );
                            if derived.len() == before && self.arena.get(inst_cid).is_empty() {
                                derived.push(inst_cid);
                            }
                        } else if self.arena.get(inst_cid).is_empty() {
                            derived.push(inst_cid);
                        }
                    }
                }
            }
            // 2b. Reverse `HoBinRes`: newly activated rigid unit/goal clause `id` against
            //     previously activated flex clauses in `self.active_flex_clauses`.
            if !self.active_flex_clauses.is_empty()
                && cl_len <= 2
                && cl_dist <= 1
                && cl_age <= 12
                && self.rev_ho_emitted < 24
                && self.has_arena_room()
                && derived.len() < 16
            {
                let rigid_lits: Vec<(usize, bool, FoTerm)> = {
                    let cl = self.arena.get(id);
                    sel.iter()
                        .filter_map(|&idx| {
                            let lit = &cl.lits[idx];
                            if !is_flex_pred_atom(&lit.atom, self.policy.ho, self.policy.fool) {
                                extract_pred_ho_term(&lit.atom, self.policy.ho, self.policy.fool)
                                    .map(|t| (idx, lit.positive, t))
                            } else {
                                None
                            }
                        })
                        .take(2)
                        .collect()
                };
                if !rigid_lits.is_empty() {
                    let mut rev_pairs: Vec<(ClauseId, usize, u32, u8, usize, FoTerm, FoTerm)> =
                        Vec::new();
                    for &(f_slot, f_cid) in &self.active_flex_clauses {
                        if !self.live.alive.get(f_slot).copied().unwrap_or(false)
                            || f_cid == id
                            || !branch.eligible(f_cid, id)
                        {
                            continue;
                        }
                        let f_entry = &self.live.active[f_slot];
                        if f_entry.lit_len > 3
                            || f_entry.max_var.saturating_add(cl_max_var) >= VAR_ID_MASK
                        {
                            continue;
                        }
                        let f_cl = self.arena.get(f_cid);
                        if f_cl.deriv_dist > 1 {
                            continue;
                        }
                        let f_offset = f_entry.max_var;
                        for &f_idx in &f_entry.selected {
                            let f_lit = &f_cl.lits[f_idx];
                            if !is_flex_pred_atom(&f_lit.atom, self.policy.ho, self.policy.fool) {
                                continue;
                            }
                            let Some(f_term) = extract_pred_ho_term(
                                &f_lit.atom,
                                self.policy.ho,
                                self.policy.fool,
                            ) else {
                                continue;
                            };
                            if f_entry.lit_len > 1
                                && !flex_term_has_nonvar_arg(&f_term, self.policy.ho)
                            {
                                continue;
                            }
                            for &(p_idx, p_pos, ref p_term_raw) in &rigid_lits {
                                if p_pos == f_lit.positive {
                                    continue;
                                }
                                rev_pairs.push((
                                    f_cid,
                                    f_idx,
                                    f_offset,
                                    f_cl.deriv_dist.min(cl_dist),
                                    p_idx,
                                    f_term.clone(),
                                    p_term_raw.rename(f_offset),
                                ));
                            }
                        }
                    }
                    let mut rev_plans: Vec<(ClauseId, usize, u8, usize, FoSubst)> = Vec::new();
                    for (f_cid, f_idx, f_offset, dist, p_idx, f_term, p_term) in rev_pairs {
                        if rev_plans.len() >= 4 {
                            break;
                        }
                        let mut nv = f_offset + cl_max_var;
                        let mut budget = HoUnifBudget {
                            steps_left: 32,
                            max_solutions: 2,
                            max_depth: 1,
                        };
                        let sols = self.run_ho_pre_unify(&f_term, &p_term, &mut nv, &mut budget);
                        for sol in sols {
                            let mut f_sub = FoSubst::new();
                            for (v, rhs) in sol.bindings {
                                if v.index() < f_offset {
                                    f_sub.bind(v, rhs);
                                }
                            }
                            if !f_sub.bindings.is_empty() {
                                rev_plans.push((f_cid, f_idx, dist, p_idx, f_sub));
                                if rev_plans.len() >= 4 {
                                    break;
                                }
                            }
                        }
                    }
                    for (f_cid, f_idx, dist, p_idx, f_sub) in rev_plans {
                        if !self.has_arena_room()
                            || derived.len() >= 16
                            || self.rev_ho_emitted >= 24
                        {
                            break;
                        }
                        if let Some((inst_cid, lit_map)) = materialize_ho_beta_subst(
                            f_cid,
                            f_sub,
                            self.policy.ho,
                            self.policy.fool,
                            &mut self.arena,
                            age,
                            dist,
                        ) {
                            let before = derived.len();
                            if let Some(mapped_idx) = lit_map.get(f_idx).copied().flatten() {
                                let inst_max = self.arena.get(inst_cid).max_var();
                                binary_resolve_inferences(
                                    inst_cid,
                                    &[mapped_idx],
                                    inst_max,
                                    id,
                                    &[p_idx],
                                    &self.policy.sym_sorts,
                                    &mut self.arena,
                                    age,
                                    &mut derived,
                                );
                                if derived.len() == before && self.arena.get(inst_cid).is_empty() {
                                    derived.push(inst_cid);
                                }
                            } else if self.arena.get(inst_cid).is_empty() {
                                derived.push(inst_cid);
                            }
                            self.rev_ho_emitted += derived.len().saturating_sub(before);
                        }
                    }
                }
            }
        }

        // 3. Bounded `FluidSup`: active oriented unit `l = r` against applied flex subterms `F @ ā`
        //    in selected goal-connected literals of `id` (`cl_age <= 16`, `len <= 4`, `dist <= 2`).
        if has_ho_app
            && cl_age <= 16
            && cl_len <= 4
            && cl_dist <= 2
            && self.has_arena_room()
        {
            let mut flex_subs = Vec::new();
            collect_flex_subterms(id, &sel, self.policy.ho, &self.arena, &mut flex_subs);
            if !flex_subs.is_empty() {
                given_has_flex = true;
            }
            if !flex_subs.is_empty() && !self.live.rewrites().is_empty() {
                let offset = cl_max_var;
                let mut fluid_cands: Vec<(ClauseId, u32, FoTerm, FoTerm)> = Vec::new();
                let mut rules_checked = 0usize;
                for rule in self.live.rewrites().rules() {
                    if !self.live.alive.get(rule.slot).copied().unwrap_or(false)
                        || !branch.valid_reducer(rule.clause_id)
                        || rule.from.weight() > 16
                    {
                        continue;
                    }
                    let rule_sort = term_sort(&rule.from, &self.policy.sym_sorts);
                    let rule_max = self.arena.get(rule.clause_id).max_var();
                    if offset.saturating_add(rule_max) >= VAR_ID_MASK {
                        continue;
                    }
                    let from_r = rule.from.rename(offset);
                    let mut touched = false;
                    for ft in &flex_subs {
                        if term_sort(ft, &self.policy.sym_sorts) != rule_sort {
                            continue;
                        }
                        touched = true;
                        fluid_cands.push((
                            rule.clause_id,
                            offset + rule_max,
                            ft.clone(),
                            from_r.clone(),
                        ));
                    }
                    if touched {
                        rules_checked += 1;
                        if rules_checked >= 24 {
                            break;
                        }
                    }
                }
                let mut fluid_plans: Vec<(ClauseId, FoSubst)> = Vec::new();
                for (eq_cid, mut nv, ft, from_r) in fluid_cands {
                    if fluid_plans.len() >= 6 {
                        break;
                    }
                    let mut budget = HoUnifBudget {
                        steps_left: 24,
                        max_solutions: 2,
                        max_depth: 1,
                    };
                    let sols = self.run_ho_pre_unify(&ft, &from_r, &mut nv, &mut budget);
                    for sol in sols {
                        let mut id_sub = FoSubst::new();
                        for (v, rhs) in sol.bindings {
                            if v.index() < offset {
                                id_sub.bind(v, rhs);
                            }
                        }
                        if !id_sub.bindings.is_empty() {
                            fluid_plans.push((eq_cid, id_sub));
                            if fluid_plans.len() >= 6 {
                                break;
                            }
                        }
                    }
                }
                for (eq_cid, id_sub) in fluid_plans {
                    if !self.has_arena_room() || derived.len() >= 20 {
                        break;
                    }
                    if let Some((inst_cid, lit_map)) = materialize_ho_beta_subst(
                        id,
                        id_sub,
                        self.policy.ho,
                        self.policy.fool,
                        &mut self.arena,
                        age,
                        cl_dist,
                    ) {
                        let mapped_sel: Vec<usize> = sel
                            .iter()
                            .filter_map(|&i| lit_map.get(i).copied().flatten())
                            .collect();
                        if !mapped_sel.is_empty() {
                            let eq_max = self.arena.get(eq_cid).max_var();
                            superpose_inferences(
                                eq_cid,
                                &[0],
                                eq_max,
                                inst_cid,
                                &mapped_sel,
                                self.policy.strategy.ordering,
                                &self.policy.precedence,
                                &self.policy.sym_sorts,
                                false,
                                &mut self.arena,
                                age,
                                24,
                                &mut derived,
                            );
                        }
                    }
                }
            }
            // 3b. Reverse `FluidSup`: newly activated oriented unit equality `id` against
            //     previously activated flex clauses in `self.active_flex_clauses`.
            if cl_len == 1
                && cl_dist <= 1
                && cl_age <= 12
                && self.rev_ho_emitted < 24
                && !self.active_flex_clauses.is_empty()
                && self.has_arena_room()
                && derived.len() < 20
            {
                let given_rules: Vec<(FoTerm, u16)> = self
                    .live
                    .rewrites()
                    .rules()
                    .iter()
                    .filter(|r| r.clause_id == id && r.from.weight() <= 16)
                    .take(2)
                    .map(|r| (r.from.clone(), term_sort(&r.from, &self.policy.sym_sorts)))
                    .collect();
                if !given_rules.is_empty() {
                    let mut rev_fluid_cands: Vec<(ClauseId, Vec<usize>, u32, u8, FoTerm, FoTerm)> =
                        Vec::new();
                    for &(f_slot, f_cid) in &self.active_flex_clauses {
                        if !self.live.alive.get(f_slot).copied().unwrap_or(false)
                            || f_cid == id
                            || !branch.eligible(f_cid, id)
                        {
                            continue;
                        }
                        let f_entry = &self.live.active[f_slot];
                        if f_entry.lit_len > 4
                            || f_entry.max_var.saturating_add(cl_max_var) >= VAR_ID_MASK
                        {
                            continue;
                        }
                        let f_cl = self.arena.get(f_cid);
                        if f_cl.deriv_dist > 2 {
                            continue;
                        }
                        let f_offset = f_entry.max_var;
                        let f_sel = f_entry.selected.clone();
                        let mut f_subs = Vec::new();
                        collect_flex_subterms(f_cid, &f_sel, self.policy.ho, &self.arena, &mut f_subs);
                        for (r_from, r_sort) in &given_rules {
                            let from_r = r_from.rename(f_offset);
                            for ft in &f_subs {
                                if term_sort(ft, &self.policy.sym_sorts) != *r_sort {
                                    continue;
                                }
                                rev_fluid_cands.push((
                                    f_cid,
                                    f_sel.clone(),
                                    f_offset,
                                    f_cl.deriv_dist.min(cl_dist),
                                    ft.clone(),
                                    from_r.clone(),
                                ));
                            }
                        }
                    }
                    let mut rev_fluid_plans: Vec<(ClauseId, Vec<usize>, u8, FoSubst)> = Vec::new();
                    for (f_cid, f_sel, f_offset, dist, ft, from_r) in rev_fluid_cands {
                        if rev_fluid_plans.len() >= 4 {
                            break;
                        }
                        let mut nv = f_offset + cl_max_var;
                        let mut budget = HoUnifBudget {
                            steps_left: 24,
                            max_solutions: 2,
                            max_depth: 1,
                        };
                        let sols = self.run_ho_pre_unify(&ft, &from_r, &mut nv, &mut budget);
                        for sol in sols {
                            let mut f_sub = FoSubst::new();
                            for (v, rhs) in sol.bindings {
                                if v.index() < f_offset {
                                    f_sub.bind(v, rhs);
                                }
                            }
                            if !f_sub.bindings.is_empty() {
                                rev_fluid_plans.push((f_cid, f_sel.clone(), dist, f_sub));
                                if rev_fluid_plans.len() >= 4 {
                                    break;
                                }
                            }
                        }
                    }
                    for (f_cid, f_sel, dist, f_sub) in rev_fluid_plans {
                        if !self.has_arena_room()
                            || derived.len() >= 20
                            || self.rev_ho_emitted >= 24
                        {
                            break;
                        }
                        if let Some((inst_cid, lit_map)) = materialize_ho_beta_subst(
                            f_cid,
                            f_sub,
                            self.policy.ho,
                            self.policy.fool,
                            &mut self.arena,
                            age,
                            dist,
                        ) {
                            let mapped_sel: Vec<usize> = f_sel
                                .iter()
                                .filter_map(|&i| lit_map.get(i).copied().flatten())
                                .collect();
                            if !mapped_sel.is_empty() {
                                let before = derived.len();
                                superpose_inferences(
                                    id,
                                    &[0],
                                    cl_max_var,
                                    inst_cid,
                                    &mapped_sel,
                                    self.policy.strategy.ordering,
                                    &self.policy.precedence,
                                    &self.policy.sym_sorts,
                                    false,
                                    &mut self.arena,
                                    age,
                                    24,
                                    &mut derived,
                                );
                                self.rev_ho_emitted += derived.len().saturating_sub(before);
                            }
                        }
                    }
                }
            }
        }

        // Record goal-connected flex clause in bounded `active_flex_clauses` (capped at 16)
        // for future reverse `HoBinRes` & `FluidSup` when rigid units/equalities activate later.
        if has_ho_app
            && given_has_flex
            && cl_len <= 3
            && cl_dist <= 1
            && cl_age <= 12
            && self.active_flex_clauses.len() < 16
        {
            self.active_flex_clauses.push((active_slot, id));
        }

        // 4. Native `LambdaSup`: rewrite `Bound`-free subterms inside λ-abstraction bodies
        //    using active oriented unit equalities (`cl_age <= 32`).
        if cl_age <= 32
            && self.has_arena_room()
            && (!self.policy.ho.lam_bodies.is_empty() || !self.arena.dynamic_lam_bodies.is_empty())
        {
            let mut lsup_plans = Vec::new();
            // 4a. Active unit rules into λ bodies of given clause `id`.
            if !self.live.rewrites().is_empty() {
                let active_rules: Vec<&UnitEqRule> = self
                    .live
                    .rewrites()
                    .rules()
                    .iter()
                    .filter(|r| {
                        self.live.alive.get(r.slot).copied().unwrap_or(false)
                            && branch.valid_reducer(r.clause_id)
                            && r.from.weight() <= 16
                    })
                    .take(32)
                    .collect();
                collect_lambda_sup_plans(
                    id,
                    &sel,
                    &active_rules,
                    self.policy.ho,
                    self.policy.fool,
                    self.policy.is_original,
                    &self.policy.sym_sorts,
                    &self.arena,
                    6,
                    &mut lsup_plans,
                );
            }
            // 4b. Given clause `id` (when it is an oriented unit equality) into λ bodies of active clauses.
            let given_rules: Vec<&UnitEqRule> = self
                .live
                .rewrites()
                .rules()
                .iter()
                .filter(|r| r.clause_id == id && r.from.weight() <= 16)
                .take(2)
                .collect();
            if !given_rules.is_empty() && lsup_plans.len() < 8 {
                let mut checked = 0usize;
                for (slot, entry) in self.live.active.iter().enumerate() {
                    if !self.live.alive[slot] || entry.cid == id || entry.lit_len > 4 {
                        continue;
                    }
                    if !branch.eligible(entry.cid, id) {
                        continue;
                    }
                    let has_lam = self.arena.get(entry.cid).lits.iter().any(|l| {
                        fn term_has_lam(
                            t: &FoTerm,
                            ho: &super::super::term::HoMeta,
                            arena: &ClauseArena,
                        ) -> bool {
                            match t {
                                FoTerm::Var(_) => false,
                                FoTerm::App(s, args) => {
                                    lookup_lam_spec(*s, ho, arena).is_some()
                                        || args.iter().any(|a| term_has_lam(a, ho, arena))
                                }
                            }
                        }
                        match &l.atom {
                            FoAtom::Pred(_, args) => args
                                .iter()
                                .any(|a| term_has_lam(a, self.policy.ho, &self.arena)),
                            FoAtom::Eq(a, b) => {
                                term_has_lam(a, self.policy.ho, &self.arena)
                                    || term_has_lam(b, self.policy.ho, &self.arena)
                            }
                        }
                    });
                    if !has_lam {
                        continue;
                    }
                    checked += 1;
                    collect_lambda_sup_plans(
                        entry.cid,
                        &entry.selected,
                        &given_rules,
                        self.policy.ho,
                        self.policy.fool,
                        self.policy.is_original,
                        &self.policy.sym_sorts,
                        &self.arena,
                        8,
                        &mut lsup_plans,
                    );
                    if checked >= 16 || lsup_plans.len() >= 8 {
                        break;
                    }
                }
            }
            for plan in lsup_plans {
                if !self.has_arena_room() {
                    break;
                }
                let Some(new_lam_sym) = self.alloc_dynamic_lam(plan.new_spec) else {
                    continue;
                };
                let rep_term = FoTerm::app(new_lam_sym, plan.new_p_args);
                let (mut new_lits, dist) = {
                    let tcl = self.arena.get(plan.target_c);
                    let ecl = self.arena.get(plan.eq_c);
                    (tcl.lits.clone(), tcl.deriv_dist.min(ecl.deriv_dist))
                };
                let Some(new_atom) =
                    new_lits[plan.target_lit]
                        .atom
                        .replace_at(plan.arg_index, &plan.path, &rep_term)
                else {
                    continue;
                };
                new_lits[plan.target_lit].atom = new_atom;
                let new_cid = self.arena.alloc(
                    new_lits,
                    StepOrigin::LambdaSup {
                        eq_c: plan.eq_c,
                        lhs_to_rhs: plan.lhs_to_rhs,
                        target_c: plan.target_c,
                        target_lit: plan.target_lit,
                        arg_index: plan.arg_index,
                        path: plan.path,
                        dom_arity: plan.dom_arity,
                        matcher: plan.matcher,
                    },
                    age,
                    dist,
                );
                derived.push(new_cid);
            }
        }

        if derived.is_empty() {
            return Ok(());
        }
        branch.refresh(&self.arena);
        for new_cid in derived {
            self.charge(1)?;
            self.generated = self.generated.saturating_add(1);
            self.reserve(branch)?;
            self.candidate(branch, new_cid, true)?;
        }
        Ok(())
    }

    fn maybe_exhaust_split<P: Policy>(
        &mut self,
        branch: &mut P,
        id: ClauseId,
        age: u32,
    ) -> Result<(), End> {
        let (dist, lits_clone) = {
            let cl = self.arena.get(id);
            if cl.deriv_dist > 3
                || !(1..=2).contains(&cl.lits.len())
                || !cl.lits.iter().all(|l| l.atom.is_ground())
            {
                return Ok(());
            }
            (cl.deriv_dist, cl.lits.clone())
        };
        let mut guard_checks = 0usize;
        let sym_sorts = &self.policy.sym_sorts;
        let skolem = self.policy.skolem;
        let units = &self.live.units;
        let alive = &self.live.alive;
        let insts = self.exhaust.collect_splits(&lits_clone, skolem, sym_sorts, |g_sym, arg| {
            let glit = [super::super::term::FoLit {
                positive: true,
                atom: FoAtom::pred(g_sym, [arg.clone()]),
            }];
            units.subsumes_if(&glit, alive, None, sym_sorts, &mut guard_checks, |u| {
                branch.valid_reducer(u)
            })
        });
        self.charge_checks(guard_checks)?;
        if insts.is_empty() {
            return Ok(());
        }
        let child_dist = dist.min(2);
        for (parent, subst) in insts {
            self.charge(1)?;
            if self.arena.len() >= self.max_arena {
                return Err(End::Limit);
            }
            let new_lits: Vec<_> = self
                .arena
                .get(parent)
                .lits
                .iter()
                .map(|l| subst.apply_lit(l))
                .collect();
            let new_cid = self.arena.alloc(
                new_lits,
                super::super::calculus::StepOrigin::GroundInstance { parent, subst },
                age,
                child_dist,
            );
            self.generated = self.generated.saturating_add(1);
            branch.refresh(&self.arena);
            self.reserve(branch)?;
            self.candidate(branch, new_cid, true)?;
        }
        Ok(())
    }

    fn prepare_given<P: Policy>(
        &mut self,
        branch: &mut P,
        old: ClauseId,
    ) -> Result<Option<ClauseId>, End> {
        branch.forget(old, &self.arena);
        if !branch.valid(self, old) {
            self.live.residence.discard_given();
            return Ok(None);
        }
        let mark = self.arena.len();
        let (id, demod_checks) =
            self.live
                .reduce_given(old, &mut self.arena, &self.policy, |other| {
                    branch.valid_reducer(other)
                });
        branch.refresh(&self.arena);
        branch.freeze_reduced(self, old, id);
        let (is_empty, is_taut) = {
            let cl = self.arena.get(id);
            (
                cl.is_empty(),
                cl.is_tautology()
                    || is_bool_tautology(cl, self.policy.fool)
                    || (self.policy.tier2 && is_equational_tautology(&cl.lits)),
            )
        };
        if is_empty {
            // Give the slot back before SAT might revive another clause.
            self.live.residence.discard_given();
            branch.empty(self, id)?;
            self.charge_checks(demod_checks)?;
            return Ok(None);
        }
        self.charge_checks(demod_checks)?;
        let mut sub_checks = 0usize;
        let is_subsumed = !is_taut
            && self.live.subsumed(
                &self.arena.get(id).lits,
                &self.arena,
                Some(id),
                &self.policy.sym_sorts,
                &mut sub_checks,
                |other| branch.eligible(other, id),
            );
        self.charge_checks(sub_checks)?;
        if is_taut || is_subsumed {
            self.arena.truncate(mark);
            branch.refresh(&self.arena);
            self.live.residence.discard_given();
            return Ok(None);
        }
        if P::AVATAR && old != id && self.arena.get(id).lits.len() >= 2 {
            // Release `processing` before `branch.split` may trigger a SAT model switch
            // so `revise()` can cleanly revive `old` if `old` was reduction-frozen.
            let saved = self.live.residence.take_given();
            if branch.split(self, id)? {
                return Ok(None);
            }
            if let Some(prev) = saved {
                self.live.residence.restore_given(prev);
            }
        }
        if !branch.remember(id, &self.arena) {
            self.arena.truncate(mark);
            branch.refresh(&self.arena);
            self.live.residence.discard_given();
            return Ok(None);
        }
        Ok(Some(id))
    }

    pub(crate) fn infer<P: Policy>(
        &mut self,
        id: ClauseId,
        age: u32,
        branch: Branch<
            impl Fn(ClauseId) -> bool,
            impl Fn(ClauseId) -> bool,
            impl FnMut(ClauseId, &ClauseArena),
        >,
    ) -> Result<Derived, End> {
        let mode = if P::AVATAR {
            Mode::Avatar {
                cost_normalize: self.policy.strategy.cost_normalize,
            }
        } else {
            Mode::Plain {
                cost_normalize: self.policy.strategy.cost_normalize && self.is_deep(),
            }
        };
        Ok(self.live.advance(
            id,
            &mut self.arena,
            &self.policy,
            age,
            self.max_arena,
            mode,
            branch,
            |units| self.work.charge(units),
        )?)
    }

    fn maybe_alias_opaque_witnesses(
        &mut self,
        branch: &mut impl Policy,
        cid: ClauseId,
    ) -> Result<(), End> {
        if !self.policy.tier2
            || self.opaque_witness_heads.is_empty()
            || self.dynamic_alias_map.len() >= MAX_DYNAMIC_ALIASES
        {
            return Ok(());
        }
        let found: Vec<FoTerm> = {
            let cl = self.arena.get(cid);
            if cl.deriv_dist > 2 || matches!(cl.origin, StepOrigin::DynamicAlias) {
                return Ok(());
            }
            let heads = &self.opaque_witness_heads;
            let sf = &self.skolem_free_term;
            let base = self.base_sym_count;
            let sym_sorts = &self.policy.sym_sorts;
            let seen_map = &self.dynamic_alias_map;
            let mut cands: Vec<FoTerm> = Vec::new();
            fn term_sf(t: &FoTerm, sf: &[bool], base: usize) -> bool {
                match t {
                    FoTerm::Var(_) => false,
                    FoTerm::App(s, args) => {
                        let ok = (s.0 as usize) >= base
                            || sf.get(s.0 as usize).copied().unwrap_or(false);
                        ok && args.iter().all(|a| term_sf(a, sf, base))
                    }
                }
            }
            fn scan(
                t: &FoTerm,
                heads: &[bool],
                sf: &[bool],
                base: usize,
                sym_sorts: &[u16],
                seen_map: &HashMap<FoTerm, SymId>,
                out: &mut Vec<FoTerm>,
            ) {
                if !t.is_ground() || t.weight() < MIN_DYNAMIC_ALIAS_WEIGHT {
                    return;
                }
                if let FoTerm::App(f, args) = t {
                    for a in args {
                        scan(a, heads, sf, base, sym_sorts, seen_map, out);
                    }
                    if heads.get(f.0 as usize).copied().unwrap_or(false)
                        && term_sort(t, sym_sorts) != SORT_PROP
                        && term_sf(t, sf, base)
                        && !seen_map.contains_key(t)
                        && !out.contains(t)
                    {
                        out.push(t.clone());
                    }
                }
            }
            for lit in &cl.lits {
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            scan(a, heads, sf, base, sym_sorts, seen_map, &mut cands);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        scan(l, heads, sf, base, sym_sorts, seen_map, &mut cands);
                        scan(r, heads, sf, base, sym_sorts, seen_map, &mut cands);
                    }
                }
            }
            cands
        };
        for target in found {
            if self.dynamic_alias_map.len() >= MAX_DYNAMIC_ALIASES || !self.has_arena_room() {
                break;
            }
            self.charge(1)?;
            let sym = SymId((self.base_sym_count + self.arena.dynamic_syms.len()) as u32);
            let sort = term_sort(&target, &self.policy.sym_sorts);
            self.policy.precedence.register_dynamic_alias(sym);
            self.policy.analysis.register_dynamic_alias();
            if !self.policy.sym_sorts.is_empty() {
                self.policy.sym_sorts.push(sort);
            }
            self.arena
                .dynamic_syms
                .push((sym, DynamicSym::Alias(target.clone())));
            self.dynamic_alias_map.insert(target.clone(), sym);
            let alias_cid = self.arena.alloc(
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::Eq(target, FoTerm::constant(sym)),
                }],
                StepOrigin::DynamicAlias,
                0,
                0,
            );
            self.generated = self.generated.saturating_add(1);
            branch.refresh(&self.arena);
            self.reserve(branch)?;
            self.candidate(branch, alias_cid, false)?;
        }
        Ok(())
    }

    fn candidate(
        &mut self,
        branch: &mut impl Policy,
        raw: ClauseId,
        derived: bool,
    ) -> Result<(), End> {
        branch.refresh(&self.arena);
        if derived {
            self.maybe_alias_opaque_witnesses(branch, raw)?;
        }
        let mark = self.arena.len();
        if derived {
            self.simplified += 1;
            if self.simplified.is_multiple_of(8) {
                self.charge(1)?;
            }
            let (raw_len, raw_weight, raw_dist) = {
                let cl = self.arena.get(raw);
                (cl.lits.len(), cl.weight, cl.deriv_dist)
            };
            if self.is_deep() && raw_weight >= 128 {
                self.charge(raw_weight / 128)?;
            }
            let eff_w = if raw_dist == 0 {
                self.lrs_max_weight.saturating_mul(2).min(self.max_weight)
            } else {
                self.lrs_max_weight
            };
            let pre_demod_cap = if self.live.max_demod_weight <= 32 {
                eff_w.saturating_mul(2)
            } else {
                eff_w
                    .saturating_mul(2)
                    .saturating_add(self.live.max_demod_weight.min(512).saturating_mul(2))
                    .min(4096)
            };
            if raw_len > 2 * self.max_length || raw_weight > pre_demod_cap {
                self.complete = false;
                return Ok(());
            }
        }
        if !branch.valid(self, raw) {
            return Ok(());
        }
        let (id, demod_checks) =
            self.live
                .reduce_candidate(raw, &mut self.arena, &self.policy, |other| {
                    branch.eligible(other, raw)
                });
        branch.refresh(&self.arena);
        if self.arena.get(id).is_empty() {
            branch.empty(self, id)?;
            self.charge_checks(demod_checks)?;
            return Ok(());
        }
        self.charge_checks(demod_checks)?;
        if !self.admit(branch, id, derived)? && derived {
            self.arena.truncate(mark);
            branch.refresh(&self.arena);
        }
        Ok(())
    }

    fn admit<P: Policy>(
        &mut self,
        branch: &mut P,
        id: ClauseId,
        derived: bool,
    ) -> Result<bool, End> {
        let cl = self.arena.get(id);
        let max = if cl.deriv_dist == 0 {
            self.max_length.max(20)
        } else {
            self.max_length
        };
        let eff_w = if cl.deriv_dist == 0 {
            self.lrs_max_weight.saturating_mul(2).min(self.max_weight)
        } else {
            self.lrs_max_weight
        };
        if derived && (cl.lits.len() > max || cl.weight > eff_w) {
            self.complete = false;
            return Ok(false);
        }
        if cl.is_tautology() || is_bool_tautology(cl, self.policy.fool) {
            return Ok(false);
        }
        let mut checked = 0;
        let subsumed = self.live.subsumed(
            &cl.lits,
            &self.arena,
            None,
            &self.policy.sym_sorts,
            &mut checked,
            |other| branch.eligible(other, id),
        );
        self.charge_checks(checked)?;
        if subsumed {
            return Ok(false);
        }
        if self.arena.get(id).lits.len() >= 2 && branch.split(self, id)? {
            return Ok(true);
        }
        if !branch.remember(id, &self.arena) {
            return Ok(false);
        }
        self.reserve(branch)?;
        self.enqueue(id, self.priority(self.arena.get(id)))?;
        if P::AVATAR
            && self.arena.get(id).lits.len() == 1
            && self.arena.get(id).lits[0].atom.is_ground()
        {
            branch.observe_ground_unit(self, id)?;
        }
        Ok(true)
    }

    fn priority(&self, cl: &FoClause) -> bool {
        cl.age == 0
            && cl.lits.len() == 1
            && cl.lits[0].positive
            && matches!(&cl.lits[0].atom,FoAtom::Eq(l,r) if
                orient_eq(self.policy.strategy.ordering,l,r,&self.policy.precedence).is_some()||
                detect_ac_axiom(l,r).is_some())
    }

    fn finish(
        self,
        result: Result<(), End>,
        table: &SymMeta,
        avatar: bool,
        unconditional: impl Fn(ClauseId) -> bool,
    ) -> SaturationOutcome {
        let work_used = self.work.used;
        let clauses_generated = self.generated;
        match result {
            Ok(()) => SaturationOutcome::Saturated {
                complete: self.complete,
                work_used,
                clauses_generated,
            },
            Err(End::Refuted(empty_clause)) => SaturationOutcome::Refuted {
                arena: self.arena,
                empty_clause,
                work_used,
                clauses_generated,
            },
            Err(reason) => {
                let split_candidates = if avatar {
                    vec![]
                } else {
                    extract_split_candidates(
                        &self.arena,
                        &self.live.active,
                        &self.live.alive,
                        &self.live.units,
                        table,
                    )
                };
                let demod_goals = if self.policy.tier2 {
                    extract_demod_goal_lits(
                        &self.arena,
                        &self.live.active,
                        &self.live.alive,
                        table,
                        unconditional,
                    )
                } else {
                    vec![]
                };
                if matches!(reason, End::Work) {
                    SaturationOutcome::BudgetExhausted {
                        work_used,
                        clauses_generated,
                        split_candidates,
                        demod_goals,
                    }
                } else {
                    SaturationOutcome::ClauseLimit {
                        work_used,
                        clauses_generated,
                        split_candidates,
                        demod_goals,
                    }
                }
            }
        }
    }
}
