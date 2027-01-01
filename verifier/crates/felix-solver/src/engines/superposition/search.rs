//! Search strategies, shared results, and entry points for saturation.
//! Ordering and inference are shared with AVATAR. The given-clause loop
//! owns the live clause sets and charges work in the order it is performed.

use super::calculus::ClauseArena;
use super::ordering::{LitSelection, OrderingKind, SymPrecedenceKind};
use super::term::{ClauseId, FoLit, VarId};

mod analysis;
mod def_elim;
pub(super) mod dtree;
mod equality;
mod exhaust;
pub(super) mod fvi;
mod index;
pub(super) mod inferences;
mod inputs;
pub(super) mod live;
mod passive;
pub(super) mod residence;
pub(super) mod saturation;
mod seeds;
pub(super) mod split;
mod urr;

pub(super) use analysis::ProblemAnalysis;
pub(super) use equality::{register_unit_eq_rules, AcTracker, RewriteIndex};
pub(super) use index::{
    clause_hash_fast, clause_lits_equiv, lit_head_tag, mark_popped, ActiveEntry, SeenTable,
};
pub(super) use inputs::{
    build_twee_alias_clauses, compute_sine_levels, prune_pure_literal_clauses,
    prune_subsumed_input_units,
};
pub(super) use passive::{pop_from_age, pop_from_heap};
pub(super) use saturation::saturate_pass;
pub(super) use seeds::{
    resolve_clause_with_signed_units_partial, resolve_horn_with_ground_units,
    seed_horn_guard_and_eq_units, seed_one_guard_ctor_eqs,
};
pub(super) use urr::{detect_urr_mode, run_positive_urr_pass, UrrMode};

pub(super) const MAX_RETAINED_LITERAL_COUNT: usize = 12;
pub(super) const MAX_CLAUSE_WEIGHT: usize = 96;
pub(super) const MAX_DERIVED_PER_GIVEN: usize = 128;
pub(super) const DISCONNECTED_DIST: u8 = 100;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EqProxyMode {
    /// Full superposition (complete).
    Off,
    /// Vampire `ep=R`: suppress all superposition while keeping `+Eq × -Eq` resolution,
    /// `EqualityResolution`, `DER`, and unit/conditional demodulation.
    R,
    /// Vampire `ep=RST`: suppress subterm, predicate, and positive superposition while keeping
    /// top-level (`path = []`) superposition from selected positive `s = t` into selected
    /// negative equalities `u != v` (0-TCB transitivity on disequalities).
    Rst,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct StrategySpec {
    pub ordering: OrderingKind,
    pub lit_sel: LitSelection,
    pub goal_directed: bool,
    pub prec_kind: SymPrecedenceKind,
    /// When `true`, prune input clauses containing non-Skolem function symbols (`arity >= 1`)
    /// that appear in only ONE non-conjecture source formula and never in the conjecture
    /// (Vampire `fde=unused` style). Later unfiltered passes may reconsider them.
    pub prune_unused_funcs: bool,
    /// SInE BFS depth (`0` = disabled, e.g. `4` = keep SInE-triggered axioms up to depth 4
    /// on problems with `>= sine_min_clauses` clauses). All passes share the work budget.
    pub sine_depth: u8,
    /// SInE tolerance in tenths (`20` = `2.0`, `15` = `1.5`, `10` = `1.0`).
    pub sine_tol_tenths: u16,
    /// Explicit SInE generality threshold (`0` = auto `clamp(n_groups / 3, 64, 256)`).
    pub sine_gen_threshold: u32,
    /// Minimum surviving clauses before hard SInE triggers (`0` = default `32`).
    pub sine_min_clauses: usize,
    /// When `true`, apply soft SInE (`s2a`) goal-weight penalty even below 64 clauses.
    pub soft_sine: bool,
    /// Custom age:weight given-clause ratio (`awr_age == 0` uses default Tier-1 schedule).
    pub awr_age: u8,
    pub awr_weight: u8,
    /// Set-of-Support mode (`mrs-search::sos`): index non-conjecture axioms directly into
    /// `active` and seed `passive` ONLY with conjecture clauses (zero axiom-axiom waste!).
    pub sos: bool,
    /// Twee Goal Transformation (`tgt`): introduce fresh constant aliases `u = d` for ground
    /// Skolem-free compound conjecture subterms `u` (`prove_refl` = 1 kernel node!).
    pub use_tgt: bool,
    /// Relax dominated-negative literal selection guard in Tier-2.
    pub relaxed_dom: u8,
    /// Charge work proportionally to subsumption/superposition scans in Tier-2 to bound CSAT tail latency.
    pub cost_normalize: bool,
    /// Enable True In-Loop Dynamic AVATAR splitting (`avatar_loop.rs`) in Tier-2.
    pub use_avatar: bool,
    /// Use true Vampire SInE trigger disjunction (`occ <= sgt || occ <= tol * min_occ`) in Tier-2.
    pub vampire_sine: bool,
    /// Demote Tseitin definition predicates below real predicates in `DefWeighted` precedence.
    pub demote_tseitin: bool,
    /// Skip expanding heavy (`weight > 12`) 0-ary ground constant definitions in `apply_definitional_weights`.
    pub cap_ground_defs: bool,
    /// Enable Vampire-style in-loop Unit Resulting Resolution (`urr=on`) during saturation.
    pub use_urr: bool,
    /// Vampire-style Equality Proxy mode (`Off`, `R`, `Rst`): `R` suppresses all superposition;
    /// `Rst` keeps top-level (`path = []`) superposition into selected negative equalities.
    pub eq_proxy: EqProxyMode,
    /// Enable Vampire `er=filter`-style Extensionality Resolution: resolve `X = Y ∨ R`
    /// extensionality clauses against selected negative equalities `s ≠ t`.
    pub ext_res: bool,
    /// Enable acyclic clausal Function & Predicate Definition Elimination (`fde` + `pde`/`bve`)
    /// before seeding `LiveSet`/`PassiveQueue` (Vampire `fde=all`/`pde` + SatELite style).
    pub use_def_elim: bool,
    /// Enable choice-free Vampire `GeneralSplitting` (`gs=on`) on wide clauses (`len >= 4`)
    /// for this strategy without altering unsplit portfolio strategies.
    pub use_general_split: bool,
    /// Enable Bachmair–Ganzinger Ordered Chaining for transitive/order relations
    /// (`¬R1(X,Y) ∨ ¬R2(Y,Z) ∨ R3(X,Z)`), quarantining raw 3-literal transitivity axioms
    /// from blind quadratic resolution while emitting 0-TCB two-step resolution chains.
    pub ordered_chaining: bool,
    /// Enable Vampire `Choice.cpp`-style demand-driven Hilbert choice instantiation
    /// (`¬P@X ∨ P@(eps P)`): quarantines raw variable-head choice axioms and instantiates
    /// `{P -> set}` only when `eps(set)` appears in an active given clause.
    pub demand_choice: bool,
    /// Vampire `nongoalWeightCoefficient` (`nwc`) in tenths applied to the `Weight` queue
    /// (`10` = `1.0x` unbiased default; `15` = `1.5x`, `20` = `2.0x` penalty on non-goal
    /// clauses `deriv_dist > 0` when a conjecture exists).
    pub nongoal_weight_tenths: u8,
    /// Vampire `sine_to_age` (`s2a=on`): initialize non-conjecture input clauses with
    /// `age = (sine_distance.min(8) * 2)` and select `Queue::Age` via min-heap `(age, serial)`.
    pub sine_to_age: bool,
    /// Vampire `positive_literal_split_queue` (`plsq=on`): maintain a dedicated Horn /
    /// goal-denial (`pos_lits <= pos_lit_split_cutoff`) weight heap.
    pub pos_lit_split_queue: bool,
    /// Cutoff for `pos_lit_split_queue`: `0` = all-negative (`pos_lits == 0`), `1` = Horn (`pos_lits <= 1`).
    pub pos_lit_split_cutoff: u8,
    /// Vampire `sine_level_split_queue` (`slsq=on`): dedicated weight queue for clauses with
    /// `deriv_dist <= 1` when a conjecture exists.
    pub sine_level_split_queue: bool,
    /// Vampire `ho_split_queue` (`hsq=on`): dedicated FO-only weight queue (`0` `HoApp` symbols)
    /// when higher-order application symbols are present (zero overhead on FOF).
    pub ho_split_queue: bool,
}

impl StrategySpec {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn tier1(
        ordering: OrderingKind,
        lit_sel: LitSelection,
        goal_directed: bool,
        inv_freq_prec: bool,
        prune_unused_funcs: bool,
        sine_depth: u8,
        sine_tol_tenths: u16,
        sos: bool,
        use_tgt: bool,
    ) -> Self {
        Self {
            ordering,
            lit_sel,
            goal_directed,
            prec_kind: if inv_freq_prec {
                SymPrecedenceKind::DefWeighted
            } else {
                SymPrecedenceKind::Arity
            },
            prune_unused_funcs,
            sine_depth,
            sine_tol_tenths,
            sine_gen_threshold: 0,
            sine_min_clauses: 0,
            soft_sine: false,
            awr_age: 0,
            awr_weight: 0,
            sos,
            use_tgt,
            relaxed_dom: 0,
            cost_normalize: false,
            use_avatar: false,
            vampire_sine: false,
            demote_tseitin: false,
            cap_ground_defs: false,
            use_urr: false,
            eq_proxy: EqProxyMode::Off,
            ext_res: false,
            use_def_elim: false,
            use_general_split: false,
            ordered_chaining: false,
            demand_choice: false,
            nongoal_weight_tenths: 10,
            sine_to_age: false,
            pos_lit_split_queue: false,
            pos_lit_split_cutoff: 1,
            sine_level_split_queue: false,
            ho_split_queue: false,
        }
    }
}

/// A Skolem-free ground or variable-disjoint non-ground component `C_1(x̄_1)` extracted
/// from a live multi-component clause `C_1(x̄_1) ∨ ... ∨ C_k(x̄_k)` for classical AVATAR
/// splitting (`∀x̄_1. C_1(x̄_1)` vs `¬(∀x̄_1. C_1(x̄_1))`).
#[derive(Clone, Debug)]
pub(super) struct SplitComponent {
    pub lits: Vec<FoLit>,
    pub vars: Vec<VarId>,
}

/// A harvested ground negative goal literal paired with up to 3 active ground unit
/// hypotheses (`H_1, ..., H_k`) sharing a Skolem or ground constant anchor with `goal`,
/// enabling hypothesis-strengthened induction `λx. ∀ȳ. H_1 ⇒ ... ⇒ H_k ⇒ Φ`.
#[derive(Clone, Debug)]
pub(super) struct DemodGoalCluster {
    pub goal: FoLit,
    pub hyps: Vec<FoLit>,
}

#[derive(Debug)]
pub(super) enum SaturationOutcome {
    Refuted {
        arena: ClauseArena,
        empty_clause: ClauseId,
        work_used: usize,
        clauses_generated: usize,
    },
    BudgetExhausted {
        work_used: usize,
        clauses_generated: usize,
        split_candidates: Vec<SplitComponent>,
        demod_goals: Vec<DemodGoalCluster>,
    },
    ClauseLimit {
        work_used: usize,
        clauses_generated: usize,
        split_candidates: Vec<SplitComponent>,
        demod_goals: Vec<DemodGoalCluster>,
    },
    Saturated {
        work_used: usize,
        clauses_generated: usize,
        complete: bool,
    },
}
