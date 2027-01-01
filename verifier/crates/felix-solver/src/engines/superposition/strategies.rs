//! Saturation strategies and their relative search weights.
use super::cnf;
use super::ordering::{LitSelection, OrderingKind, SymPrecedenceKind};
use super::search::{EqProxyMode, StrategySpec};
use super::term::FoAtom;

/// One named strategy entry in Superposition's internal portfolio.
/// `name` is stable and unique within each tier/class portfolio so `Advisor::schedule` can
/// reorder, filter, or cap individual `StrategySpec`s cleanly.
#[derive(Clone, Copy, Debug)]
pub(super) struct NamedStrategy {
    #[cfg_attr(not(any(feature = "guidance", test)), allow(dead_code))]
    pub name: &'static str,
    pub spec: StrategySpec,
    pub weight: usize,
}

fn named(name: &'static str, spec: StrategySpec, weight: usize) -> NamedStrategy {
    NamedStrategy { name, spec, weight }
}

pub(super) fn tier1(large_clauses: bool) -> Vec<NamedStrategy> {
    vec![
        named(
            "superposition/t1_kbo_lookahead",
            StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::Lookahead,
                true,
                true,
                true,
                4,
                if large_clauses { 15 } else { 20 },
                false,
                false,
            ),
            24,
        ),
        named(
            "superposition/t1_kbo_maximal",
            StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::Maximal,
                true,
                true,
                true,
                if large_clauses { 6 } else { 0 },
                20,
                false,
                false,
            ),
            20,
        ),
        named(
            "superposition/t1_lpo_best_neg_eq",
            StrategySpec::tier1(
                OrderingKind::Lpo,
                LitSelection::BestNegEq,
                true,
                true,
                true,
                if large_clauses { 8 } else { 0 },
                30,
                false,
                false,
            ),
            18,
        ),
        named(
            "superposition/t1_kbo_sos_tgt",
            StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::Lookahead,
                true,
                false,
                false,
                if large_clauses { 6 } else { 0 },
                25,
                true,
                true,
            ),
            14,
        ),
        named(
            "superposition/t1_kbo_max_neg",
            StrategySpec::tier1(
                OrderingKind::Kbo,
                LitSelection::MaxNegative,
                true,
                false,
                false,
                0,
                20,
                false,
                false,
            ),
            14,
        ),
        named(
            "superposition/t1_lpo_unfocused",
            StrategySpec::tier1(
                OrderingKind::Lpo,
                LitSelection::Maximal,
                false,
                true,
                false,
                0,
                20,
                false,
                false,
            ),
            10,
        ),
    ]
}

/// Build a problem-class-specialized Tier-2 portfolio (`Large`, `Fne`, `EqHeavy`, `FeqDisj`)
/// with diverse precedences (`DefWeighted`, `InvFreq`, `Frequency`, `Arity`, `InvArity`, `ConstMax`),
/// `AllNegative` selection, tight SInE (`sgt=4..8, tol=1.0..1.5, sd=2`), `s2a` soft SInE,
/// custom AWR ratios, and cost-normalized work charging.
pub(super) fn tier2(
    inputs: &[cnf::RawInputClause],
    base_surviving: &[usize],
    large_clauses: bool,
    focus_split: bool,
) -> Vec<NamedStrategy> {
    let mut eq_clauses = 0usize;
    let mut eq_units = 0usize;
    for &idx in base_surviving {
        let lits = &inputs[idx].lits;
        if lits.iter().any(|l| matches!(l.atom, FoAtom::Eq(_, _))) {
            eq_clauses += 1;
            if lits.len() == 1 {
                eq_units += 1;
            }
        }
    }
    let has_eq = eq_clauses > 0;
    let pure_eq_cnf = base_surviving.len() <= 256
        && eq_units as u128 * 100 >= base_surviving.len().max(1) as u128 * 75;
    let t2_base = StrategySpec {
        ordering: OrderingKind::Kbo,
        lit_sel: LitSelection::Lookahead,
        goal_directed: true,
        prec_kind: SymPrecedenceKind::DefWeighted,
        prune_unused_funcs: true,
        sine_depth: 0,
        sine_tol_tenths: 20,
        sine_gen_threshold: 0,
        sine_min_clauses: 0,
        soft_sine: false,
        awr_age: 0,
        awr_weight: 0,
        sos: false,
        use_tgt: false,
        relaxed_dom: 0,
        cost_normalize: true,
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
    };

    if base_surviving.len() >= 96 && !pure_eq_cnf {
        // After the two set-of-support probes, try both KBO and LPO
        // before spending multiple rounds on variants of one ordering.
        // Each strategy retains its own weight under either scheduler.
        vec![
            named(
                "superposition/t2_large_sos_occ_ep",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    prec_kind: SymPrecedenceKind::Occurrence,
                    sine_depth: 2,
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 16,
                    sine_min_clauses: 64,
                    sos: true,
                    vampire_sine: true,
                    use_urr: true,
                    eq_proxy: if has_eq {
                        EqProxyMode::Rst
                    } else {
                        EqProxyMode::Off
                    },
                    ext_res: has_eq,
                    use_def_elim: true,
                    demand_choice: true,
                    ..t2_base
                },
                4,
            ),
            named(
                "superposition/t2_large_sos_def",
                StrategySpec {
                    lit_sel: LitSelection::BestNegEq,
                    sine_depth: 2,
                    sine_tol_tenths: 10,
                    sine_gen_threshold: 8,
                    sine_min_clauses: 64,
                    sos: true,
                    relaxed_dom: 1,
                    demand_choice: true,
                    nongoal_weight_tenths: 15,
                    ..t2_base
                },
                15,
            ),
            named(
                "superposition/t2_large_sine4_kbo",
                StrategySpec {
                    sine_depth: 4,
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 16,
                    sine_min_clauses: 64,
                    relaxed_dom: 1,
                    use_urr: true,
                    nongoal_weight_tenths: 15,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_large_avatar_lpo_s2a",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    soft_sine: true,
                    use_tgt: has_eq,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ext_res: has_eq,
                    use_def_elim: false,
                    use_general_split: true,
                    demand_choice: false,
                    nongoal_weight_tenths: 12,
                    sine_to_age: true,
                    pos_lit_split_queue: true,
                    ..t2_base
                },
                12,
            ),
            named(
                "superposition/t2_large_avatar_tgt",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    soft_sine: true,
                    use_tgt: true,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ext_res: has_eq,
                    use_general_split: true,
                    demand_choice: false,
                    nongoal_weight_tenths: 15,
                    ..t2_base
                },
                10,
            ),
            named(
                "superposition/t2_large_soft_tgt",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    soft_sine: true,
                    use_tgt: true,
                    ..t2_base
                },
                15,
            ),
            named(
                "superposition/t2_large_avatar_sine3",
                StrategySpec {
                    sine_depth: 3,
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 16,
                    sine_min_clauses: 64,
                    relaxed_dom: 2,
                    use_avatar: true,
                    vampire_sine: true,
                    use_urr: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    ordered_chaining: true,
                    demand_choice: true,
                    nongoal_weight_tenths: 20,
                    sine_to_age: true,
                    pos_lit_split_queue: false,
                    ..t2_base
                },
                14,
            ),
            named(
                "superposition/t2_large_lpo_arity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Arity,
                    sine_depth: 6,
                    sine_tol_tenths: 25,
                    sine_gen_threshold: 32,
                    sine_min_clauses: 64,
                    ..t2_base
                },
                8,
            ),
            named(
                "superposition/t2_large_allneg_freq",
                StrategySpec {
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::Frequency,
                    prune_unused_funcs: false,
                    soft_sine: true,
                    use_general_split: true,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_large_lpo_invarity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::InvArity,
                    prune_unused_funcs: false,
                    sine_depth: 5,
                    sine_tol_tenths: 20,
                    sine_gen_threshold: 24,
                    sine_min_clauses: 64,
                    awr_age: 1,
                    awr_weight: 1,
                    ..t2_base
                },
                7,
            ),
            named(
                "superposition/t2_large_avatar_nonskolem",
                StrategySpec {
                    lit_sel: LitSelection::MaximalNonSkolem,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    sine_depth: 2,
                    sine_tol_tenths: 12,
                    sine_gen_threshold: 8,
                    sine_min_clauses: 64,
                    demote_tseitin: true,
                    use_avatar: true,
                    ext_res: has_eq,
                    demand_choice: true,
                    ..t2_base
                },
                6,
            ),
        ]
    } else if !has_eq {
        // Pure non-equality FNE: all 5 Iter 18 passes (>=100% work) + 2 dedicated AVATAR passes!
        vec![
            named(
                "superposition/t2_fne_kbo_max",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    ..t2_base
                },
                20,
            ),
            named(
                "superposition/t2_fne_kbo_invfreq",
                StrategySpec {
                    prec_kind: SymPrecedenceKind::InvFreq,
                    relaxed_dom: 1,
                    use_urr: true,
                    use_def_elim: true,
                    demand_choice: true,
                    ..t2_base
                },
                17,
            ),
            named(
                "superposition/t2_fne_avatar_def",
                StrategySpec {
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    relaxed_dom: 2,
                    use_avatar: true,
                    use_general_split: true,
                    ordered_chaining: true,
                    ..t2_base
                },
                13,
            ),
            named(
                "superposition/t2_fne_allneg_invarity",
                StrategySpec {
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::InvArity,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 4,
                    use_urr: true,
                    use_general_split: true,
                    ..t2_base
                },
                15,
            ),
            named(
                "superposition/t2_fne_lpo_freq",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Frequency,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 3,
                    ..t2_base
                },
                14,
            ),
            named(
                "superposition/t2_fne_bestneg_constmax",
                StrategySpec {
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::ConstMax,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 2,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_fne_avatar_max",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    use_avatar: true,
                    ..t2_base
                },
                10,
            ),
        ]
    } else if eq_clauses as u128 * 100 >= base_surviving.len() as u128 * 60 {
        // Equality-heavy: all 6 Iter 18 passes (>=100% work) + 2 dedicated AVATAR passes!
        vec![
            named(
                "superposition/t2_eq_lpo_arity_tgt",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Arity,
                    awr_age: 1,
                    awr_weight: 5,
                    use_tgt: true,
                    ..t2_base
                },
                18,
            ),
            named(
                "superposition/t2_eq_kbo_tgt",
                StrategySpec {
                    awr_age: 1,
                    awr_weight: 8,
                    use_tgt: true,
                    relaxed_dom: 1,
                    ext_res: true,
                    ..t2_base
                },
                15,
            ),
            named(
                "superposition/t2_eq_avatar_tgt",
                StrategySpec {
                    use_tgt: true,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ext_res: true,
                    use_general_split: true,
                    ..t2_base
                },
                13,
            ),
            named(
                "superposition/t2_eq_sine3_tgt",
                StrategySpec {
                    sine_depth: 3,
                    sine_tol_tenths: 10,
                    sine_gen_threshold: 4,
                    sine_min_clauses: 16,
                    awr_age: 1,
                    awr_weight: 8,
                    use_tgt: true,
                    relaxed_dom: 1,
                    demote_tseitin: true,
                    ..t2_base
                },
                14,
            ),
            named(
                "superposition/t2_eq_bestneg_freq",
                StrategySpec {
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Frequency,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 6,
                    use_tgt: true,
                    use_def_elim: true,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_eq_lpo_invarity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::InvArity,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_eq_sos_constmax",
                StrategySpec {
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::ConstMax,
                    prune_unused_funcs: false,
                    sos: true,
                    use_tgt: true,
                    use_urr: true,
                    ext_res: true,
                    ..t2_base
                },
                8,
            ),
            named(
                "superposition/t2_eq_avatar_lpo",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::InvArity,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    relaxed_dom: 2,
                    use_avatar: true,
                    use_general_split: true,
                    ..t2_base
                },
                10,
            ),
        ]
    } else {
        // Mixed FEQ/Disjunctive: launch 4 orthogonal calculi simultaneously in Wave 1
        // (LPO Arity, LPO DefWeighted, KBO Lookahead DefWeighted, LPO Arity AVATAR) followed by
        // KBO AVATAR, MaximalNonSkolem AVATAR, tight SInE, Maximal, AllNegative, and LPO Frequency!
        vec![
            named(
                "superposition/t2_mix_lpo_arity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Arity,
                    awr_age: 1,
                    awr_weight: 5,
                    use_tgt: true,
                    relaxed_dom: 1,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_mix_lpo_def",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    relaxed_dom: 3,
                    demote_tseitin: true,
                    ..t2_base
                },
                11,
            ),
            named(
                "superposition/t2_mix_kbo_lookahead",
                StrategySpec {
                    sine_depth: if large_clauses { 4 } else { 0 },
                    sine_tol_tenths: 15,
                    relaxed_dom: 1,
                    ..t2_base
                },
                18,
            ),
            named(
                "superposition/t2_mix_avatar_lpo_arity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Arity,
                    awr_age: 1,
                    awr_weight: 5,
                    use_tgt: true,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ..t2_base
                },
                9,
            ),
            named(
                "superposition/t2_mix_avatar_kbo",
                StrategySpec {
                    sine_depth: if large_clauses { 4 } else { 0 },
                    sine_tol_tenths: 15,
                    relaxed_dom: 3,
                    use_avatar: true,
                    use_urr: true,
                    ext_res: true,
                    use_def_elim: true,
                    use_general_split: true,
                    ordered_chaining: true,
                    demand_choice: true,
                    ..t2_base
                },
                8,
            ),
            named(
                "superposition/t2_mix_avatar_kbo_r2",
                StrategySpec {
                    sine_depth: if large_clauses { 4 } else { 0 },
                    sine_tol_tenths: 15,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ..t2_base
                },
                // Local equalities often interact with several guarded
                // clauses. Let AVATAR finish a branch on the retry.
                if focus_split { 100 } else { 5 },
            ),
            named(
                "superposition/t2_mix_avatar_nonskolem",
                StrategySpec {
                    lit_sel: LitSelection::MaximalNonSkolem,
                    sine_depth: if large_clauses { 3 } else { 0 },
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 8,
                    sine_min_clauses: 64,
                    use_avatar: true,
                    demote_tseitin: true,
                    ext_res: true,
                    demand_choice: true,
                    ..t2_base
                },
                9,
            ),
            named(
                "superposition/t2_mix_avatar_lpo_allneg",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::InvFreq,
                    sine_depth: if large_clauses { 3 } else { 0 },
                    sine_tol_tenths: 12,
                    use_avatar: true,
                    ..t2_base
                },
                5,
            ),
            named(
                "superposition/t2_mix_sine2_kbo",
                StrategySpec {
                    sine_depth: 2,
                    sine_tol_tenths: 10,
                    sine_gen_threshold: 4,
                    sine_min_clauses: 16,
                    relaxed_dom: 1,
                    use_urr: true,
                    ext_res: true,
                    use_def_elim: true,
                    demand_choice: true,
                    ..t2_base
                },
                6,
            ),
            named(
                "superposition/t2_mix_kbo_max_tgt",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    sine_depth: if large_clauses { 6 } else { 0 },
                    sine_tol_tenths: 20,
                    use_tgt: true,
                    ..t2_base
                },
                6,
            ),
            named(
                "superposition/t2_mix_allneg_constmax",
                StrategySpec {
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::ConstMax,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 3,
                    use_urr: true,
                    use_general_split: true,
                    ..t2_base
                },
                6,
            ),
            named(
                "superposition/t2_mix_lpo_freq",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::Frequency,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    ..t2_base
                },
                6,
            ),
        ]
    }
}

/// Deep coherent Tier-3 portfolio modeled on Vampire's LTB/CASC champions:
/// combines Set-of-Support (`sos=on`), Equality Proxy (`eq_proxy=true`), in-loop URR (`use_urr=true`),
/// Extensionality Resolution (`ext_res=true`), `Occurrence`/`InvArity` precedences,
/// and `AVATAR + SoS` alongside deep KBO/LPO superposition with LRS, FSD, and non-ground AVATAR.
pub(super) fn tier3(
    inputs: &[cnf::RawInputClause],
    base_surviving: &[usize],
    large_clauses: bool,
    focus_support: bool,
) -> Vec<NamedStrategy> {
    let mut eq_clauses = 0usize;
    let mut eq_units = 0usize;
    for &idx in base_surviving {
        let lits = &inputs[idx].lits;
        if lits.iter().any(|l| matches!(l.atom, FoAtom::Eq(_, _))) {
            eq_clauses += 1;
            if lits.len() == 1 {
                eq_units += 1;
            }
        }
    }
    let has_eq = eq_clauses > 0;
    let pure_eq_cnf = base_surviving.len() <= 256
        && eq_units as u128 * 100 >= base_surviving.len().max(1) as u128 * 75;
    let base = StrategySpec {
        ordering: OrderingKind::Kbo,
        lit_sel: LitSelection::Lookahead,
        goal_directed: true,
        prec_kind: SymPrecedenceKind::DefWeighted,
        prune_unused_funcs: true,
        sine_depth: 0,
        sine_tol_tenths: 20,
        sine_gen_threshold: 0,
        sine_min_clauses: 0,
        soft_sine: false,
        awr_age: 0,
        awr_weight: 0,
        sos: false,
        use_tgt: false,
        relaxed_dom: 0,
        cost_normalize: true,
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
    };
    if base_surviving.len() >= 96 && !pure_eq_cnf {
        vec![
            // Wave 1: Vampire HH4 #1 (ep=RST + SoS + URR + Occurrence + DefElim) & ISA #1 (SoS + sd=2, st=3.0 + InvArity + URR)
            named(
                "superposition/t3_large_sos_occ_ep",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    prec_kind: SymPrecedenceKind::Occurrence,
                    sine_depth: 1,
                    sine_tol_tenths: 50,
                    sine_gen_threshold: 16,
                    sine_min_clauses: 64,
                    sos: false,
                    vampire_sine: true,
                    use_urr: true,
                    eq_proxy: if has_eq {
                        EqProxyMode::Rst
                    } else {
                        EqProxyMode::Off
                    },
                    ext_res: has_eq,
                    use_def_elim: true,
                    demand_choice: true,
                    nongoal_weight_tenths: 15,
                    ..base
                },
                8,
            ),
            named(
                "superposition/t3_large_sos_invarity",
                StrategySpec {
                    lit_sel: LitSelection::MaxNegative,
                    prec_kind: SymPrecedenceKind::InvArity,
                    sine_depth: 2,
                    sine_tol_tenths: 30,
                    sine_gen_threshold: 24,
                    sine_min_clauses: 64,
                    sos: true,
                    vampire_sine: true,
                    use_urr: true,
                    ext_res: has_eq,
                    ..base
                },
                // On a local retry, let one goal-directed search mature
                // instead of dividing all work into short independent runs.
                if focus_support { 100 } else { 7 },
            ),
            // Wave 2: Deep KBO AVATAR + SInE + URR + ExtRes (both general & plsq variants) &
            // LPO BestNegEq AVATAR + SoftSInE (`s2a`, `use_def_elim: false`, `nongoal_weight: 1.5`)
            named(
                "superposition/t3_large_avatar_sine2",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    sine_depth: 3,
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 24,
                    sine_min_clauses: 64,
                    relaxed_dom: 2,
                    use_avatar: true,
                    vampire_sine: true,
                    use_urr: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    ordered_chaining: true,
                    demand_choice: true,
                    nongoal_weight_tenths: 15,
                    ..base
                },
                10,
            ),
            named(
                "superposition/t3_large_avatar_sine2_plsq",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    sine_depth: 3,
                    sine_tol_tenths: 15,
                    sine_gen_threshold: 24,
                    sine_min_clauses: 64,
                    relaxed_dom: 2,
                    use_avatar: true,
                    vampire_sine: true,
                    use_urr: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    ordered_chaining: true,
                    demand_choice: true,
                    nongoal_weight_tenths: 15,
                    sine_to_age: true,
                    pos_lit_split_queue: true,
                    ..base
                },
                10,
            ),
            named(
                "superposition/t3_large_avatar_lpo_s2a",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    soft_sine: true,
                    use_tgt: has_eq,
                    awr_age: 1,
                    awr_weight: 4,
                    relaxed_dom: 2,
                    use_avatar: true,
                    ext_res: has_eq,
                    use_def_elim: false,
                    use_general_split: true,
                    demand_choice: false,
                    nongoal_weight_tenths: 15,
                    sine_to_age: true,
                    pos_lit_split_queue: true,
                    pos_lit_split_cutoff: 0,
                    sine_level_split_queue: true,
                    ho_split_queue: true,
                    ..base
                },
                11,
            ),
            // Wave 3: Vampire MZR #1 (SoS + sd=2, st=1.2 + InvArity + awr=1:8 + RareNeg + DefElim) &
            // Maximal + SoftSInE + TGT + AVATAR + DefElim
            named(
                "superposition/t3_large_sos_mzr",
                StrategySpec {
                    lit_sel: LitSelection::RareNeg,
                    prec_kind: SymPrecedenceKind::InvArity,
                    sine_depth: 2,
                    sine_tol_tenths: 12,
                    sine_gen_threshold: 12,
                    sine_min_clauses: 64,
                    awr_age: 1,
                    awr_weight: 8,
                    sos: true,
                    vampire_sine: true,
                    use_urr: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    demand_choice: true,
                    nongoal_weight_tenths: 20,
                    ..base
                },
                7,
            ),
            named(
                "superposition/t3_large_avatar_max_tgt",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    sine_depth: 0,
                    soft_sine: true,
                    use_tgt: has_eq,
                    use_avatar: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    use_general_split: true,
                    nongoal_weight_tenths: 20,
                    ..base
                },
                9,
            ),
            // Wave 4: Vampire HLL/NBG champion (AVATAR + SoS + ep=R + ExtRes + URR),
            // KBO AllNegative Frequency SoftSInE URR TGT & AVATAR LPO ep=R
            named(
                "superposition/t3_large_avatar_sos",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    prec_kind: SymPrecedenceKind::InvArity,
                    sine_depth: 1,
                    sine_tol_tenths: 12,
                    sine_gen_threshold: 16,
                    sine_min_clauses: 64,
                    sos: true,
                    use_avatar: true,
                    vampire_sine: true,
                    use_urr: true,
                    eq_proxy: if has_eq {
                        EqProxyMode::R
                    } else {
                        EqProxyMode::Off
                    },
                    ext_res: has_eq,
                    nongoal_weight_tenths: 15,
                    ..base
                },
                6,
            ),
            named(
                "superposition/t3_large_allneg_freq",
                StrategySpec {
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::Frequency,
                    prune_unused_funcs: false,
                    soft_sine: true,
                    use_tgt: has_eq,
                    awr_age: 1,
                    awr_weight: 8,
                    use_urr: true,
                    ext_res: has_eq,
                    use_general_split: true,
                    nongoal_weight_tenths: 15,
                    ..base
                },
                7,
            ),
            named(
                "superposition/t3_large_avatar_lpo_epr",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::MaxNegative,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    soft_sine: true,
                    awr_age: 1,
                    awr_weight: 8,
                    use_avatar: true,
                    eq_proxy: if has_eq {
                        EqProxyMode::R
                    } else {
                        EqProxyMode::Off
                    },
                    ext_res: has_eq,
                    use_def_elim: true,
                    use_general_split: true,
                    nongoal_weight_tenths: 15,
                    ..base
                },
                5,
            ),
            // Wave 5: MaximalNonSkolem DefWeighted AVATAR + tight strict SInE + ExtRes &
            // Full Unfiltered LPO Maximal Occurrence
            named(
                "superposition/t3_large_avatar_nonskolem",
                StrategySpec {
                    lit_sel: LitSelection::MaximalNonSkolem,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    sine_depth: 3,
                    sine_tol_tenths: 12,
                    sine_gen_threshold: 8,
                    sine_min_clauses: 64,
                    demote_tseitin: true,
                    use_avatar: true,
                    ext_res: has_eq,
                    ..base
                },
                6,
            ),
            named(
                "superposition/t3_large_lpo_occ",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::Occurrence,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 2,
                    ext_res: has_eq,
                    ..base
                },
                6,
            ),
        ]
    } else {
        let eq_clauses = base_surviving
            .iter()
            .filter(|&&idx| {
                inputs[idx]
                    .lits
                    .iter()
                    .any(|l| matches!(l.atom, FoAtom::Eq(_, _)))
            })
            .count();
        let eq_heavy = eq_clauses * 4 >= base_surviving.len().max(1) * 3;
        let use_av = !eq_heavy;
        vec![
            named(
                "superposition/t3_compact_avatar_kbo",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    sine_depth: if large_clauses { 4 } else { 0 },
                    sine_tol_tenths: 15,
                    use_tgt: has_eq,
                    relaxed_dom: 2,
                    use_avatar: true,
                    use_urr: true,
                    ext_res: has_eq,
                    use_def_elim: true,
                    ordered_chaining: true,
                    demand_choice: true,
                    ..base
                },
                15,
            ),
            named(
                "superposition/t3_compact_lpo_arity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::BestNegEq,
                    prec_kind: SymPrecedenceKind::Arity,
                    awr_age: 1,
                    awr_weight: 4,
                    use_tgt: has_eq,
                    use_avatar: use_av,
                    ext_res: has_eq,
                    use_def_elim: false,
                    demand_choice: true,
                    ..base
                },
                14,
            ),
            named(
                "superposition/t3_compact_sos_occ",
                StrategySpec {
                    lit_sel: LitSelection::Lookahead,
                    prec_kind: SymPrecedenceKind::Occurrence,
                    sos: true,
                    use_urr: true,
                    eq_proxy: if has_eq {
                        EqProxyMode::Rst
                    } else {
                        EqProxyMode::Off
                    },
                    ext_res: has_eq,
                    use_def_elim: true,
                    ..base
                },
                13,
            ),
            named(
                "superposition/t3_compact_kbo_max_invfreq",
                StrategySpec {
                    lit_sel: LitSelection::Maximal,
                    prec_kind: SymPrecedenceKind::InvFreq,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 2,
                    use_tgt: has_eq,
                    use_urr: true,
                    ext_res: has_eq,
                    demand_choice: true,
                    ..base
                },
                13,
            ),
            named(
                "superposition/t3_compact_allneg_constmax",
                StrategySpec {
                    lit_sel: LitSelection::AllNegative,
                    prec_kind: SymPrecedenceKind::ConstMax,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 5,
                    use_avatar: use_av,
                    ext_res: has_eq,
                    use_general_split: true,
                    ..base
                },
                12,
            ),
            named(
                "superposition/t3_compact_nonskolem_freq",
                StrategySpec {
                    lit_sel: LitSelection::MaximalNonSkolem,
                    prec_kind: SymPrecedenceKind::DefWeighted,
                    sine_depth: if large_clauses { 3 } else { 0 },
                    sine_tol_tenths: 12,
                    sine_gen_threshold: 8,
                    sine_min_clauses: 64,
                    demote_tseitin: true,
                    use_avatar: use_av,
                    ext_res: has_eq,
                    ..base
                },
                11,
            ),
            named(
                "superposition/t3_compact_lpo_invarity",
                StrategySpec {
                    ordering: OrderingKind::Lpo,
                    lit_sel: LitSelection::Maximal,
                    goal_directed: false,
                    prec_kind: SymPrecedenceKind::InvArity,
                    prune_unused_funcs: false,
                    awr_age: 1,
                    awr_weight: 1,
                    ext_res: has_eq,
                    ..base
                },
                11,
            ),
            named(
                "superposition/t3_compact_tail_eq_or_sos",
                if eq_heavy {
                    StrategySpec {
                        ordering: OrderingKind::Lpo,
                        lit_sel: LitSelection::BestNegEq,
                        prec_kind: SymPrecedenceKind::ConstMax,
                        prune_unused_funcs: false,
                        awr_age: 1,
                        awr_weight: 3,
                        use_tgt: true,
                        use_urr: true,
                        ext_res: true,
                        ..base
                    }
                } else {
                    StrategySpec {
                        lit_sel: LitSelection::Lookahead,
                        prec_kind: SymPrecedenceKind::Occurrence,
                        sos: true,
                        relaxed_dom: 1,
                        use_avatar: true,
                        use_urr: true,
                        ext_res: has_eq,
                        use_def_elim: true,
                        ..base
                    }
                },
                11,
            ),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource, RawInputClause};
    use crate::engines::superposition::term::{FoLit, FoTerm, SymId};
    use std::collections::BTreeSet;
    use std::sync::Arc;

    fn dummy_clause(eq: bool) -> RawInputClause {
        let atom = if eq {
            FoAtom::Eq(FoTerm::constant(SymId(1)), FoTerm::constant(SymId(2)))
        } else {
            FoAtom::pred(SymId(1), [])
        };
        RawInputClause {
            lits: vec![FoLit {
                positive: true,
                atom,
            }],
            meta: InputClauseMeta {
                source: InputSource::Hyp(0),
                root_source: InputSource::Hyp(0),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            },
        }
    }

    fn assert_unique_prefixed(list: &[NamedStrategy]) {
        assert!(!list.is_empty());
        let mut seen = BTreeSet::new();
        for ns in list {
            assert!(ns.name.starts_with("superposition/"), "bad name {}", ns.name);
            assert!(seen.insert(ns.name), "duplicate strategy name {}", ns.name);
            assert!(ns.weight > 0);
        }
    }

    #[test]
    fn all_tier_portfolios_have_unique_stable_names() {
        assert_unique_prefixed(&tier1(false));
        assert_unique_prefixed(&tier1(true));
        let large_inputs = vec![dummy_clause(true); 100];
        let large_idx: Vec<usize> = (0..100).collect();
        let fne_inputs = vec![dummy_clause(false); 16];
        let eq_inputs = vec![dummy_clause(true); 16];
        let mut mix_inputs = vec![dummy_clause(false); 12];
        mix_inputs.extend(vec![dummy_clause(true); 4]);
        let small_idx: Vec<usize> = (0..16).collect();
        assert_unique_prefixed(&tier2(&large_inputs, &large_idx, true, false));
        assert_unique_prefixed(&tier2(&fne_inputs, &small_idx, false, false));
        assert_unique_prefixed(&tier2(&eq_inputs, &small_idx, false, false));
        assert_unique_prefixed(&tier2(&mix_inputs, &small_idx, false, false));
        assert_unique_prefixed(&tier2(&mix_inputs, &small_idx, false, true));
        assert_unique_prefixed(&tier3(&large_inputs, &large_idx, true, false));
        assert_unique_prefixed(&tier3(&large_inputs, &large_idx, true, true));
        assert_unique_prefixed(&tier3(&eq_inputs, &small_idx, false, false));
        assert_unique_prefixed(&tier3(&mix_inputs, &small_idx, false, false));
    }
}
