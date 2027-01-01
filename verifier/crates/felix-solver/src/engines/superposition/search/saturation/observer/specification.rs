//! Preserve actual settings, including inherited defaults and SInE options.
use crate::engines::superposition::{
    ordering::{LitSelection, OrderingKind, SymPrecedenceKind},
    search::{EqProxyMode, StrategySpec},
};
use crate::workload::clauses::{
    Parameter::{Count, Flag, Name},
    Specification,
};

pub(super) fn encode(spec: StrategySpec) -> Specification {
    let order = match spec.ordering {
        OrderingKind::Kbo => "kbo",
        OrderingKind::Lpo => "lpo",
    };
    let selection = match spec.lit_sel {
        LitSelection::Maximal => "maximal",
        LitSelection::MaxNegative => "max_negative",
        LitSelection::BestNegEq => "best_neg_eq",
        LitSelection::Lookahead => "lookahead",
        LitSelection::AllNegative => "all_negative",
        LitSelection::MaximalNonSkolem => "maximal_non_skolem",
        LitSelection::RareNeg => "rare_neg",
    };
    let precedence = match spec.prec_kind {
        SymPrecedenceKind::DefWeighted => "definition_weighted",
        SymPrecedenceKind::InvFreq => "inverse_frequency",
        SymPrecedenceKind::Frequency => "frequency",
        SymPrecedenceKind::Arity => "arity",
        SymPrecedenceKind::InvArity => "inverse_arity",
        SymPrecedenceKind::ConstMax => "constant_max",
        SymPrecedenceKind::Occurrence => "occurrence",
        SymPrecedenceKind::UnaryFirst => "unary_first",
    };
    let eq_proxy = match spec.eq_proxy {
        EqProxyMode::Off => "off",
        EqProxyMode::R => "r",
        EqProxyMode::Rst => "rst",
    };
    Specification(vec![
        ("ordering", Name(order)),
        ("lit_sel", Name(selection)),
        ("prec_kind", Name(precedence)),
        ("goal_directed", Flag(spec.goal_directed)),
        ("prune_unused_funcs", Flag(spec.prune_unused_funcs)),
        ("sine_depth", Count(spec.sine_depth.into())),
        ("sine_tol_tenths", Count(spec.sine_tol_tenths.into())),
        (
            "sine_gen_threshold",
            Count(spec.sine_gen_threshold as usize),
        ),
        ("sine_min_clauses", Count(spec.sine_min_clauses)),
        ("soft_sine", Flag(spec.soft_sine)),
        ("awr_age", Count(spec.awr_age.into())),
        ("awr_weight", Count(spec.awr_weight.into())),
        ("sos", Flag(spec.sos)),
        ("use_tgt", Flag(spec.use_tgt)),
        ("relaxed_dom", Count(spec.relaxed_dom.into())),
        ("cost_normalize", Flag(spec.cost_normalize)),
        ("use_avatar", Flag(spec.use_avatar)),
        ("vampire_sine", Flag(spec.vampire_sine)),
        ("demote_tseitin", Flag(spec.demote_tseitin)),
        ("cap_ground_defs", Flag(spec.cap_ground_defs)),
        ("use_urr", Flag(spec.use_urr)),
        ("eq_proxy", Name(eq_proxy)),
        ("ext_res", Flag(spec.ext_res)),
        ("use_def_elim", Flag(spec.use_def_elim)),
        ("sine_to_age", Flag(spec.sine_to_age)),
        ("pos_lit_split_queue", Flag(spec.pos_lit_split_queue)),
        ("pos_lit_split_cutoff", Count(spec.pos_lit_split_cutoff.into())),
        ("sine_level_split_queue", Flag(spec.sine_level_split_queue)),
        ("ho_split_queue", Flag(spec.ho_split_queue)),
    ])
}
