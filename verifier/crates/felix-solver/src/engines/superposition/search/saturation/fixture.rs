//! Build a real saturation context for transition tests without invoking
//! the portfolio. All IDs allocated by these tests belong to its proof arena.
#[cfg(any(feature = "workload", feature = "guidance"))]
pub(crate) mod replay;
use super::*;
use crate::engines::superposition::{
    calculus::StepOrigin,
    ordering::{LitSelection, OrderingKind},
    term::{FoLit, SymId, SymTable},
};
use crate::SolverBudget;
use felix_core::CanonicalTerm;

pub(crate) fn fixture(avatar: bool, retained: usize, run: impl FnOnce(&mut Pass<'_>)) {
    let mut symbols = SymTable::new();
    for i in 1..=1024u32 {
        symbols.intern(CanonicalTerm::Global(i), 0);
    }
    let table = symbols.snapshot_meta();
    let mut budget = BudgetTracker::new_tier2(SolverBudget {
        max_work: 8192,
        max_clauses: retained,
        ..Default::default()
    });
    let mut strategy = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Maximal,
        false,
        false,
        false,
        0,
        0,
        false,
        false,
    );
    strategy.use_avatar = avatar;
    let analysis = ProblemAnalysis::compute(&[], &table);
    let precedence = SymPrecedence::by_kind(
        strategy.prec_kind,
        &table,
        &analysis.sym_freqs,
        &analysis.is_pred,
        &[],
        true,
        false,
        false,
    );
    let skolem = vec![false; table.len()];
    let def_elim_protected = vec![false; table.len()];
    let cc_safe: Vec<_> = (0..table.len())
        .map(|i| table.is_cc_safe(SymId(i as u32)))
        .collect();
    let mut pass = Pass {
        policy: Selection {
            strategy,
            analysis,
            precedence,
            skolem: &skolem,
            def_elim_protected: &def_elim_protected,
            cc_safe: &cc_safe,
            is_original: &[],
            sym_sorts: Vec::new(),
            fool: None,
            arg_cong: &[],
            ho: table.ho_meta(),
            ho_cong_sources: &[],
            ho_type_guard_sources: &[],
            tier2: true,
            deep: false,
        },
        penalize: false,
        complete: true,
        #[cfg(feature = "workload")]
        tier: 2,
        max_weight: 128,
        lrs_max_weight: 128,
        lrs_grace_until: 0,
        step: 0,
        max_length: 24,
        max_retained: retained,
        max_arena: 65536,
        live: LiveSet::default(),
        exhaust: super::super::exhaust::ExhaustIndex::default(),
        opaque_witness_heads: Vec::new(),
        skolem_free_term: Vec::new(),
        base_sym_count: table.len(),
        dynamic_alias_map: HashMap::new(),
        dynamic_pred_ctx_map: HashMap::new(),
        dynamic_lam_map: HashMap::new(),
        active_flex_clauses: Vec::new(),
        rev_ho_emitted: 0,
        arena: ClauseArena::new(),
        work: Work {
            cap: budget.remaining_work(),
            budget: &mut budget,
            used: 0,
        },
        generated: 0,
        simplified: 0,
        checks: 0,
        #[cfg(feature = "guidance")]
        neural_confirmed: false,
        #[cfg(feature = "guidance")]
        neural_disabled: false,
        #[cfg(feature = "guidance")]
        neural_abstains: 0,
    };
    run(&mut pass)
}

pub(crate) fn literal(n: u32) -> FoLit {
    FoLit {
        positive: true,
        atom: FoAtom::pred(SymId(n), []),
    }
}

impl Pass<'_> {
    pub(crate) fn unit(&mut self, n: u32) -> ClauseId {
        self.arena
            .alloc(vec![literal(n)], StepOrigin::GroundEufLemma, 0, 0)
    }
    pub(crate) fn seed_for_test(&mut self, id: ClauseId) {
        self.live.seed(id, &mut self.arena, &self.policy);
    }
    pub(crate) fn is_tier2_non_deep(&self) -> bool {
        self.policy.tier2 && !self.policy.deep
    }
    pub(crate) fn advance_plain_for_test(&mut self, id: ClauseId, age: u32) -> Derived {
        self.live
            .advance(
                id,
                &mut self.arena,
                &self.policy,
                age,
                self.max_arena,
                Mode::Plain {
                    cost_normalize: false,
                },
                Branch {
                    eligible: |_| true,
                    valid: |_| true,
                    forget: |_: ClauseId, _: &ClauseArena| {},
                },
                |_| true,
            )
            .unwrap()
    }
}
