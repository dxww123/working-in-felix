//! A single encoder for off-line observations and online clause ranking.
use super::ClauseId;
#[cfg(feature = "workload")]
use super::Queue;
use crate::clause_features::Candidate;
use crate::engines::superposition::{
    calculus::{FoClause, StepOrigin},
    cnf::InputSource,
};

mod syntax;
#[cfg(all(test, feature = "guidance"))]
mod tests;

#[cfg(feature = "workload")]
impl Queue {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Age => "age",
            Self::Weight => "weight",
            Self::Goal => "goal",
            Self::Horn => "horn",
            Self::SineClose => "sine_close",
            Self::FoOnly => "fo_only",
            #[cfg(feature = "guidance")]
            Self::Neural => "neural",
        }
    }
}

#[cfg(feature = "guidance")]
impl super::Pass<'_> {
    /// Batch-score newly enqueued passive clauses into `Residence`'s ENIGMA-style global
    /// neural priority queue (`Queue::Neural`).
    ///
    /// - Skips clauses exceeding `syntax::MAX_NODES` literals (leaving them in Age/Weight/Goal).
    /// - Zero callbacks when guidance is inactive, work is exhausted, or the advisor abstains.
    /// - Priority unit clauses only enter `neural` once the advisor confirms clause scoring
    ///   so schedule-only advisors leave unguided search bit-for-bit unchanged.
    pub(super) fn flush_neural_scores(&mut self, step: usize) {
        use crate::guidance::{self, ClauseRequest};
        const BATCH_SIZE: usize = 64;

        if !self.live.residence.has_unscored() {
            return;
        }
        let mut pending = self.live.residence.take_unscored();
        if self.neural_disabled
            || self.work.used >= self.work.cap
            || self.work.budget.remaining_work() == 0
            || !guidance::scores_clauses()
        {
            return;
        }

        let mut priority_waiting = Vec::new();
        pending.retain(|&(id, ticket, len, is_priority)| {
            if !self.live.residence.pending(ticket) {
                return false;
            }
            if is_priority {
                priority_waiting.push((id, ticket, len));
                return false;
            }
            self.arena.get(id).lits.len() <= syntax::MAX_NODES
        });

        let passive = self.live.residence.passive_count();
        let active = self.live.residence.retained().saturating_sub(passive);
        for chunk in pending.chunks(BATCH_SIZE) {
            if self.neural_disabled {
                break;
            }
            let candidates: Vec<_> = chunk
                .iter()
                .map(|&(id, _, _, _)| candidate(id, self.arena.get(id)))
                .collect();
            let scores = guidance::score_clauses(&ClauseRequest {
                step,
                queue: "neural",
                active,
                passive,
                work_before: self.work.used,
                candidates: &candidates,
            });
            match scores {
                Some(scores) => {
                    self.neural_confirmed = true;
                    self.neural_abstains = 0;
                    for (&(id, ticket, len, _), score) in chunk.iter().zip(scores) {
                        self.live
                            .residence
                            .cache_and_push_neural(id, ticket, len, score);
                    }
                }
                None => {
                    if !self.neural_confirmed && !self.live.residence.has_neural() {
                        self.neural_abstains = self.neural_abstains.saturating_add(1);
                        if self.neural_abstains >= 2 {
                            self.neural_disabled = true;
                            break;
                        }
                    }
                }
            }
        }

        if self.neural_confirmed {
            for (_, ticket, len) in priority_waiting {
                self.live.residence.push_neural(ticket, len, i32::MAX);
            }
        } else if !self.neural_disabled && pending.is_empty() {
            // Retain priority clauses until a non-priority clause confirms or disables neural scoring.
            for (id, ticket, len) in priority_waiting {
                if self.live.residence.pending(ticket) {
                    self.live
                        .residence
                        .buffer_unscored(id, ticket, len, true);
                }
            }
        }
    }
}

fn source(input: InputSource) -> (&'static str, Option<usize>) {
    match input {
        InputSource::Hyp(i) | InputSource::HypConj(i, _) => ("hypothesis", Some(i)),
        InputSource::Premise(i) | InputSource::PremiseConj(i, _) => ("premise", Some(i)),
        InputSource::TseitinPos(_) => ("tseitin_positive", None),
        InputSource::TseitinNeg(_) => ("tseitin_negative", None),
        InputSource::AliasDef => ("alias", None),
        InputSource::DerivedBinaryUnion(_) => ("binary_union", None),
        InputSource::DerivedSingleton(_) => ("singleton", None),
        InputSource::FoolAxiom(_) => ("fool_axiom", None),
        InputSource::BetaBridgePos(_) => ("beta_bridge_positive", None),
        InputSource::BetaBridgeNeg(_) => ("beta_bridge_negative", None),
        InputSource::GeneralSplitComp => ("general_split_comp", None),
    }
}

pub(super) fn candidate(id: ClauseId, clause: &FoClause) -> Candidate {
    use crate::engines::superposition::term::FoAtom;
    let (syntax, syntax_truncated) = syntax::encode(&clause.lits);
    let mut result = Candidate {
        id: id.0,
        origin: "input",
        slot: None,
        conjecture: false,
        parent_count: 0,
        parents: vec![],
        age: clause.age,
        distance: clause.deriv_dist,
        weight: clause.weight,
        literals: clause.lits.len(),
        syntax,
        syntax_truncated,
        positive: clause.lits.iter().filter(|l| l.positive).count(),
        equations: clause
            .lits
            .iter()
            .filter(|l| matches!(l.atom, FoAtom::Eq(..)))
            .count(),
    };
    let mut derived = |name: &'static str, parents: &[ClauseId]| {
        result.origin = name;
        result.parents.reserve_exact(2);
        result.parents.extend(parents.iter().map(|i| i.0));
        result.parent_count = parents.len();
    };
    match &clause.origin {
        StepOrigin::Input(meta) => {
            (result.origin, result.slot) = source(meta.source);
            result.conjecture = meta.is_conjecture;
        }
        StepOrigin::DedupLit { parent, .. } => derived("deduplicate", &[*parent]),
        StepOrigin::Resolution { c1, c2, .. } => derived("resolution", &[*c1, *c2]),
        StepOrigin::Factoring { parent, .. } => derived("factoring", &[*parent]),
        StepOrigin::EqualityResolution { parent, .. } => derived("equality_resolution", &[*parent]),
        StepOrigin::EqualityFactoring { parent, .. } => derived("equality_factoring", &[*parent]),
        StepOrigin::Superposition { eq_c, target_c, .. } => {
            derived("superposition", &[*eq_c, *target_c])
        }
        StepOrigin::Demodulation { eq_c, target_c, .. } => {
            derived("demodulation", &[*eq_c, *target_c])
        }
        StepOrigin::UnitCut { parent, cuts } => {
            derived("unit_cut", &[*parent]);
            if let Some((_, p, ..)) = cuts.first() {
                result.parents.push(p.0);
            }
            result.parent_count = cuts.len() + 1;
        }
        StepOrigin::GroundEufLemma => derived("ground_euf", &[]),
        StepOrigin::SatChain { steps, conflict } => {
            derived("sat_chain", &[*conflict]);
            if let Some((_, p)) = steps.first() {
                result.parents.push(p.0);
            }
            result.parent_count = steps.len() + 1;
        }
        StepOrigin::UnitPredDiseq { pos_c, neg_c, .. } => {
            derived("unit_predicate_disequality", &[*pos_c, *neg_c])
        }
        StepOrigin::AvatarAssume => derived("avatar_assume", &[]),
        StepOrigin::AvatarAssumeComp { .. } => derived("avatar_assume_comp", &[]),
        StepOrigin::AvatarSplit { parent, .. } => derived("avatar_split", &[*parent]),
        StepOrigin::AvatarExport { inner, .. } => derived("avatar_export", &[*inner]),
        StepOrigin::FoolParamod { parent, .. } => derived("fool_paramod", &[*parent]),
        StepOrigin::ArgCong { parent, .. } => derived("arg_cong", &[*parent]),
        StepOrigin::BoolEqSimp { parent, .. } => derived("bool_eq_simp", &[*parent]),
        StepOrigin::BoolEqExpand { parent, .. } => derived("bool_eq_expand", &[*parent]),
        StepOrigin::BoolUnitToEq { parent, .. } => derived("bool_unit_to_eq", &[*parent]),
        StepOrigin::BoolNarrow { parent, .. } => derived("bool_narrow", &[*parent]),
        StepOrigin::BoolHoist { parent, .. } => derived("bool_hoist", &[*parent]),
        StepOrigin::BoolPropExpand { parent, .. } => derived("bool_prop_expand", &[*parent]),
        StepOrigin::EtaReduce { parent, .. } => derived("eta_reduce", &[*parent]),
        StepOrigin::LambdaSup { eq_c, target_c, .. } => derived("lambda_sup", &[*eq_c, *target_c]),
        StepOrigin::HoBetaSubst(data) => derived("ho_beta_subst", &[data.parent]),
        StepOrigin::LeibnizElim(data) => derived("leibniz_elim", &[data.parent]),
        StepOrigin::PosExt { parent, .. } => derived("pos_ext", &[*parent]),
        StepOrigin::PosPredExt { fwd, bwd, .. } => derived("pos_pred_ext", &[*fwd, *bwd]),
        StepOrigin::NegExt { parent, .. } => derived("neg_ext", &[*parent]),
        StepOrigin::GroundInstance { parent, .. } => derived("ground_instance", &[*parent]),
        StepOrigin::DirectGuardStrip {
            parent,
            guard_units,
            ..
        } => {
            derived("direct_guard_strip", &[*parent]);
            if let Some(&u) = guard_units.first() {
                result.parents.push(u.0);
            }
            result.parent_count = guard_units.len() + 1;
        }
        StepOrigin::DynamicAlias => derived("dynamic_alias", &[]),
        StepOrigin::UniversalLift { inner_root, .. } => derived("universal_lift", &[*inner_root]),
        StepOrigin::LiftGuardAssume { .. } => derived("lift_guard_assume", &[]),
    }
    result
}
