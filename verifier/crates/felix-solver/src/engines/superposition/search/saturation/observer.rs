//! Side channel for workload runs. No queue mutation or compatibility with
//! proof reconstruction is required. One pending row spans a selection and
//! all of its consequences up to the next selection or the end of the pass.
use super::super::super::calculus::{ClauseArena, StepOrigin};
use super::features::candidate;
use super::{ClauseId, End, Pass, Queue};
use crate::workload::clauses::{self, Row, Sampling, Strategy};
use std::collections::HashSet;
mod specification;
#[cfg(test)]
mod tests;

pub(super) struct Observer {
    sampling: Sampling,
    room: usize,
    truncated: bool,
    strategy: Strategy,
    rows: Vec<Row>,
    pending: Option<(Row, usize)>,
}

impl Observer {
    pub(super) fn start(pass: &Pass<'_>, input_count: usize, avatar: bool) -> Option<Self> {
        let (sampling, room) = clauses::sampling()?;
        Some(Self {
            sampling,
            room,
            truncated: false,
            strategy: Strategy {
                index: 0,
                engine: if avatar {
                    "superposition_avatar"
                } else {
                    "superposition"
                },
                tier: usize::from(pass.tier),
                input_count,
                cap: pass.work.cap,
                clause_limit: pass.max_retained,
                specification: specification::encode(pass.policy.strategy),
                work: 0,
                generated: 0,
                selections: 0,
                result: "running",
                used_clauses: Vec::new(),
            },
            rows: Vec::new(),
            pending: None,
        })
    }

    pub(super) fn selected(
        &mut self,
        pass: &Pass<'_>,
        id: ClauseId,
        default: ClauseId,
        queue: Queue,
        step: usize,
    ) {
        self.flush(pass, "continue");
        self.strategy.selections = self.strategy.selections.saturating_add(1);
        let Sampling {
            every,
            limit,
            alternatives,
        } = self.sampling;
        if limit == 0 || every == 0 || !step.is_multiple_of(every) {
            return;
        }
        if self.rows.len() >= self.room {
            self.truncated = true;
            return;
        }
        let residence = &pass.live.residence;
        // select() has removed exactly one passive ticket and reserved the
        // given slot. Report the logical queue sizes just BEFORE selection.
        let passive = residence.passive_count() + 1;
        let active = residence.retained() - passive;
        let describe = |id| candidate(id, pass.arena.get(id));
        let row = Row {
            strategy: 0,
            step,
            queue: queue.name(),
            active,
            passive,
            work_before: pass.work.used,
            work: 0,
            generated: 0,
            given: describe(id),
            // A redirected choice is the new given. Retain the original
            // first choice in the sample even if its age is outside the prefix.
            alternatives: (default != id)
                .then_some(default)
                .into_iter()
                .chain(residence.alternatives(default, usize::MAX))
                .take(alternatives)
                .map(describe)
                .collect(),
            activated: None,
            result: "pending",
        };
        self.pending = Some((row, pass.generated));
    }

    pub(super) fn activated(&mut self, id: ClauseId) {
        if let Some((row, _)) = &mut self.pending {
            row.activated = Some(id.0);
        }
    }

    fn flush(&mut self, pass: &Pass<'_>, result: &'static str) {
        if let Some((mut row, before)) = self.pending.take() {
            row.work = pass.work.used.saturating_sub(row.work_before);
            row.generated = pass.generated.saturating_sub(before);
            row.result = result;
            self.rows.push(row);
        }
    }

    pub(super) fn finish(mut self, pass: &Pass<'_>, end: &Result<(), End>) {
        let result = match end {
            Ok(()) if pass.complete => "saturated",
            Ok(()) => "partial",
            Err(End::Work) => "budget",
            Err(End::Limit) => "clause_limit",
            // A raw empty clause still requires independent reconstruction.
            Err(End::Refuted(empty_clause)) => {
                self.strategy.used_clauses = collect_used_clauses(&pass.arena, *empty_clause);
                "refutation_candidate"
            }
        };
        self.flush(pass, result);
        self.strategy.work = pass.work.used;
        self.strategy.generated = pass.generated;
        self.strategy.result = result;
        clauses::record(self.strategy, self.rows, self.truncated);
    }
}

/// Collect sorted unique arena `ClauseId`s reachable backwards from `empty_clause`
/// through `StepOrigin` links for offline ENIGMA clause-selection supervision.
fn collect_used_clauses(arena: &ClauseArena, empty_clause: ClauseId) -> Vec<u32> {
    let mut visited = HashSet::new();
    let mut stack = vec![empty_clause];
    while let Some(cid) = stack.pop() {
        if (cid.0 as usize) >= arena.len() || !visited.insert(cid.0) {
            continue;
        }
        match &arena.get(cid).origin {
            StepOrigin::Input(_)
            | StepOrigin::GroundEufLemma
            | StepOrigin::DynamicAlias
            | StepOrigin::LiftGuardAssume { .. }
            | StepOrigin::AvatarAssume
            | StepOrigin::AvatarAssumeComp { .. } => {}
            StepOrigin::DedupLit { parent, .. }
            | StepOrigin::Factoring { parent, .. }
            | StepOrigin::EqualityResolution { parent, .. }
            | StepOrigin::EqualityFactoring { parent, .. }
            | StepOrigin::AvatarSplit { parent, .. }
            | StepOrigin::FoolParamod { parent, .. }
            | StepOrigin::ArgCong { parent, .. }
            | StepOrigin::BoolEqSimp { parent, .. }
            | StepOrigin::BoolEqExpand { parent, .. }
            | StepOrigin::BoolUnitToEq { parent, .. }
            | StepOrigin::BoolNarrow { parent, .. }
            | StepOrigin::BoolHoist { parent, .. }
            | StepOrigin::BoolPropExpand { parent, .. }
            | StepOrigin::EtaReduce { parent, .. }
            | StepOrigin::PosExt { parent, .. }
            | StepOrigin::NegExt { parent, .. }
            | StepOrigin::GroundInstance { parent, .. } => stack.push(*parent),
            StepOrigin::HoBetaSubst(data) => stack.push(data.parent),
            StepOrigin::LeibnizElim(data) => stack.push(data.parent),
            StepOrigin::PosPredExt { fwd, bwd, .. } => {
                stack.push(*fwd);
                stack.push(*bwd);
            }
            StepOrigin::AvatarExport { inner, .. } => stack.push(*inner),
            StepOrigin::UniversalLift { inner_root, .. } => stack.push(*inner_root),
            StepOrigin::Resolution { c1, c2, .. } => {
                stack.push(*c1);
                stack.push(*c2);
            }
            StepOrigin::Superposition { eq_c, target_c, .. }
            | StepOrigin::Demodulation { eq_c, target_c, .. }
            | StepOrigin::LambdaSup { eq_c, target_c, .. } => {
                stack.push(*eq_c);
                stack.push(*target_c);
            }
            StepOrigin::UnitPredDiseq { pos_c, neg_c, .. } => {
                stack.push(*pos_c);
                stack.push(*neg_c);
            }
            StepOrigin::UnitCut { parent, cuts } => {
                stack.push(*parent);
                for &(_, u_cid, ..) in cuts {
                    stack.push(u_cid);
                }
            }
            StepOrigin::SatChain { steps, conflict } => {
                stack.push(*conflict);
                for &(_, step_cid) in steps {
                    stack.push(step_cid);
                }
            }
            StepOrigin::DirectGuardStrip {
                parent,
                guard_units,
                ..
            } => {
                stack.push(*parent);
                for &u_cid in guard_units {
                    stack.push(u_cid);
                }
            }
        }
    }
    let mut out: Vec<u32> = visited.into_iter().collect();
    out.sort_unstable();
    out
}
