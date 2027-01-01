//! One given-clause inference round shared by ordinary and AVATAR saturation.
//! The caller owns live slots, model changes and admission. This module owns
//! inference indices, partner order and the work charged for generated pairs.
mod chaining;
mod partners;
#[cfg(test)]
mod tests;
mod units;
mod urr_inloop;

use super::super::calculus::{
    arg_cong_inferences, binary_resolve_inferences, equality_factor_inferences,
    equality_resolve_inferences, fool_paramod_inferences, positive_factor_inferences,
    superpose_inferences, ClauseArena,
};
use super::super::ho_infer::{
    bool_conn_expand_inferences, bool_eq_expand_inferences, bool_hoist_inferences,
    bool_lit_to_eq_inferences, false_elim_and_bool_var_narrow_inferences,
    imitate_project_inferences, leibniz_elim_inferences, neg_ext_inferences,
    nested_eq_rw_inferences, pos_ext_inferences, prim_inst_inferences,
};
use super::super::ordering::{orient_eq, OrderingKind, SymPrecedence};
use super::super::term::{ClauseId, FoAtom, FoLit, FoTerm, FoolSyms, HoMeta, SymId, VarId};
use super::{AcTracker, ActiveEntry, EqProxyMode, MAX_DERIVED_PER_GIVEN};
use std::collections::HashMap;

pub(in crate::engines::superposition) use chaining::{
    detect_trans_axiom, ChainingIndex, RegisterAxiom,
};
pub(in crate::engines::superposition) use partners::InferenceIndex;
pub(in crate::engines::superposition) use units::UnitRules;
pub(in crate::engines::superposition) use urr_inloop::UrrIndex;

/// Choose the more specific (non-variable / heavier) side of `Eq(l, r)` for DTree indexing.
#[inline]
pub(super) fn eq_index_key<'a>(l: &'a FoTerm, r: &'a FoTerm) -> &'a FoTerm {
    if matches!(l, FoTerm::Var(_)) || (!matches!(r, FoTerm::Var(_)) && r.weight() > l.weight()) {
        r
    } else {
        l
    }
}

/// Recognize Vampire `er=filter`-style extensionality clauses (`X = Y ∨ R`, `2 <= len <= 5`,
/// unique positive `Var(x) = Var(y)` with `x != y`, both `x` and `y` occurring in `R`,
/// and no other literal of form `Var = Var` / `Var != Var` to exclude transitivity).
pub(in crate::engines::superposition) fn detect_extensionality_lit(
    lits: &[FoLit],
) -> Option<(usize, u16)> {
    if !(2..=5).contains(&lits.len()) {
        return None;
    }
    let mut found: Option<(usize, VarId, VarId)> = None;
    for (i, lit) in lits.iter().enumerate() {
        if let FoAtom::Eq(FoTerm::Var(x), FoTerm::Var(y)) = &lit.atom {
            if lit.positive && x != y {
                if found.is_some() {
                    return None;
                }
                found = Some((i, *x, *y));
            } else {
                return None;
            }
        }
    }
    let (idx, x, y) = found?;
    let mut seen_x = false;
    let mut seen_y = false;
    fn scan_term(t: &FoTerm, x: VarId, y: VarId, sx: &mut bool, sy: &mut bool) {
        match t {
            FoTerm::Var(v) => {
                if *v == x {
                    *sx = true;
                } else if *v == y {
                    *sy = true;
                }
            }
            FoTerm::App(_, args) => {
                for a in args {
                    scan_term(a, x, y, sx, sy);
                }
            }
        }
    }
    for (j, lit) in lits.iter().enumerate() {
        if j == idx {
            continue;
        }
        match &lit.atom {
            FoAtom::Pred(_, args) => {
                for a in args {
                    scan_term(a, x, y, &mut seen_x, &mut seen_y);
                }
            }
            FoAtom::Eq(l, r) => {
                scan_term(l, x, y, &mut seen_x, &mut seen_y);
                scan_term(r, x, y, &mut seen_x, &mut seen_y);
            }
        }
    }
    (seen_x && seen_y).then_some((idx, x.sort()))
}

#[derive(Clone, Copy)]
pub(in crate::engines::superposition) enum Mode {
    Plain { cost_normalize: bool },
    Avatar { cost_normalize: bool },
}

pub(in crate::engines::superposition) struct Round<'a> {
    pub(in crate::engines::superposition) given_slot: usize,
    pub(in crate::engines::superposition) active: &'a [ActiveEntry],
    pub(in crate::engines::superposition) alive: &'a [bool],
    pub(in crate::engines::superposition) ordering: OrderingKind,
    pub(in crate::engines::superposition) prec: &'a SymPrecedence,
    pub(in crate::engines::superposition) gen_age: u32,
    pub(in crate::engines::superposition) max_arena: usize,
    pub(in crate::engines::superposition) has_eq: bool,
    pub(in crate::engines::superposition) eq_proxy: EqProxyMode,
    pub(in crate::engines::superposition) deep: bool,
    pub(in crate::engines::superposition) sym_sorts: &'a [u16],
    pub(in crate::engines::superposition) fool: Option<FoolSyms>,
    pub(in crate::engines::superposition) arg_cong: &'a [(u16, SymId, u16)],
    pub(in crate::engines::superposition) ho: &'a HoMeta,
    pub(in crate::engines::superposition) mode: Mode,
}

#[derive(Debug, PartialEq, Eq)]
pub(in crate::engines::superposition) enum Stop {
    Arena,
    Work,
}

#[derive(Debug)]
pub(in crate::engines::superposition) struct Derived {
    pub(in crate::engines::superposition) clauses: Vec<ClauseId>,
    /// Active clauses simplified by backward demodulation (must bypass `derived` weight caps).
    pub(in crate::engines::superposition) simplified: Vec<ClauseId>,
    /// Whether any bounded inference cap (`MAX_DERIVED_PER_GIVEN`, `arg_cong` weight cap)
    /// truncated generation in this round (callers clear `pass.complete`).
    pub(in crate::engines::superposition) truncated: bool,
    /// Plain-mode early refutation from unary inferences, backward unit BSR (`simplified`),
    /// or indexed resolution. An empty AVATAR clause may still depend on branch assertions.
    pub(in crate::engines::superposition) empty: Option<ClauseId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    FromGiven,
    IntoGiven,
}

/// AVATAR's optional normalized cost carries eighths across both directions
/// and successive rounds. Split the quotient first to avoid overflow.
#[derive(Default)]
struct Cost(usize);
impl Cost {
    fn units(&mut self, weight: usize) -> usize {
        self.0 += weight % 8;
        let units = weight / 8 + self.0 / 8;
        self.0 %= 8;
        units
    }
}

struct Batch<'a> {
    arena: &'a mut ClauseArena,
    clauses: Vec<ClauseId>,
}

impl InferenceIndex {
    pub(in crate::engines::superposition) fn generate(
        &mut self,
        round: Round<'_>,
        arena: &mut ClauseArena,
        unit_derived: Vec<ClauseId>,
        simplified: Vec<ClauseId>,
        mut charge: impl FnMut(usize) -> bool,
    ) -> Result<Derived, Stop> {
        let mut batch = Batch {
            arena,
            clauses: unit_derived,
        };
        let before_unary = batch.clauses.len();
        let mut truncated = round.unary(&mut batch);
        let unary_added = batch.clauses.len() - before_unary;
        let cost_normalize = match round.mode {
            Mode::Plain { cost_normalize } | Mode::Avatar { cost_normalize } => cost_normalize,
        };
        if (cost_normalize || round.deep) && unary_added >= 4 && !charge(unary_added / 4) {
            return Err(Stop::Work);
        }
        if matches!(round.mode, Mode::Plain { .. }) {
            if let Some(&id) = simplified
                .iter()
                .chain(batch.clauses.iter())
                .find(|&&id| batch.arena.get(id).is_empty())
            {
                return Ok(Derived {
                    clauses: batch.clauses,
                    simplified,
                    truncated,
                    empty: Some(id),
                });
            }
        }
        let given = &round.active[round.given_slot];
        self.index(
            round.given_slot,
            &batch.arena.get(given.cid).lits,
            &given.selected,
            round.ordering,
            round.prec,
            round.has_eq,
            round.eq_proxy,
            true,
        );
        // Charge honest pre-dedup retrieval/sort work for large partner lists (`>= 64` on Tier-3,
        // `>= 256` on Tier-1/2) so pathological all-var queries (`PropTrue(X)`, `X = Y`) stay linear.
        let ret_div = if round.deep { 64 } else { 256 };
        let ret_work = self.raw_partners / ret_div;
        if ret_work > 0 && !charge(ret_work) {
            return Err(Stop::Work);
        }
        let empty = round.resolve(&self.partners, &mut batch, &mut charge, &mut truncated)?;
        if empty.is_none() && round.has_eq && round.eq_proxy != EqProxyMode::R {
            for direction in [Direction::FromGiven, Direction::IntoGiven] {
                if batch.clauses.len() >= MAX_DERIVED_PER_GIVEN {
                    truncated = true;
                    break;
                }
                self.collect_slots(
                    direction,
                    &batch.arena.get(given.cid).lits,
                    &given.selected,
                    round.ordering,
                    round.prec,
                    round.has_eq,
                    round.eq_proxy,
                );
                let cand_work = self.raw_candidates / ret_div;
                if cand_work > 0 && !charge(cand_work) {
                    return Err(Stop::Work);
                }
                round.superpose(
                    direction,
                    &self.candidates,
                    &mut self.normalized,
                    &mut batch,
                    &mut charge,
                    &mut truncated,
                )?;
            }
        }
        Ok(Derived {
            clauses: batch.clauses,
            simplified,
            truncated,
            empty,
        })
    }
}

impl Round<'_> {
    fn unary(&self, batch: &mut Batch<'_>) -> bool {
        let given = &self.active[self.given_slot];
        equality_resolve_inferences(
            given.cid,
            &given.selected,
            self.sym_sorts,
            batch.arena,
            self.gen_age,
            &mut batch.clauses,
        );
        let mut truncated = false;
        truncated |= positive_factor_inferences(
            given.cid,
            &given.selected,
            self.sym_sorts,
            batch.arena,
            self.gen_age,
            MAX_DERIVED_PER_GIVEN,
            self.max_arena,
            &mut batch.clauses,
        );
        truncated |= equality_factor_inferences(
            given.cid,
            &given.selected,
            self.ordering,
            self.prec,
            self.sym_sorts,
            batch.arena,
            self.gen_age,
            MAX_DERIVED_PER_GIVEN,
            self.max_arena,
            &mut batch.clauses,
        );
        if let Some(fool) = self.fool {
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                fool_paramod_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.sym_sorts,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                bool_eq_expand_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.sym_sorts,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                bool_lit_to_eq_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.ho,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                bool_conn_expand_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.ho,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                nested_eq_rw_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.ho,
                    self.sym_sorts,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                bool_hoist_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.ho,
                    self.sym_sorts,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                false_elim_and_bool_var_narrow_inferences(
                    given.cid,
                    &given.selected,
                    fool,
                    self.ho,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
        }
        if !self.ho.leibniz_eq1.is_empty() || !self.ho.leibniz_eq2.is_empty() {
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                leibniz_elim_inferences(
                    given.cid,
                    self.ho,
                    self.fool,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
        }
        if !self.ho.ext_diff.is_empty() {
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                pos_ext_inferences(
                    given.cid,
                    &given.selected,
                    self.ho,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                neg_ext_inferences(
                    given.cid,
                    &given.selected,
                    self.ho,
                    self.fool,
                    self.sym_sorts,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
        }
        if !self.ho.const_k1.is_empty()
            || !self.ho.const_k2.is_empty()
            || !self.ho.proj1.is_empty()
            || !self.ho.proj2.is_empty()
        {
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                imitate_project_inferences(
                    given.cid,
                    &given.selected,
                    self.ho,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
        }
        if !self.ho.pred_consts.is_empty()
            || self.ho.prim_prop1.is_some()
            || !self.ho.prim_eq2.is_empty()
        {
            if batch.clauses.len() < MAX_DERIVED_PER_GIVEN {
                prim_inst_inferences(
                    given.cid,
                    &given.selected,
                    self.ho,
                    self.fool,
                    batch.arena,
                    self.gen_age,
                    &mut batch.clauses,
                );
            } else {
                truncated = true;
            }
        }
        if !self.arg_cong.is_empty() {
            truncated |= arg_cong_inferences(
                given.cid,
                &given.selected,
                self.arg_cong,
                self.sym_sorts,
                batch.arena,
                self.gen_age,
                &mut batch.clauses,
            );
        }
        truncated
    }

    fn resolve(
        &self,
        partners: &[usize],
        batch: &mut Batch<'_>,
        charge: &mut impl FnMut(usize) -> bool,
        truncated: &mut bool,
    ) -> Result<Option<ClauseId>, Stop> {
        let given = &self.active[self.given_slot];
        let mut skips = 0usize;
        let mut checked = 0;
        for &slot in partners {
            if !self.alive[slot] {
                continue;
            }
            if batch.arena.len() >= self.max_arena {
                return Err(Stop::Arena);
            }
            let other = &self.active[slot];
            let attempted = binary_resolve_inferences(
                given.cid,
                &given.selected,
                given.max_var,
                other.cid,
                &other.selected,
                self.sym_sorts,
                batch.arena,
                self.gen_age,
                &mut batch.clauses,
            );
            // Rejected pairs cost one eighth within this round. The arena
            // guard precedes resolution; charging follows its compatibility check.
            if !attempted {
                skips += 1;
            }
            if (attempted || skips.is_multiple_of(8)) && !charge(1) {
                return Err(Stop::Work);
            }
            if matches!(self.mode, Mode::Plain { .. }) {
                if let Some(&id) = batch.clauses[checked..]
                    .iter()
                    .find(|&&id| batch.arena.get(id).is_empty())
                {
                    return Ok(Some(id));
                }
            }
            checked = batch.clauses.len();
            if checked >= MAX_DERIVED_PER_GIVEN {
                *truncated = true;
                break;
            }
        }
        Ok(None)
    }

    fn superpose(
        &self,
        direction: Direction,
        candidates: &[usize],
        normalized: &mut Cost,
        batch: &mut Batch<'_>,
        charge: &mut impl FnMut(usize) -> bool,
        truncated: &mut bool,
    ) -> Result<(), Stop> {
        for &slot in candidates {
            if !self.alive[slot] || (direction == Direction::IntoGiven && slot == self.given_slot) {
                continue;
            }
            // Superposition debits before the arena check in both modes.
            if !charge(1) {
                return Err(Stop::Work);
            }
            if batch.arena.len() >= self.max_arena {
                return Err(Stop::Arena);
            }
            let (source, target) = match direction {
                Direction::FromGiven => (self.given_slot, slot),
                Direction::IntoGiven => (slot, self.given_slot),
            };
            let eq = &self.active[source];
            let to = &self.active[target];
            let weight = superpose_inferences(
                eq.cid,
                &eq.selected,
                eq.max_var,
                to.cid,
                &to.selected,
                self.ordering,
                self.prec,
                self.sym_sorts,
                self.eq_proxy == EqProxyMode::Rst,
                batch.arena,
                self.gen_age,
                MAX_DERIVED_PER_GIVEN,
                &mut batch.clauses,
            );
            let cost_normalize = match self.mode {
                Mode::Plain { cost_normalize } | Mode::Avatar { cost_normalize } => cost_normalize,
            };
            if cost_normalize {
                let units = normalized.units(weight);
                if units != 0 && !charge(units) {
                    return Err(Stop::Work);
                }
            } else if weight >= 32 && !charge(weight / 32) {
                return Err(Stop::Work);
            }
            if batch.clauses.len() >= MAX_DERIVED_PER_GIVEN {
                *truncated = true;
                break;
            }
        }
        Ok(())
    }
}
