//! In-loop Unit Resulting Resolution (modeled on Vampire's `Inferences/URResolution.cpp`).
//!
//! Collapses multi-guard Horn and near-Horn clauses (`2..=16` literals, e.g. HOL4/Isabelle/
//! Mizar40/CoqHammer type guards) into unit clauses (or `□`) in a single saturation step.
//!
//! Soundness, AVATAR safety & resource accounting:
//! - Backtracking searches over lightweight working literals with **zero** `ClauseArena`
//!   allocations on dead-end branches and pooled per-depth candidate buffers.
//! - Only complete derivations (0 or 1 surviving literal) are materialized into `ClauseArena`
//!   as exact chains of `StepOrigin::Resolution` steps (`0` new reconstruction rules).
//! - Every participating unit and non-unit clause is checked for liveness (`alive[slot]`)
//!   and branch validity (`valid(cid)`), so AVATAR assertion unions stay 100% exact.
//! - Candidate lists are traversed newest-first with bounded raw-scan caps and honest work
//!   billing (`steps_used / 4 + raw_scanned / 64`), and `compact()` repacks `units`/`nonunits`
//!   whenever dead slots exceed half the store.

use std::borrow::Cow;
use std::collections::HashMap;

use super::super::super::calculus::{
    atoms_head_compatible, compact_vars_in_place, ClauseArena, StepOrigin,
};
use super::super::super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymId, VarId, VAR_ID_MASK};
use super::super::super::unify::unify_atoms;
use super::super::dtree::{Cell, DTree};
use super::{eq_index_key, Stop};

const MAX_URR_CLAUSE_LEN: usize = 16;
const MAX_URR_NONUNIT_INDEX_LEN: usize = 14;
const MAX_URR_STEPS_PER_GIVEN: usize = 96;
const MAX_URR_BRANCH_PER_LIT: usize = 8;
const MAX_URR_RESULTS_PER_GIVEN: usize = 10;
const MAX_URR_NONUNIT_PARTNERS: usize = 24;
const MAX_URR_RAW_SCAN: usize = 256;

struct UrrUnitEntry {
    cid: ClauseId,
    slot: usize,
    lit: FoLit,
    max_var: u32,
}

struct UrrNonUnitEntry {
    cid: ClauseId,
    slot: usize,
    max_var: u32,
    lits: Vec<FoLit>,
}

/// Dedicated unifiable index over ALL live unit clauses (ground + non-ground) and active
/// `2..=14`-literal non-unit clauses, populated ONLY when `StrategySpec::use_urr` is true.
#[derive(Default)]
pub(in crate::engines::superposition) struct UrrIndex {
    units: Vec<UrrUnitEntry>,
    unit_pos_pred_dtree: DTree<usize>,
    unit_neg_pred_dtree: DTree<usize>,
    unit_pos_pred_all: HashMap<SymId, Vec<usize>>,
    unit_neg_pred_all: HashMap<SymId, Vec<usize>>,
    unit_pos_eq_dtree: DTree<usize>,
    unit_neg_eq_dtree: DTree<usize>,
    unit_all_pos_eq: Vec<usize>,
    unit_all_neg_eq: Vec<usize>,

    nonunits: Vec<UrrNonUnitEntry>,
    nu_pos_pred_dtree: DTree<(usize, u8)>,
    nu_neg_pred_dtree: DTree<(usize, u8)>,
    nu_pos_pred_all: HashMap<SymId, Vec<(usize, u8)>>,
    nu_neg_pred_all: HashMap<SymId, Vec<(usize, u8)>>,
    nu_pos_eq_dtree: DTree<(usize, u8)>,
    nu_neg_eq_dtree: DTree<(usize, u8)>,
    nu_all_pos_eq: Vec<(usize, u8)>,
    nu_all_neg_eq: Vec<(usize, u8)>,

    scratch: Vec<Cell>,
}

#[inline]
fn is_all_var_args(args: &[FoTerm]) -> bool {
    !args.is_empty() && args.iter().all(|a| matches!(a, FoTerm::Var(_)))
}

fn count_distinct_vars_lit(lit: &FoLit) -> usize {
    let mut inline = [VarId(0); 16];
    let mut len = 0usize;
    let mut overflow: Vec<VarId> = Vec::new();
    let mut record = |v: VarId| {
        if inline[..len].contains(&v) {
            return;
        }
        if len < inline.len() {
            inline[len] = v;
            len += 1;
        } else if !overflow.contains(&v) {
            overflow.push(v);
        }
    };
    fn visit_term(t: &FoTerm, f: &mut impl FnMut(VarId)) {
        match t {
            FoTerm::Var(v) => f(*v),
            FoTerm::App(_, args) => {
                for a in args {
                    visit_term(a, f);
                }
            }
        }
    }
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                visit_term(a, &mut record);
            }
        }
        FoAtom::Eq(l, r) => {
            visit_term(l, &mut record);
            visit_term(r, &mut record);
        }
    }
    len + overflow.len()
}

/// Vampire's `URResolution::Item::getGoodness`: prefers heavy, ground, tightly-constrained
/// literals first so backtracking collapses rapidly.
#[inline]
fn lit_goodness(lit: &FoLit) -> i32 {
    let dvars = count_distinct_vars_lit(lit);
    let ground_bonus = if dvars == 0 { 16 } else { 0 };
    (lit.weight() as i32) - (dvars as i32 * 2) + ground_bonus
}

impl UrrIndex {
    fn index_unit_entry(&mut self, idx: usize, lit: &FoLit) {
        match &lit.atom {
            FoAtom::Pred(sym, args) => {
                if !args.is_empty() {
                    let map = if lit.positive {
                        &mut self.unit_pos_pred_all
                    } else {
                        &mut self.unit_neg_pred_all
                    };
                    map.entry(*sym).or_default().push(idx);
                }
                let dt = if lit.positive {
                    &mut self.unit_pos_pred_dtree
                } else {
                    &mut self.unit_neg_pred_dtree
                };
                dt.insert_pred(*sym, args, idx, &mut self.scratch);
            }
            FoAtom::Eq(l, r) => {
                if lit.positive {
                    self.unit_all_pos_eq.push(idx);
                    self.unit_pos_eq_dtree
                        .insert_term(eq_index_key(l, r), idx, &mut self.scratch);
                } else {
                    self.unit_all_neg_eq.push(idx);
                    self.unit_neg_eq_dtree
                        .insert_term(eq_index_key(l, r), idx, &mut self.scratch);
                }
            }
        }
    }

    fn index_nonunit_entry(&mut self, nu_idx: usize, lits: &[FoLit]) {
        for (li, lit) in lits.iter().enumerate() {
            let item = (nu_idx, li as u8);
            match &lit.atom {
                FoAtom::Pred(sym, args) => {
                    if !args.is_empty() {
                        let map = if lit.positive {
                            &mut self.nu_pos_pred_all
                        } else {
                            &mut self.nu_neg_pred_all
                        };
                        map.entry(*sym).or_default().push(item);
                    }
                    let dt = if lit.positive {
                        &mut self.nu_pos_pred_dtree
                    } else {
                        &mut self.nu_neg_pred_dtree
                    };
                    dt.insert_pred(*sym, args, item, &mut self.scratch);
                }
                FoAtom::Eq(l, r) => {
                    if lit.positive {
                        self.nu_all_pos_eq.push(item);
                        self.nu_pos_eq_dtree
                            .insert_term(eq_index_key(l, r), item, &mut self.scratch);
                    } else {
                        self.nu_all_neg_eq.push(item);
                        self.nu_neg_eq_dtree
                            .insert_term(eq_index_key(l, r), item, &mut self.scratch);
                    }
                }
            }
        }
    }

    pub(in crate::engines::superposition) fn insert_clause(
        &mut self,
        cid: ClauseId,
        slot: usize,
        lits: &[FoLit],
        max_var: u32,
    ) {
        if lits.len() == 1 {
            let idx = self.units.len();
            self.index_unit_entry(idx, &lits[0]);
            self.units.push(UrrUnitEntry {
                cid,
                slot,
                lit: lits[0].clone(),
                max_var,
            });
            return;
        }
        if !(2..=MAX_URR_NONUNIT_INDEX_LEN).contains(&lits.len()) {
            return;
        }
        let nu_idx = self.nonunits.len();
        self.index_nonunit_entry(nu_idx, lits);
        self.nonunits.push(UrrNonUnitEntry {
            cid,
            slot,
            max_var,
            lits: lits.to_vec(),
        });
    }

    pub(in crate::engines::superposition) fn compact(&mut self, alive: &[bool]) {
        if self.units.is_empty() && self.nonunits.is_empty() {
            return;
        }
        // Repack `units` and rebuild unit indices whenever > 1/2 die (matches `UnitLitIndex`).
        let dead_units = self
            .units
            .iter()
            .filter(|u| !alive.get(u.slot).copied().unwrap_or(false))
            .count();
        if dead_units > 0 && dead_units * 2 >= self.units.len() {
            let kept: Vec<UrrUnitEntry> = self
                .units
                .drain(..)
                .filter(|u| alive.get(u.slot).copied().unwrap_or(false))
                .collect();
            self.unit_pos_pred_dtree = DTree::default();
            self.unit_neg_pred_dtree = DTree::default();
            self.unit_pos_pred_all.clear();
            self.unit_neg_pred_all.clear();
            self.unit_pos_eq_dtree = DTree::default();
            self.unit_neg_eq_dtree = DTree::default();
            self.unit_all_pos_eq.clear();
            self.unit_all_neg_eq.clear();
            for (idx, u) in kept.iter().enumerate() {
                self.index_unit_entry(idx, &u.lit);
            }
            self.units = kept;
        } else if dead_units > 0 {
            let units = &self.units;
            let unit_live = |idx: &usize| alive.get(units[*idx].slot).copied().unwrap_or(false);
            self.unit_pos_pred_dtree.compact(unit_live);
            self.unit_neg_pred_dtree.compact(unit_live);
            self.unit_pos_pred_all.retain(|_, v| {
                v.retain(unit_live);
                !v.is_empty()
            });
            self.unit_neg_pred_all.retain(|_, v| {
                v.retain(unit_live);
                !v.is_empty()
            });
            self.unit_pos_eq_dtree.compact(unit_live);
            self.unit_neg_eq_dtree.compact(unit_live);
            self.unit_all_pos_eq.retain(unit_live);
            self.unit_all_neg_eq.retain(unit_live);
        }

        // Repack `nonunits` and rebuild non-unit indices whenever > 1/2 die.
        let dead_nu = self
            .nonunits
            .iter()
            .filter(|nu| !alive.get(nu.slot).copied().unwrap_or(false))
            .count();
        if dead_nu > 0 && dead_nu * 2 >= self.nonunits.len() {
            let kept: Vec<UrrNonUnitEntry> = self
                .nonunits
                .drain(..)
                .filter(|nu| alive.get(nu.slot).copied().unwrap_or(false))
                .collect();
            self.nu_pos_pred_dtree = DTree::default();
            self.nu_neg_pred_dtree = DTree::default();
            self.nu_pos_pred_all.clear();
            self.nu_neg_pred_all.clear();
            self.nu_pos_eq_dtree = DTree::default();
            self.nu_neg_eq_dtree = DTree::default();
            self.nu_all_pos_eq.clear();
            self.nu_all_neg_eq.clear();
            for (idx, nu) in kept.iter().enumerate() {
                self.index_nonunit_entry(idx, &nu.lits);
            }
            self.nonunits = kept;
        } else if dead_nu > 0 {
            let nonunits = &self.nonunits;
            let nu_live =
                |&(idx, _): &(usize, u8)| alive.get(nonunits[idx].slot).copied().unwrap_or(false);
            self.nu_pos_pred_dtree.compact(nu_live);
            self.nu_neg_pred_dtree.compact(nu_live);
            self.nu_pos_pred_all.retain(|_, v| {
                v.retain(nu_live);
                !v.is_empty()
            });
            self.nu_neg_pred_all.retain(|_, v| {
                v.retain(nu_live);
                !v.is_empty()
            });
            self.nu_pos_eq_dtree.compact(nu_live);
            self.nu_neg_eq_dtree.compact(nu_live);
            self.nu_all_pos_eq.retain(nu_live);
            self.nu_all_neg_eq.retain(nu_live);
        }
    }

    /// Borrow `*_all` slices zero-copy when possible, or fill pooled `buf` for DTree queries.
    /// Returns `(candidates, allocated_via_dtree)` so callers can bill full DTree retrieval sizes.
    fn query_opposite_units<'a>(
        &'a self,
        lit: &FoLit,
        scratch: &mut Vec<Cell>,
        buf: &'a mut Vec<usize>,
    ) -> (&'a [usize], bool) {
        buf.clear();
        match &lit.atom {
            FoAtom::Pred(sym, args) => {
                if is_all_var_args(args) {
                    let map = if lit.positive {
                        &self.unit_neg_pred_all
                    } else {
                        &self.unit_pos_pred_all
                    };
                    return (map.get(sym).map_or(&[], Vec::as_slice), false);
                }
                let dt = if lit.positive {
                    &self.unit_neg_pred_dtree
                } else {
                    &self.unit_pos_pred_dtree
                };
                dt.retrieve_unifiable_pred(*sym, args, scratch, buf);
                (buf.as_slice(), true)
            }
            FoAtom::Eq(l, r) => {
                if matches!(l, FoTerm::Var(_)) || matches!(r, FoTerm::Var(_)) {
                    let slice = if lit.positive {
                        self.unit_all_neg_eq.as_slice()
                    } else {
                        self.unit_all_pos_eq.as_slice()
                    };
                    return (slice, false);
                }
                let dt = if lit.positive {
                    &self.unit_neg_eq_dtree
                } else {
                    &self.unit_pos_eq_dtree
                };
                dt.retrieve_unifiable_term(l, scratch, buf);
                if r != l {
                    let mid = buf.len();
                    dt.retrieve_unifiable_term(r, scratch, buf);
                    if mid > 0 && buf.len() > mid {
                        buf.sort_unstable();
                        buf.dedup();
                    }
                }
                (buf.as_slice(), true)
            }
        }
    }

    fn query_opposite_nonunits<'a>(
        &'a self,
        unit_lit: &FoLit,
        scratch: &mut Vec<Cell>,
    ) -> Cow<'a, [(usize, u8)]> {
        match &unit_lit.atom {
            FoAtom::Pred(sym, args) => {
                if is_all_var_args(args) {
                    let map = if unit_lit.positive {
                        &self.nu_neg_pred_all
                    } else {
                        &self.nu_pos_pred_all
                    };
                    return Cow::Borrowed(map.get(sym).map_or(&[], Vec::as_slice));
                }
                let mut out = Vec::new();
                let dt = if unit_lit.positive {
                    &self.nu_neg_pred_dtree
                } else {
                    &self.nu_pos_pred_dtree
                };
                dt.retrieve_unifiable_pred(*sym, args, scratch, &mut out);
                Cow::Owned(out)
            }
            FoAtom::Eq(l, r) => {
                // Skip bare-variable unit equalities (`X = Y`) in backward non-unit scan:
                // they already collapse every term via demodulation and binary resolution.
                if matches!(l, FoTerm::Var(_)) && matches!(r, FoTerm::Var(_)) {
                    return Cow::Borrowed(&[]);
                }
                if matches!(l, FoTerm::Var(_)) || matches!(r, FoTerm::Var(_)) {
                    return Cow::Borrowed(if unit_lit.positive {
                        self.nu_all_neg_eq.as_slice()
                    } else {
                        self.nu_all_pos_eq.as_slice()
                    });
                }
                let mut out = Vec::new();
                let dt = if unit_lit.positive {
                    &self.nu_neg_eq_dtree
                } else {
                    &self.nu_pos_eq_dtree
                };
                dt.retrieve_unifiable_term(l, scratch, &mut out);
                if r != l {
                    let mid = out.len();
                    dt.retrieve_unifiable_term(r, scratch, &mut out);
                    if mid > 0 && out.len() > mid {
                        out.sort_unstable();
                        out.dedup();
                    }
                }
                Cow::Owned(out)
            }
        }
    }

    /// Run bounded in-loop Unit Resulting Resolution for the newly activated given clause `given_cid`.
    /// Must be called AFTER `insert_clause` so a newly activated unit can resolve multiple
    /// literals of the same non-unit clause in a single step.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn derive_for_given(
        &self,
        given_cid: ClauseId,
        given_selected: &[usize],
        given_max_var: u32,
        alive: &[bool],
        sym_sorts: &[u16],
        age: u32,
        max_arena: usize,
        arena: &mut ClauseArena,
        valid: &impl Fn(ClauseId) -> bool,
        charge: &mut impl FnMut(usize) -> bool,
        out: &mut Vec<ClauseId>,
    ) -> Result<(), Stop> {
        if self.units.is_empty() {
            return Ok(());
        }
        let given_len = arena.get(given_cid).lits.len();
        let mut steps_left = MAX_URR_STEPS_PER_GIVEN;
        let mut raw_scanned = 0usize;
        let mut scratch = Vec::new();
        let mut cands_pool: Vec<Vec<usize>> = (0..=MAX_URR_CLAUSE_LEN + 1)
            .map(|_| Vec::new())
            .collect();
        let mut traces: Vec<(ClauseId, Vec<(usize, ClauseId, bool)>)> = Vec::new();
        let mut found_empty = false;

        if (2..=MAX_URR_CLAUSE_LEN).contains(&given_len) {
            let mut working: Vec<Option<FoLit>> =
                arena.get(given_cid).lits.iter().cloned().map(Some).collect();
            let mut cur_trace = Vec::with_capacity(given_len);
            let mut local_traces = Vec::new();
            self.dfs_resolve(
                &mut working,
                given_len,
                None,
                given_max_var,
                alive,
                sym_sorts,
                valid,
                &mut scratch,
                &mut cands_pool,
                &mut cur_trace,
                &mut steps_left,
                &mut raw_scanned,
                &mut local_traces,
                &mut found_empty,
            );
            for t in local_traces {
                // Skip redundant 1-step non-empty traces on 2-lit clauses whose resolved literal
                // is already selected (normal `Round::resolve` immediately emits the exact same unit).
                if !found_empty && given_len == 2 && t.len() == 1 && given_selected.contains(&t[0].0)
                {
                    continue;
                }
                traces.push((given_cid, t));
            }
        } else if given_len == 1 && !self.nonunits.is_empty() {
            let unit_lit = arena.get(given_cid).lits[0].clone();
            let nu_cands = self.query_opposite_nonunits(&unit_lit, &mut scratch);
            if matches!(nu_cands, Cow::Owned(_)) {
                // Bill DTree retrieval allocation/sort work honestly when retrieving > MAX_URR_RAW_SCAN matches.
                raw_scanned = raw_scanned.saturating_add(nu_cands.len().saturating_sub(MAX_URR_RAW_SCAN));
            }
            let mut tried_partners = 0usize;
            // Traverse newest-first with a strict bounded raw scan so newly derived clauses are
            // always visible and all scanned entries are billed honestly.
            for &(nu_idx, li_u8) in nu_cands.iter().rev().take(MAX_URR_RAW_SCAN) {
                raw_scanned += 1;
                if steps_left == 0
                    || traces.len() >= MAX_URR_RESULTS_PER_GIVEN
                    || found_empty
                    || tried_partners >= MAX_URR_NONUNIT_PARTNERS
                {
                    break;
                }
                let nu = &self.nonunits[nu_idx];
                if !alive.get(nu.slot).copied().unwrap_or(false)
                    || nu.cid == given_cid
                    || !valid(nu.cid)
                {
                    continue;
                }
                let li = usize::from(li_u8);
                let nu_clause = arena.get(nu.cid);
                if li >= nu_clause.lits.len() {
                    continue;
                }
                let target_lit = &nu_clause.lits[li];
                if target_lit.positive == unit_lit.positive
                    || !atoms_head_compatible(&target_lit.atom, &unit_lit.atom)
                {
                    continue;
                }
                if nu.max_var.saturating_add(given_max_var) > VAR_ID_MASK {
                    continue;
                }
                tried_partners += 1;
                steps_left = steps_left.saturating_sub(1);
                let u_renamed = unit_lit.rename(nu.max_var);
                let mgus = unify_atoms(&target_lit.atom, &u_renamed.atom, sym_sorts);
                if mgus.is_empty() {
                    continue;
                }
                let nu_len = nu_clause.lits.len();
                let next_offset = nu.max_var.saturating_add(given_max_var);
                for (mgu, eq_flipped) in mgus {
                    // Allow entering `dfs_resolve` on 2-lit clauses even when `steps_left == 0`,
                    // since the already-computed MGU immediately yields a valid 1-lit derivation.
                    if (steps_left == 0 && nu_len > 2)
                        || traces.len() >= MAX_URR_RESULTS_PER_GIVEN
                        || found_empty
                    {
                        break;
                    }
                    let mut working: Vec<Option<FoLit>> = Vec::with_capacity(nu_len);
                    for (k, l) in nu_clause.lits.iter().enumerate() {
                        if k == li {
                            working.push(None);
                        } else {
                            working.push(Some(mgu.apply_lit(l)));
                        }
                    }
                    let mut cur_trace = Vec::with_capacity(nu_len);
                    cur_trace.push((li, given_cid, eq_flipped));
                    let mut local_traces = Vec::new();
                    self.dfs_resolve(
                        &mut working,
                        nu_len - 1,
                        None,
                        next_offset,
                        alive,
                        sym_sorts,
                        valid,
                        &mut scratch,
                        &mut cands_pool,
                        &mut cur_trace,
                        &mut steps_left,
                        &mut raw_scanned,
                        &mut local_traces,
                        &mut found_empty,
                    );
                    if found_empty {
                        // Prioritize `□` ahead of any earlier units so `Stop::Arena` on a unit
                        // never prevents materializing an already-found refutation!
                        traces.clear();
                        if let Some(empty_trace) = local_traces.into_iter().next() {
                            traces.push((nu.cid, empty_trace));
                        }
                        break;
                    }
                    for t in local_traces {
                        traces.push((nu.cid, t));
                        if traces.len() >= MAX_URR_RESULTS_PER_GIVEN {
                            break;
                        }
                    }
                }
            }
        }

        let steps_used = MAX_URR_STEPS_PER_GIVEN - steps_left;
        let step_work = if steps_used > 0 {
            (steps_used / 4).max(1)
        } else {
            0
        };
        let scan_work = raw_scanned / 64;
        let total_work = step_work.saturating_add(scan_work);
        if total_work > 0 && !charge(total_work) {
            return Err(Stop::Work);
        }

        for (orig_cid, trace) in traces {
            if let Some(derived_cid) =
                materialize_urr_trace(orig_cid, &trace, sym_sorts, age, max_arena, arena)?
            {
                let is_empty = arena.get(derived_cid).is_empty();
                out.push(derived_cid);
                if is_empty {
                    break;
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs_resolve(
        &self,
        working: &mut [Option<FoLit>],
        remaining: usize,
        skipped: Option<usize>,
        next_offset: u32,
        alive: &[bool],
        sym_sorts: &[u16],
        valid: &impl Fn(ClauseId) -> bool,
        scratch: &mut Vec<Cell>,
        cands_pool: &mut [Vec<usize>],
        trace: &mut Vec<(usize, ClauseId, bool)>,
        steps_left: &mut usize,
        raw_scanned: &mut usize,
        results: &mut Vec<Vec<(usize, ClauseId, bool)>>,
        found_empty: &mut bool,
    ) {
        if *found_empty || results.len() >= MAX_URR_RESULTS_PER_GIVEN {
            return;
        }
        if remaining == 0 {
            // Under `Mode::Avatar`, a conditional `□` triggers immediate SAT conflict export,
            // so replacing earlier unit traces in `results` is intentional.
            *found_empty = true;
            results.clear();
            results.push(trace.clone());
            return;
        }
        if remaining == 1 {
            // One literal left: try one final resolution for `□`; otherwise emit the derived unit.
            let Some(last_idx) = working.iter().position(Option::is_some) else {
                return;
            };
            let last_lit = working[last_idx].as_ref().unwrap();
            if *steps_left > 0 {
                let Some((cur_buf, _)) = cands_pool.split_first_mut() else {
                    return;
                };
                let (cands, from_dtree) = self.query_opposite_units(last_lit, scratch, cur_buf);
                if from_dtree {
                    *raw_scanned =
                        raw_scanned.saturating_add(cands.len().saturating_sub(MAX_URR_RAW_SCAN));
                }
                let mut tried = 0usize;
                for &u_idx in cands.iter().rev().take(MAX_URR_RAW_SCAN) {
                    *raw_scanned += 1;
                    if *steps_left == 0 || tried >= MAX_URR_BRANCH_PER_LIT {
                        break;
                    }
                    let u = &self.units[u_idx];
                    if !alive.get(u.slot).copied().unwrap_or(false)
                        || !valid(u.cid)
                        || u.lit.positive == last_lit.positive
                        || !atoms_head_compatible(&last_lit.atom, &u.lit.atom)
                        || next_offset.saturating_add(u.max_var) > VAR_ID_MASK
                    {
                        continue;
                    }
                    tried += 1;
                    *steps_left = steps_left.saturating_sub(1);
                    let u_r = u.lit.rename(next_offset);
                    if let Some((_, eq_flipped)) = unify_atoms(&last_lit.atom, &u_r.atom, sym_sorts)
                        .into_iter()
                        .next()
                    {
                        trace.push((last_idx, u.cid, eq_flipped));
                        *found_empty = true;
                        results.clear();
                        results.push(trace.clone());
                        trace.pop();
                        return;
                    }
                }
            }
            if !trace.is_empty() {
                results.push(trace.clone());
            }
            return;
        }
        if *steps_left == 0 {
            return;
        }

        // Choose the most constrained unskipped remaining literal (Vampire `getGoodness`).
        let mut best_idx = None;
        let mut best_score = i32::MIN;
        for (i, slot) in working.iter().enumerate() {
            if Some(i) == skipped {
                continue;
            }
            if let Some(lit) = slot {
                let s = lit_goodness(lit);
                if best_idx.is_none() || s > best_score {
                    best_score = s;
                    best_idx = Some(i);
                }
            }
        }
        let Some(pick) = best_idx else {
            return;
        };
        let picked_lit = working[pick].as_ref().unwrap().clone();

        // Branch 1: resolve `pick` against newest-first unifying live valid unit clauses.
        let Some((cur_buf, tail)) = cands_pool.split_first_mut() else {
            return;
        };
        let (cands, from_dtree) = self.query_opposite_units(&picked_lit, scratch, cur_buf);
        if from_dtree {
            *raw_scanned =
                raw_scanned.saturating_add(cands.len().saturating_sub(MAX_URR_RAW_SCAN));
        }
        let mut tried = 0usize;
        for &u_idx in cands.iter().rev().take(MAX_URR_RAW_SCAN) {
            *raw_scanned += 1;
            if *steps_left == 0
                || *found_empty
                || results.len() >= MAX_URR_RESULTS_PER_GIVEN
                || tried >= MAX_URR_BRANCH_PER_LIT
            {
                break;
            }
            let u = &self.units[u_idx];
            if !alive.get(u.slot).copied().unwrap_or(false)
                || !valid(u.cid)
                || u.lit.positive == picked_lit.positive
                || !atoms_head_compatible(&picked_lit.atom, &u.lit.atom)
                || next_offset.saturating_add(u.max_var) > VAR_ID_MASK
            {
                continue;
            }
            tried += 1;
            *steps_left = steps_left.saturating_sub(1);
            let u_r = u.lit.rename(next_offset);
            let mgus = unify_atoms(&picked_lit.atom, &u_r.atom, sym_sorts);
            if mgus.is_empty() {
                continue;
            }
            let next_off = next_offset.saturating_add(u.max_var);
            for (mgu, eq_flipped) in mgus {
                if *found_empty || results.len() >= MAX_URR_RESULTS_PER_GIVEN {
                    break;
                }
                let mut next_working: Vec<Option<FoLit>> = Vec::with_capacity(working.len());
                for (k, opt) in working.iter().enumerate() {
                    if k == pick {
                        next_working.push(None);
                    } else {
                        next_working.push(opt.as_ref().map(|l| mgu.apply_lit(l)));
                    }
                }
                trace.push((pick, u.cid, eq_flipped));
                self.dfs_resolve(
                    &mut next_working,
                    remaining - 1,
                    skipped,
                    next_off,
                    alive,
                    sym_sorts,
                    valid,
                    scratch,
                    tail,
                    trace,
                    steps_left,
                    raw_scanned,
                    results,
                    found_empty,
                );
                trace.pop();
            }
        }

        // Branch 2: if no literal has been skipped yet, allow `pick` to be the surviving unit
        // literal and resolve ALL remaining literals.
        if skipped.is_none()
            && !*found_empty
            && results.len() < MAX_URR_RESULTS_PER_GIVEN
            && *steps_left > 0
        {
            self.dfs_resolve(
                working,
                remaining,
                Some(pick),
                next_offset,
                alive,
                sym_sorts,
                valid,
                scratch,
                tail,
                trace,
                steps_left,
                raw_scanned,
                results,
                found_empty,
            );
        }
    }
}

/// Replay a verified URR trace as a sequence of ordinary `StepOrigin::Resolution` steps.
/// On variable overflow or unexpected mismatch, truncates `arena` back to `mark` (zero leak).
fn materialize_urr_trace(
    orig_cid: ClauseId,
    trace: &[(usize, ClauseId, bool)],
    sym_sorts: &[u16],
    age: u32,
    max_arena: usize,
    arena: &mut ClauseArena,
) -> Result<Option<ClauseId>, Stop> {
    if trace.is_empty() {
        return Ok(None);
    }
    if arena.len().saturating_add(trace.len()) >= max_arena {
        return Err(Stop::Arena);
    }
    let mark = arena.len();
    let orig_len = arena.get(orig_cid).lits.len();
    let mut live_map: Vec<usize> = (0..orig_len).collect();
    let mut cur_cid = orig_cid;
    for &(orig_lit_idx, u_cid, want_flipped) in trace {
        let cur_idx = live_map[orig_lit_idx];
        debug_assert!(cur_idx < arena.get(cur_cid).lits.len());
        let (offset, dist, c1_lits, u_lit_r) = {
            let c1 = arena.get(cur_cid);
            let c2 = arena.get(u_cid);
            if c2.lits.len() != 1 {
                arena.truncate(mark);
                return Ok(None);
            }
            let offset = c1.max_var();
            if offset.saturating_add(c2.max_var()) > VAR_ID_MASK {
                arena.truncate(mark);
                return Ok(None);
            }
            (
                offset,
                c1.deriv_dist.min(c2.deriv_dist),
                c1.lits.clone(),
                c2.lits[0].rename(offset),
            )
        };
        if c1_lits[cur_idx].positive == u_lit_r.positive {
            arena.truncate(mark);
            return Ok(None);
        }
        let mgus = unify_atoms(&c1_lits[cur_idx].atom, &u_lit_r.atom, sym_sorts);
        let picked = mgus
            .iter()
            .position(|&(_, fl)| fl == want_flipped)
            .or(if mgus.is_empty() { None } else { Some(0) });
        let Some(pos) = picked else {
            arena.truncate(mark);
            return Ok(None);
        };
        let (mut mgu, eq_flipped) = mgus.into_iter().nth(pos).unwrap();
        let mut new_lits = Vec::with_capacity(c1_lits.len().saturating_sub(1));
        for (k, l) in c1_lits.iter().enumerate() {
            if k != cur_idx {
                new_lits.push(mgu.apply_lit(l));
            }
        }
        compact_vars_in_place(&mut new_lits, &mut mgu);
        cur_cid = arena.alloc(
            new_lits,
            StepOrigin::Resolution {
                c1: cur_cid,
                lit1: cur_idx,
                c2: u_cid,
                lit2: 0,
                c2_offset: offset,
                eq_flipped,
                mgu,
            },
            age,
            dist,
        );
        live_map[orig_lit_idx] = usize::MAX;
        for m in &mut live_map {
            if *m != usize::MAX && *m > cur_idx {
                *m -= 1;
            }
        }
    }
    Ok(Some(cur_cid))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource};
    use std::sync::Arc;

    fn dummy_origin() -> StepOrigin {
        StepOrigin::Input(InputClauseMeta {
            source: InputSource::Premise(0),
            root_source: InputSource::Premise(0),
            step: Arc::new(CnfStep::Leaf),
            is_conjecture: false,
        })
    }

    #[test]
    fn urr_resolves_11_literal_guarded_clause_in_one_step() {
        let mut arena = ClauseArena::new();
        let mut urr = UrrIndex::default();
        let mut alive = Vec::new();
        let a = FoTerm::constant(SymId(100));
        let vx = FoTerm::Var(VarId(0));

        // 9 guard units `G_0(a) .. G_8(a)` + goal unit `¬Head(a)`
        for i in 0..9u32 {
            let cid = arena.alloc(
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::pred(SymId(i + 1), [a.clone()]),
                }],
                dummy_origin(),
                0,
                0,
            );
            let slot = alive.len();
            alive.push(true);
            urr.insert_clause(cid, slot, &arena.get(cid).lits.clone(), 0);
        }
        // 11-literal guarded definition `¬G_0(X) ∨ ... ∨ ¬G_8(X) ∨ Head(X) ∨ ¬Body(X)`
        let mut def_lits = Vec::new();
        for i in 0..9u32 {
            def_lits.push(FoLit::neg(FoAtom::pred(SymId(i + 1), [vx.clone()])));
        }
        def_lits.push(FoLit {
            positive: true,
            atom: FoAtom::pred(SymId(20), [vx.clone()]),
        });
        def_lits.push(FoLit::neg(FoAtom::pred(SymId(21), [vx])));
        let def_cid = arena.alloc(def_lits.clone(), dummy_origin(), 0, 1);
        let def_slot = alive.len();
        alive.push(true);
        urr.insert_clause(def_cid, def_slot, &def_lits, 1);

        // Activate `¬Head(a)` -> URR must collapse all 10 literals in one step to derive `¬Body(a)`!
        let neg_head = arena.alloc(
            vec![FoLit::neg(FoAtom::pred(SymId(20), [a.clone()]))],
            dummy_origin(),
            0,
            0,
        );
        let nh_slot = alive.len();
        alive.push(true);
        urr.insert_clause(neg_head, nh_slot, &arena.get(neg_head).lits.clone(), 0);

        let mut derived = Vec::new();
        urr.derive_for_given(
            neg_head,
            &[0],
            0,
            &alive,
            &[],
            1,
            256,
            &mut arena,
            &|_| true,
            &mut |_| true,
            &mut derived,
        )
        .expect("urr ok");
        assert!(
            derived.iter().any(|&cid| {
                let lits = &arena.get(cid).lits;
                lits.len() == 1
                    && !lits[0].positive
                    && lits[0].atom == FoAtom::pred(SymId(21), [a.clone()])
            }),
            "URR should derive ¬Body(a) from 11-literal guarded clause: {derived:?}"
        );
    }
}
