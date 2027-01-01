//! Pure-`std` 2-Watched-Literal CDCL SAT solver + Ground EUF (`DPLL(T)`) conflict loop
//! with exact 1-UIP resolution proof logging into `ClauseArena`.
//!
//! Solves purely ground and ground-core disjunctive equality problems (e.g., `ALG049..127+1`,
//! propositional/EUF cores inside FOF problems) while emitting a compact,
//! DAG-shared `StepOrigin::Resolution` + `StepOrigin::GroundEufLemma` refutation that
//! replays 100% through `felix-kernel` via `reconstruct_refutation`.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use super::calculus::{deduplicate_literals, ClauseArena, SatAtom, SatLit, StepOrigin};
use super::cnf::RawInputClause;
use super::search::SaturationOutcome;
use super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymId};
use crate::engines::BudgetTracker;

const MAX_CDCL_CONFLICTS: usize = 6_000;
const MAX_EUF_LEMMAS: usize = 3_000;
const MAX_GROUND_CLAUSES: usize = 8_192;
const SAT_CHAIN_CHUNK_SIZE: usize = 32;
const SAT_CHAIN_CHUNK_LIT_BUDGET: usize = 160;
const LUBY_RESTART_BASE: usize = 256;

/// 0-indexed deterministic Luby restart sequence (`1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...`).
pub(super) fn luby_seq(mut x: usize) -> usize {
    let mut size = 1usize;
    let mut seq = 0u32;
    while size < x.saturating_add(1) && seq < 30 {
        seq += 1;
        size = (size << 1) | 1;
    }
    while size.saturating_sub(1) != x && seq > 0 {
        size >>= 1;
        seq -= 1;
        if x >= size {
            x -= size;
        }
    }
    1usize << seq
}

pub(super) enum GroundCdclOutcome {
    Refuted(SaturationOutcome),
    CompleteSat {
        work_used: usize,
        clauses_generated: usize,
    },
    Unknown {
        work_used: usize,
        clauses_generated: usize,
    },
}

#[derive(Clone)]
pub(super) enum SatClauseProof {
    Input(ClauseId),
    EufLemma(ClauseId),
    /// Ordered binary resolution chain: `chain[0].1` is the root clause, and each subsequent
    /// `(pivot_var, other_sat_cid)` resolves the running clause with `other_sat_cid` on `pivot_var`.
    Derived(Vec<(usize, usize)>),
}

#[derive(Clone)]
pub(super) struct SatClause {
    pub(super) lits: Vec<u32>,
    pub(super) proof: SatClauseProof,
}

#[inline]
pub(super) fn lit_var(lit: u32) -> usize {
    (lit >> 1) as usize
}

#[inline]
pub(super) fn lit_neg(lit: u32) -> u32 {
    lit ^ 1
}

#[inline]
pub(super) fn lit_is_pos(lit: u32) -> bool {
    (lit & 1) == 0
}

#[inline]
pub(super) fn make_lit(var: usize, positive: bool) -> u32 {
    ((var as u32) << 1) | u32::from(!positive)
}

pub(super) enum SatModelOutcome {
    Sat,
    Unsat(usize),
    BudgetExceeded,
}

pub(super) struct CdclSolver {
    pub(super) num_vars: usize,
    pub(super) clauses: Vec<SatClause>,
    /// `val[v]`: `0` = unassigned, `1` = true, `-1` = false.
    pub(super) val: Vec<i8>,
    /// Saved polarity for phase-saving (`true` = positive).
    saved_phase: Vec<bool>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    trail: Vec<u32>,
    trail_pos: Vec<usize>,
    trail_lim: Vec<usize>,
    qhead: usize,
    watches: Vec<Vec<usize>>,
    activity: Vec<f64>,
    var_inc: f64,
    pub(super) last_conflicts: usize,
}

impl CdclSolver {
    pub(super) fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            clauses: Vec::new(),
            val: vec![0; num_vars],
            saved_phase: vec![false; num_vars],
            level: vec![0; num_vars],
            reason: vec![None; num_vars],
            trail: Vec::with_capacity(num_vars),
            trail_pos: vec![0; num_vars],
            trail_lim: Vec::new(),
            qhead: 0,
            watches: vec![Vec::new(); num_vars * 2],
            activity: vec![0.0; num_vars],
            var_inc: 1.0,
            last_conflicts: 0,
        }
    }

    #[inline]
    pub(super) fn has_complete_model(&self) -> bool {
        self.trail.len() == self.num_vars && self.qhead == self.trail.len()
    }

    /// Dynamically allocate a new propositional variable (for incremental In-Loop AVATAR / Lazy EPR).
    pub(super) fn ensure_var(&mut self) -> usize {
        self.ensure_var_with_phase(true)
    }

    pub(super) fn ensure_var_with_phase(&mut self, default_phase: bool) -> usize {
        let v = self.num_vars;
        self.num_vars += 1;
        self.val.push(0);
        self.saved_phase.push(default_phase);
        self.level.push(0);
        self.reason.push(None);
        self.trail_pos.push(0);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.activity.push(0.0);
        v
    }

    #[inline]
    pub(super) fn eval_lit(&self, lit: u32) -> i8 {
        let v = self.val[lit_var(lit)];
        if lit_is_pos(lit) {
            v
        } else {
            -v
        }
    }

    /// Add a new clause incrementally while preserving the current SAT model whenever
    /// 2WL invariants hold across all backtrack levels (zero unnecessary restarts!).
    /// Returns `Ok((cid, backtracked))` or `Err(confl_cid)` on immediate level-0 conflict.
    pub(super) fn add_clause_dynamic(
        &mut self,
        mut lits: Vec<u32>,
        proof: SatClauseProof,
    ) -> Result<(usize, bool), usize> {
        lits.sort_unstable();
        lits.dedup();
        if self.decision_level() > 0 && self.qhead == self.trail.len() && lits.len() >= 2 {
            let mut min_true: Option<(usize, usize)> = None;
            let mut second_true: Option<usize> = None;
            let mut un1: Option<usize> = None;
            let mut un2: Option<usize> = None;
            let mut max_false: Option<(usize, usize)> = None;
            for (i, &l) in lits.iter().enumerate() {
                match self.eval_lit(l) {
                    1 => {
                        let lv = self.level[lit_var(l)];
                        match min_true {
                            None => min_true = Some((i, lv)),
                            Some((old_i, old_lv)) => {
                                if lv < old_lv {
                                    second_true = Some(old_i);
                                    min_true = Some((i, lv));
                                } else if second_true.is_none() {
                                    second_true = Some(i);
                                }
                            }
                        }
                    }
                    0 => {
                        if un1.is_none() {
                            un1 = Some(i);
                        } else if un2.is_none() {
                            un2 = Some(i);
                        }
                    }
                    _ => {
                        let lv = self.level[lit_var(l)];
                        if max_false.is_none_or(|(_, old_lv)| lv > old_lv) {
                            max_false = Some((i, lv));
                        }
                    }
                }
            }
            let watch_pair = if let Some((t_idx, t_lvl)) = min_true {
                if let Some(s_idx) = second_true.or(un1) {
                    Some((t_idx, s_idx))
                } else if let Some((f_idx, f_lvl)) = max_false {
                    (f_lvl >= t_lvl).then_some((t_idx, f_idx))
                } else {
                    None
                }
            } else if let (Some(u1), Some(u2)) = (un1, un2) {
                Some((u1, u2))
            } else {
                None
            };
            if let Some((w0, w1)) = watch_pair {
                if w0 != 0 {
                    lits.swap(0, w0);
                }
                let w1_adj = if w1 == 0 { w0 } else { w1 };
                if w1_adj != 1 {
                    lits.swap(1, w1_adj);
                }
                let cid = self.clauses.len();
                self.watches[lits[0] as usize].push(cid);
                self.watches[lits[1] as usize].push(cid);
                self.clauses.push(SatClause { lits, proof });
                return Ok((cid, false));
            }
        }
        self.backtrack(0);
        // Propagate any pending level-0 units first.
        if let Some(c) = self.propagate() {
            return Err(c);
        }
        let cid = self.add_clause_level0(lits, proof)?;
        if let Some(c) = self.propagate() {
            return Err(c);
        }
        Ok((cid, true))
    }

    /// Incrementally solve to a complete model (every variable `0..num_vars` assigned)
    /// or level-0 UNSAT, keeping all learned 1-UIP clauses across calls!
    /// Avoids aggressive restarts because incremental callers (`herbrand.rs` and short
    /// UNSAT-core proof-trimming passes) rely on stable trails and compact proof DAGs.
    pub(super) fn solve_for_model(&mut self, max_conflicts: usize) -> SatModelOutcome {
        self.solve_for_model_inner(max_conflicts, None)
    }

    /// Variant of `solve_for_model` with deterministic Luby restarts (`restart_base > 0`) for
    /// UNSAT-core proof trimming and active in-loop symmetry lifting.
    pub(super) fn solve_for_model_luby(
        &mut self,
        max_conflicts: usize,
        restart_base: usize,
        restart_idx: &mut usize,
    ) -> SatModelOutcome {
        self.solve_for_model_inner(max_conflicts, Some((restart_base, restart_idx)))
    }

    fn solve_for_model_inner(
        &mut self,
        max_conflicts: usize,
        mut luby: Option<(usize, &mut usize)>,
    ) -> SatModelOutcome {
        let mut conflicts = 0usize;
        let mut since_restart = 0usize;
        let mut restart_limit = luby
            .as_ref()
            .map_or(usize::MAX, |(base, idx)| base.saturating_mul(luby_seq(**idx)));
        self.last_conflicts = 0;
        loop {
            if let Some(mut confl_cid) = self.propagate() {
                loop {
                    conflicts += 1;
                    since_restart += 1;
                    self.last_conflicts = conflicts;
                    if conflicts > max_conflicts {
                        return SatModelOutcome::BudgetExceeded;
                    }
                    if self.decision_level() == 0 {
                        return SatModelOutcome::Unsat(confl_cid);
                    }
                    let (learned, bt_level, chain) = self.analyze_conflict(confl_cid, true);
                    self.backtrack(bt_level);
                    self.add_learned_and_enqueue(learned, chain);
                    match self.propagate() {
                        Some(next_c) => confl_cid = next_c,
                        None => break,
                    }
                }
                if since_restart >= restart_limit {
                    if self.decision_level() > 0 {
                        self.backtrack(0);
                    }
                    since_restart = 0;
                    if let Some((base, ref mut idx)) = luby {
                        **idx = idx.saturating_add(1);
                        restart_limit = base.saturating_mul(luby_seq(**idx));
                    }
                }
            }
            let Some(dec_lit) = self.pick_branch_lit() else {
                return SatModelOutcome::Sat;
            };
            self.new_decision_level();
            let ok = self.enqueue(dec_lit, None);
            debug_assert!(ok);
        }
    }

    /// Materialize 1-literal arena proofs for all decision-level-0 falsified ground equalities
    /// `u != v` currently on `self.trail`, storing `canon_pair(u, v) -> unit_cid` in `out` so
    /// in-loop `herbrand.rs` / `epr.rs` relational instances can strip distinctness guards immediately!
    pub(super) fn harvest_l0_diseq_units(
        &self,
        var_atoms: &[FoAtom],
        arena: &mut ClauseArena,
        out: &mut HashMap<(FoTerm, FoTerm), ClauseId>,
        max_arena: usize,
    ) {
        let lvl0_end = self.trail_lim.first().copied().unwrap_or(self.trail.len());
        if lvl0_end == 0 {
            return;
        }
        let mut unit_cid: HashMap<usize, ClauseId> = HashMap::new();
        for &tlit in &self.trail[..lvl0_end] {
            let v = lit_var(tlit);
            let Some(rcid) = self.reason[v] else {
                continue;
            };
            let leaf_cid = match self.clauses[rcid].proof {
                SatClauseProof::Input(c) | SatClauseProof::EufLemma(c) => c,
                SatClauseProof::Derived(_) => continue,
            };
            let mut other_steps: Vec<(usize, ClauseId)> = Vec::new();
            let mut seen_ov: HashSet<usize> = HashSet::new();
            let mut all_ok = true;
            for &ql in &self.clauses[rcid].lits {
                let ov = lit_var(ql);
                if ov == v || !seen_ov.insert(ov) {
                    continue;
                }
                if let Some(&uc) = unit_cid.get(&ov) {
                    other_steps.push((0usize, uc));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok || arena.len() + 4 >= max_arena {
                continue;
            }
            let u_cid = if other_steps.is_empty() && arena.get(leaf_cid).lits.len() == 1 {
                leaf_cid
            } else {
                let Some(atom) = var_atoms.get(v) else {
                    continue;
                };
                // Only materialize derived unit chains if they lead to an equality disequality
                // (avoids unnecessary arena allocations for non-equality level-0 units).
                if !matches!(atom, FoAtom::Eq(..)) {
                    continue;
                }
                let u_lit = FoLit {
                    positive: lit_is_pos(tlit),
                    atom: atom.clone(),
                };
                if other_steps.len() > 32 {
                    continue;
                }
                arena.alloc(
                    vec![u_lit],
                    StepOrigin::SatChain {
                        conflict: leaf_cid,
                        steps: other_steps,
                    },
                    0,
                    1,
                )
            };
            unit_cid.insert(v, u_cid);
            if !lit_is_pos(tlit) {
                if let Some(FoAtom::Eq(l, r)) = var_atoms.get(v) {
                    if l != r {
                        out.entry(super::sym_lift::canon_term_pair(l, r))
                            .or_insert(u_cid);
                    }
                }
            }
        }
    }

    pub(super) fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    pub(super) fn enqueue(&mut self, lit: u32, reason: Option<usize>) -> bool {
        let ev = self.eval_lit(lit);
        if ev != 0 {
            return ev > 0;
        }
        let v = lit_var(lit);
        self.val[v] = if lit_is_pos(lit) { 1 } else { -1 };
        self.saved_phase[v] = lit_is_pos(lit);
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail_pos[v] = self.trail.len();
        self.trail.push(lit);
        true
    }

    pub(super) fn new_decision_level(&mut self) {
        self.trail_lim.push(self.trail.len());
    }

    pub(super) fn backtrack(&mut self, target_level: usize) {
        if self.decision_level() <= target_level {
            return;
        }
        let cut = self.trail_lim[target_level];
        while self.trail.len() > cut {
            let lit = self.trail.pop().unwrap();
            let v = lit_var(lit);
            self.val[v] = 0;
            self.reason[v] = None;
        }
        self.trail_lim.truncate(target_level);
        self.qhead = self.trail.len();
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    fn decay_activities(&mut self) {
        self.var_inc *= 1.05;
    }

    /// Add an input or theory clause at decision level 0.
    /// Returns `Err(confl_cid)` if it causes an immediate level-0 conflict.
    pub(super) fn add_clause_level0(
        &mut self,
        mut lits: Vec<u32>,
        proof: SatClauseProof,
    ) -> Result<usize, usize> {
        // Dedup & order non-falsified literals first so 2WL invariant holds even when
        // some literals are already falsified at level 0!
        lits.sort_unstable();
        lits.dedup();
        if lits.len() >= 2 {
            lits.sort_by_key(|&a| std::cmp::Reverse(self.eval_lit(a)));
        }
        let cid = self.clauses.len();
        self.clauses.push(SatClause {
            lits: lits.clone(),
            proof,
        });
        if lits.is_empty() {
            return Err(cid);
        }
        if lits.len() == 1 {
            if !self.enqueue(lits[0], Some(cid)) {
                return Err(cid);
            }
            return Ok(cid);
        }
        self.watches[lits[0] as usize].push(cid);
        self.watches[lits[1] as usize].push(cid);
        // Check if already unit or falsified under current level-0 trail.
        let mut unassigned = Vec::new();
        let mut satisfied = false;
        for &l in &lits {
            match self.eval_lit(l) {
                1 => {
                    satisfied = true;
                    break;
                }
                0 => unassigned.push(l),
                _ => {}
            }
        }
        if !satisfied {
            if unassigned.is_empty() {
                return Err(cid);
            }
            if unassigned.len() == 1 && !self.enqueue(unassigned[0], Some(cid)) {
                return Err(cid);
            }
        }
        Ok(cid)
    }

    /// Two-watched-literal unit propagation. Returns `Some(conflict_cid)` on conflict.
    pub(super) fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = lit_neg(p);
            let mut ws = std::mem::take(&mut self.watches[false_lit as usize]);
            let mut i = 0usize;
            let mut confl: Option<usize> = None;

            while i < ws.len() {
                let cid = ws[i];
                // Make sure `false_lit` is in `cl.lits[1]`.
                if self.clauses[cid].lits[0] == false_lit {
                    self.clauses[cid].lits.swap(0, 1);
                }
                let first = self.clauses[cid].lits[0];
                if self.eval_lit(first) > 0 {
                    i += 1;
                    continue;
                }
                // Try to find a replacement non-false watch in `cl.lits[2..]`.
                let cl_len = self.clauses[cid].lits.len();
                let mut found = false;
                for k in 2..cl_len {
                    let cand = self.clauses[cid].lits[k];
                    if self.eval_lit(cand) >= 0 {
                        self.clauses[cid].lits.swap(1, k);
                        self.watches[cand as usize].push(cid);
                        ws.swap_remove(i);
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                // Clause is either unit (`first`) or conflicting!
                i += 1;
                if !self.enqueue(first, Some(cid)) {
                    confl = Some(cid);
                    break;
                }
            }
            // Restore remaining watches onto `false_lit`.
            if self.watches[false_lit as usize].is_empty() {
                self.watches[false_lit as usize] = ws;
            } else {
                self.watches[false_lit as usize].extend(ws);
            }
            if confl.is_some() {
                return confl;
            }
        }
        None
    }

    /// Analyze a conflict at `decision_level() == 0` into an exact resolution chain to `□`.
    pub(super) fn analyze_level0_unsat(&self, confl_cid: usize) -> Vec<(usize, usize)> {
        let mut chain = vec![(0usize, confl_cid)];
        let mut l0_seen = vec![false; self.num_vars];
        for &l in &self.clauses[confl_cid].lits {
            l0_seen[lit_var(l)] = true;
        }
        for ti in (0..self.trail.len()).rev() {
            let v = lit_var(self.trail[ti]);
            if l0_seen[v] {
                if let Some(rcid) = self.reason[v] {
                    chain.push((v, rcid));
                    for &q in &self.clauses[rcid].lits {
                        let qv = lit_var(q);
                        if qv != v {
                            l0_seen[qv] = true;
                        }
                    }
                }
            }
        }
        chain
    }

    /// Standard 1-UIP conflict analysis with exact resolution-chain logging (including
    /// transitive level-0 literal elimination so the chain derives EXACTLY `learned`).
    /// When `recursive_min` is `true` (Tier-2), upgrades 1-level local minimization to
    /// memoized transitive reason-graph minimization (MiniSat-style), appending all eliminated
    /// `level >= 1` variables in strictly descending `trail_pos` order for 100% `SatChain` soundness!
    pub(super) fn analyze_conflict(
        &mut self,
        confl_cid: usize,
        recursive_min: bool,
    ) -> (Vec<u32>, usize, Vec<(usize, usize)>) {
        let cur_level = self.decision_level();
        let mut chain = vec![(0usize, confl_cid)];
        let mut learned = vec![0u32]; // slot 0 reserved for 1-UIP
        let mut seen = vec![false; self.num_vars];
        let mut level0_vars: Vec<usize> = Vec::new();
        let mut counter = 0usize;
        let mut p_opt: Option<u32> = None;
        let mut cur_cid = confl_cid;
        let mut trail_idx = self.trail.len();

        loop {
            let lits = self.clauses[cur_cid].lits.clone();
            for q in lits {
                let v = lit_var(q);
                if p_opt.is_some_and(|p| lit_var(p) == v) {
                    continue;
                }
                if !seen[v] {
                    seen[v] = true;
                    self.bump_var(v);
                    let lv = self.level[v];
                    if lv == cur_level {
                        counter += 1;
                    } else if lv > 0 {
                        learned.push(q);
                    } else {
                        level0_vars.push(v);
                    }
                }
            }
            loop {
                trail_idx -= 1;
                let tlit = self.trail[trail_idx];
                if seen[lit_var(tlit)] {
                    p_opt = Some(tlit);
                    break;
                }
            }
            let p = p_opt.unwrap();
            let pv = lit_var(p);
            seen[pv] = false;
            counter -= 1;
            if counter == 0 {
                learned[0] = lit_neg(p);
                break;
            }
            let rcid = self.reason[pv].expect("non-decision literal must have reason");
            chain.push((pv, rcid));
            cur_cid = rcid;
        }

        // 1-UIP clause minimization with exact reverse-trail resolution logging:
        if learned.len() >= 3 {
            let mut in_learned = vec![false; self.num_vars];
            for &l in &learned[1..] {
                in_learned[lit_var(l)] = true;
            }
            let mut removed = vec![false; self.num_vars];
            if recursive_min {
                // Memoized recursive reason-graph minimization (0 = unknown, 1 = poison, 2 = redundant).
                let mut state = vec![0u8; self.num_vars];
                let mut elim_vars: Vec<usize> = Vec::new();
                for &q in &learned[1..] {
                    let v = lit_var(q);
                    if self.reason[v].is_none() {
                        state[v] = 1;
                        continue;
                    }
                    let mut stack: Vec<usize> = vec![v];
                    let mut expanded: Vec<usize> = Vec::new();
                    let mut l0_tmp: Vec<usize> = Vec::new();
                    let mut ok = true;
                    let mut steps = 0usize;
                    while let Some(u) = stack.pop() {
                        let Some(rcid) = self.reason[u] else {
                            ok = false;
                            break;
                        };
                        expanded.push(u);
                        for &r in &self.clauses[rcid].lits {
                            let rv = lit_var(r);
                            if rv == u {
                                continue;
                            }
                            if self.level[rv] == 0 {
                                l0_tmp.push(rv);
                                continue;
                            }
                            if in_learned[rv] || state[rv] == 2 {
                                continue;
                            }
                            if state[rv] == 1 || self.reason[rv].is_none() {
                                ok = false;
                                break;
                            }
                            steps += 1;
                            if steps > 64 {
                                ok = false;
                                break;
                            }
                            if !expanded.contains(&rv) {
                                stack.push(rv);
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    if ok {
                        removed[v] = true;
                        for u in expanded {
                            state[u] = 2;
                            elim_vars.push(u);
                        }
                        level0_vars.extend(l0_tmp);
                    } else {
                        state[v] = 1;
                    }
                }
                if !elim_vars.is_empty() {
                    // Append ALL eliminated `level >= 1` reason steps in strictly descending
                    // `trail_pos` order so every variable is resolved BEFORE any antecedent in
                    // its reason clause!
                    elim_vars.sort_unstable_by(|&a, &b| self.trail_pos[b].cmp(&self.trail_pos[a]));
                    elim_vars.dedup();
                    for v in elim_vars {
                        if let Some(rcid) = self.reason[v] {
                            chain.push((v, rcid));
                        }
                    }
                }
            } else {
                let mut order: Vec<u32> = learned[1..].to_vec();
                order.sort_unstable_by(|&a, &b| {
                    self.trail_pos[lit_var(b)].cmp(&self.trail_pos[lit_var(a)])
                });
                for q in order {
                    let v = lit_var(q);
                    let Some(rcid) = self.reason[v] else {
                        continue;
                    };
                    let redundant = self.clauses[rcid].lits.iter().all(|&r| {
                        let rv = lit_var(r);
                        rv == v || self.level[rv] == 0 || in_learned[rv]
                    });
                    if redundant {
                        removed[v] = true;
                        chain.push((v, rcid));
                        for &r in &self.clauses[rcid].lits {
                            let rv = lit_var(r);
                            if rv != v && self.level[rv] == 0 {
                                level0_vars.push(rv);
                            }
                        }
                    }
                }
            }
            let mut write = 1usize;
            for read in 1..learned.len() {
                if !removed[lit_var(learned[read])] {
                    learned[write] = learned[read];
                    write += 1;
                }
            }
            learned.truncate(write);
        }

        // Resolve away all omitted level-0 falsified literals in reverse trail order.
        if !level0_vars.is_empty() {
            let lvl0_end = self.trail_lim.first().copied().unwrap_or(self.trail.len());
            let mut l0_seen = vec![false; self.num_vars];
            for v in level0_vars {
                l0_seen[v] = true;
            }
            for ti in (0..lvl0_end).rev() {
                let v = lit_var(self.trail[ti]);
                if l0_seen[v] {
                    if let Some(rcid) = self.reason[v] {
                        chain.push((v, rcid));
                        for &q in &self.clauses[rcid].lits {
                            let qv = lit_var(q);
                            if qv != v {
                                l0_seen[qv] = true;
                            }
                        }
                    }
                }
            }
        }

        // Compute backtrack level and place a literal of that level in `learned[1]`.
        let bt_level = if learned.len() == 1 {
            0
        } else {
            let mut best_idx = 1usize;
            let mut best_lvl = self.level[lit_var(learned[1])];
            for (k, &literal) in learned.iter().enumerate().skip(2) {
                let lk = self.level[lit_var(literal)];
                if lk > best_lvl {
                    best_lvl = lk;
                    best_idx = k;
                }
            }
            learned.swap(1, best_idx);
            best_lvl
        };

        self.decay_activities();
        (learned, bt_level, chain)
    }

    pub(super) fn pick_branch_lit(&self) -> Option<u32> {
        let mut best_v: Option<usize> = None;
        let mut best_act = -1.0f64;
        for v in 0..self.num_vars {
            if self.val[v] == 0 && self.activity[v] > best_act {
                best_act = self.activity[v];
                best_v = Some(v);
            }
        }
        best_v.map(|v| make_lit(v, self.saved_phase[v]))
    }

    /// Add a newly-learned 1-UIP clause after backtracking to `bt_level`, attach watches,
    /// and enqueue its asserting literal `learned[0]`.
    pub(super) fn add_learned_and_enqueue(&mut self, learned: Vec<u32>, chain: Vec<(usize, usize)>) -> usize {
        let cid = self.clauses.len();
        let uip = learned[0];
        if learned.len() >= 2 {
            self.watches[learned[0] as usize].push(cid);
            self.watches[learned[1] as usize].push(cid);
        }
        self.clauses.push(SatClause {
            lits: learned,
            proof: SatClauseProof::Derived(chain),
        });
        let ok = self.enqueue(uip, Some(cid));
        debug_assert!(ok);
        cid
    }

    /// Add an EUF conflict clause (every literal currently false in the assignment), backjump
    /// to its highest literal level, and prepare it for immediate conflict analysis.
    pub(super) fn add_euf_conflict_clause(&mut self, mut lits: Vec<u32>, arena_cid: ClauseId) -> usize {
        lits.sort_unstable();
        lits.dedup();
        // Sort descending by decision level so `lits[0]` and `lits[1]` have the highest levels.
        lits.sort_by(|&a, &b| self.level[lit_var(b)].cmp(&self.level[lit_var(a)]));
        let max_lvl = lits.first().map(|&l| self.level[lit_var(l)]).unwrap_or(0);
        if self.decision_level() > max_lvl {
            self.backtrack(max_lvl);
        }
        let cid = self.clauses.len();
        if lits.len() >= 2 {
            self.watches[lits[0] as usize].push(cid);
            self.watches[lits[1] as usize].push(cid);
        }
        self.clauses.push(SatClause {
            lits,
            proof: SatClauseProof::EufLemma(arena_cid),
        });
        cid
    }
}

// ---------------------------------------------------------------------------
// Lightweight Ground EUF Solver (Congruence Closure + Proof-Forest Explainer)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum EufEdge {
    AssertedEq(u32), // positive SAT literal (`2 * var`) of asserted `l = r`
    Congruence(u32, u32),
}

/// Adapter so `EufTemplate` and `check_euf_conflicts` operate zero-copy over both
/// `&[FoAtom]` (ground/EPR passes) and `&[SatAtom]` (in-loop AVATAR with non-ground components).
pub(super) trait AsFoAtom {
    fn as_fo_atom(&self) -> Option<&FoAtom>;
}

impl AsFoAtom for FoAtom {
    #[inline]
    fn as_fo_atom(&self) -> Option<&FoAtom> {
        Some(self)
    }
}

impl AsFoAtom for SatAtom {
    #[inline]
    fn as_fo_atom(&self) -> Option<&FoAtom> {
        match self {
            SatAtom::Ground(a) => Some(a),
            SatAtom::Comp(_) => None,
        }
    }
}

/// Static pre-interned ground term template built ONCE before the CDCL loop so every
/// `check_euf_conflicts` call operates purely on dense `u32` IDs with zero `FoTerm`
/// hashing, zero `FoTerm` cloning, and zero recursion!
pub(super) struct EufTemplate {
    pub(super) nodes: Vec<(SymId, Vec<u32>)>,
    pub(super) pred_atom_count: usize,
    /// `true` iff every non-nullary function and repeated non-nullary predicate was CC-safe
    /// (so passing EUF consistency without conflicts is a complete ground EUF check).
    pub(super) complete: bool,
    base_use_list: Vec<Vec<u32>>,
    base_sig_table: HashMap<(SymId, Vec<u32>), u32>,
    pub(super) eq_var_ids: Vec<(usize, u32, u32)>,
    pred_groups: Vec<Vec<(usize, Vec<u32>)>>,
}

impl EufTemplate {
    /// Fail-closed bounded builder for in-loop AVATAR EUF propagation.
    /// Returns `None` if there are no ground equalities or if term depth / `max_nodes` / `max_visits` is exceeded.
    /// Only symbols where `is_cc_safe(sym)` holds participate in function/predicate congruence;
    /// non-CC-safe arity-`>= 1` terms (e.g., Skolems, Tseitin defs) are interned as opaque leaves
    /// so equality transitivity still holds without emitting unreconstructable congruence lemmas.
    pub(super) fn try_build<A: AsFoAtom>(
        var_atoms: &[A],
        is_cc_safe: impl Fn(SymId) -> bool,
        max_nodes: usize,
        max_visits: usize,
    ) -> Option<Self> {
        let mut eq_vars: Vec<usize> = Vec::new();
        let mut pred_vars_by_sym: BTreeMap<SymId, Vec<usize>> = BTreeMap::new();
        for (v, raw_atom) in var_atoms.iter().enumerate() {
            let Some(atom) = raw_atom.as_fo_atom() else {
                continue;
            };
            match atom {
                FoAtom::Eq(_, _) => eq_vars.push(v),
                FoAtom::Pred(sym, args) if !args.is_empty() => {
                    pred_vars_by_sym.entry(*sym).or_default().push(v);
                }
                _ => {}
            }
        }
        if eq_vars.is_empty() {
            return None;
        }
        Self::build_inner(
            var_atoms,
            &eq_vars,
            &pred_vars_by_sym,
            &is_cc_safe,
            max_nodes,
            max_visits,
        )
    }

    fn build(
        var_atoms: &[FoAtom],
        eq_vars: &[usize],
        pred_vars_by_sym: &BTreeMap<SymId, Vec<usize>>,
        is_cc_safe: &impl Fn(SymId) -> bool,
    ) -> Option<Self> {
        Self::build_inner(
            var_atoms,
            eq_vars,
            pred_vars_by_sym,
            is_cc_safe,
            65_536,
            262_144,
        )
    }

    fn build_inner<A: AsFoAtom>(
        var_atoms: &[A],
        eq_vars: &[usize],
        pred_vars_by_sym: &BTreeMap<SymId, Vec<usize>>,
        is_cc_safe: &impl Fn(SymId) -> bool,
        max_nodes: usize,
        max_visits: usize,
    ) -> Option<Self> {
        let mut const_to_id: HashMap<SymId, u32> = HashMap::new();
        let mut opaque_to_id: HashMap<&FoTerm, u32> = HashMap::new();
        let mut nodes: Vec<(SymId, Vec<u32>)> = Vec::new();
        let mut base_use_list: Vec<Vec<u32>> = Vec::new();
        let mut base_sig_table: HashMap<(SymId, Vec<u32>), u32> = HashMap::new();
        let mut visits = 0usize;
        let mut complete = true;

        fn count_term_visits(
            term: &FoTerm,
            depth: usize,
            visits: &mut usize,
            max_visits: usize,
        ) -> bool {
            *visits += 1;
            if depth == 0 || *visits > max_visits {
                return false;
            }
            match term {
                FoTerm::Var(_) => false,
                FoTerm::App(_, args) => args
                    .iter()
                    .all(|a| count_term_visits(a, depth - 1, visits, max_visits)),
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn intern_bounded<'a>(
            term: &'a FoTerm,
            depth: usize,
            max_nodes: usize,
            max_visits: usize,
            visits: &mut usize,
            complete: &mut bool,
            is_cc_safe: &impl Fn(SymId) -> bool,
            const_to_id: &mut HashMap<SymId, u32>,
            opaque_to_id: &mut HashMap<&'a FoTerm, u32>,
            nodes: &mut Vec<(SymId, Vec<u32>)>,
            base_use_list: &mut Vec<Vec<u32>>,
            base_sig_table: &mut HashMap<(SymId, Vec<u32>), u32>,
        ) -> Option<u32> {
            *visits += 1;
            if depth == 0 || *visits > max_visits {
                return None;
            }
            let FoTerm::App(sym, args) = term else {
                return None;
            };
            if args.is_empty() {
                if let Some(&id) = const_to_id.get(sym) {
                    return Some(id);
                }
                if nodes.len() >= max_nodes {
                    return None;
                }
                let id = nodes.len() as u32;
                nodes.push((*sym, Vec::new()));
                base_use_list.push(Vec::new());
                const_to_id.insert(*sym, id);
                return Some(id);
            }
            if !is_cc_safe(*sym) {
                // Opaque leaf: preserves equality transitivity without firing CC across
                // non-congruence-safe symbols (e.g., Skolem functions, Tseitin defs).
                *complete = false;
                if !args
                    .iter()
                    .all(|a| count_term_visits(a, depth - 1, visits, max_visits))
                {
                    return None;
                }
                if let Some(&id) = opaque_to_id.get(term) {
                    return Some(id);
                }
                if nodes.len() >= max_nodes {
                    return None;
                }
                let id = nodes.len() as u32;
                nodes.push((*sym, Vec::new()));
                base_use_list.push(Vec::new());
                opaque_to_id.insert(term, id);
                return Some(id);
            }
            let mut child_ids = Vec::with_capacity(args.len());
            for a in args {
                child_ids.push(intern_bounded(
                    a,
                    depth - 1,
                    max_nodes,
                    max_visits,
                    visits,
                    complete,
                    is_cc_safe,
                    const_to_id,
                    opaque_to_id,
                    nodes,
                    base_use_list,
                    base_sig_table,
                )?);
            }
            let key = (*sym, child_ids);
            if let Some(&id) = base_sig_table.get(&key) {
                return Some(id);
            }
            if nodes.len() >= max_nodes {
                return None;
            }
            let id = nodes.len() as u32;
            for &c in &key.1 {
                let uses = &mut base_use_list[c as usize];
                if uses.last() != Some(&id) {
                    uses.push(id);
                }
            }
            nodes.push((*sym, key.1.clone()));
            base_use_list.push(Vec::new());
            base_sig_table.insert(key, id);
            Some(id)
        }

        let mut eq_var_ids = Vec::with_capacity(eq_vars.len());
        for &v in eq_vars {
            if let Some(FoAtom::Eq(l, r)) = var_atoms[v].as_fo_atom() {
                let lid = intern_bounded(
                    l,
                    64,
                    max_nodes,
                    max_visits,
                    &mut visits,
                    &mut complete,
                    is_cc_safe,
                    &mut const_to_id,
                    &mut opaque_to_id,
                    &mut nodes,
                    &mut base_use_list,
                    &mut base_sig_table,
                )?;
                let rid = intern_bounded(
                    r,
                    64,
                    max_nodes,
                    max_visits,
                    &mut visits,
                    &mut complete,
                    is_cc_safe,
                    &mut const_to_id,
                    &mut opaque_to_id,
                    &mut nodes,
                    &mut base_use_list,
                    &mut base_sig_table,
                )?;
                eq_var_ids.push((v, lid, rid));
            }
        }

        let mut pred_groups = Vec::new();
        let mut pred_atom_count = 0usize;
        for (&sym, vars) in pred_vars_by_sym {
            if vars.len() < 2 {
                continue;
            }
            if !is_cc_safe(sym) {
                if vars.iter().any(|&v| {
                    matches!(var_atoms[v].as_fo_atom(), Some(FoAtom::Pred(_, args)) if !args.is_empty())
                }) {
                    complete = false;
                }
                continue;
            }
            let mut group = Vec::with_capacity(vars.len());
            for &v in vars {
                if let Some(FoAtom::Pred(_, args)) = var_atoms[v].as_fo_atom() {
                    if !args.is_empty() {
                        let mut ids = Vec::with_capacity(args.len());
                        for a in args {
                            ids.push(intern_bounded(
                                a,
                                64,
                                max_nodes,
                                max_visits,
                                &mut visits,
                                &mut complete,
                                is_cc_safe,
                                &mut const_to_id,
                                &mut opaque_to_id,
                                &mut nodes,
                                &mut base_use_list,
                                &mut base_sig_table,
                            )?);
                        }
                        group.push((v, ids));
                    }
                }
            }
            if group.len() >= 2 {
                pred_atom_count += group.len();
                pred_groups.push(group);
            }
        }

        Some(Self {
            nodes,
            pred_atom_count,
            complete,
            base_use_list,
            base_sig_table,
            eq_var_ids,
            pred_groups,
        })
    }
}

pub(super) struct FoEuf {
    /// Union-find representative.
    uf_parent: Vec<u32>,
    /// Members in each equivalence class (only valid on UF roots).
    uf_members: Vec<Vec<u32>>,
    /// Parent `App` term IDs using this equivalence class (only valid on UF roots).
    use_list: Vec<Vec<u32>>,
    /// Signature table mapping `(sym, rep_args)` -> canonical `App` term ID.
    sig_table: HashMap<(SymId, Vec<u32>), u32>,
    /// Uncompressed proof forest for minimal premise explanation.
    pf_parent: Vec<Option<(u32, EufEdge)>>,
    pending: VecDeque<(u32, u32, EufEdge)>,
}

impl FoEuf {
    pub(super) fn new(n: usize) -> Self {
        Self {
            uf_parent: (0..n as u32).collect(),
            uf_members: (0..n as u32).map(|i| vec![i]).collect(),
            use_list: vec![Vec::new(); n],
            sig_table: HashMap::with_capacity(n),
            pf_parent: vec![None; n],
            pending: VecDeque::new(),
        }
    }

    fn reset(&mut self, tpl: &EufTemplate) {
        let n = tpl.nodes.len();
        self.pending.clear();
        for i in 0..n {
            self.uf_parent[i] = i as u32;
            self.pf_parent[i] = None;
            let m = &mut self.uf_members[i];
            m.clear();
            m.push(i as u32);
            let u = &mut self.use_list[i];
            u.clear();
            u.extend_from_slice(&tpl.base_use_list[i]);
        }
        self.sig_table.clear();
        for (k, &v) in &tpl.base_sig_table {
            self.sig_table.insert(k.clone(), v);
        }
    }

    #[inline]
    fn find(&self, mut x: u32) -> u32 {
        while self.uf_parent[x as usize] != x {
            x = self.uf_parent[x as usize];
        }
        x
    }

    fn reroot_pf(&mut self, node: u32) {
        let mut chain: Vec<(u32, u32, EufEdge)> = Vec::new();
        let mut cur = node;
        while let Some((p, edge)) = self.pf_parent[cur as usize] {
            chain.push((cur, p, edge));
            cur = p;
        }
        self.pf_parent[node as usize] = None;
        for (child, parent, edge) in chain.into_iter().rev() {
            self.pf_parent[parent as usize] = Some((child, edge));
        }
    }

    fn merge(&mut self, a: u32, b: u32, edge: EufEdge, nodes: &[(SymId, Vec<u32>)]) {
        self.pending.push_back((a, b, edge));
        while let Some((u, v, e)) = self.pending.pop_front() {
            let ru = self.find(u);
            let rv = self.find(v);
            if ru == rv {
                continue;
            }
            // Merge smaller UF class into larger; reroot smaller proof-forest side.
            let (small_r, big_r, small_n, big_n) =
                if self.uf_members[ru as usize].len() <= self.uf_members[rv as usize].len() {
                    (ru, rv, u, v)
                } else {
                    (rv, ru, v, u)
                };
            self.reroot_pf(small_n);
            self.pf_parent[small_n as usize] = Some((big_n, e));

            let moved_members = std::mem::take(&mut self.uf_members[small_r as usize]);
            for &m in &moved_members {
                self.uf_parent[m as usize] = big_r;
            }
            self.uf_members[big_r as usize].extend(moved_members);

            let moved_uses = std::mem::take(&mut self.use_list[small_r as usize]);
            for &p_id in &moved_uses {
                let (sym, ref children) = nodes[p_id as usize];
                let rep_args: Vec<u32> = children.iter().map(|&c| self.find(c)).collect();
                let sig = (sym, rep_args);
                if let Some(&existing) = self.sig_table.get(&sig) {
                    if self.find(existing) != self.find(p_id) {
                        self.pending.push_back((
                            p_id,
                            existing,
                            EufEdge::Congruence(p_id, existing),
                        ));
                    }
                } else {
                    self.sig_table.insert(sig, p_id);
                }
            }
            self.use_list[big_r as usize].extend(moved_uses);
        }
    }

    fn explain(&self, a: u32, b: u32, nodes: &[(SymId, Vec<u32>)], out_eq_lits: &mut Vec<u32>) {
        if a == b {
            return;
        }
        let mut work = vec![(a, b)];
        let mut visited_pairs: HashSet<(u32, u32)> = HashSet::new();
        while let Some((x, y)) = work.pop() {
            if x == y {
                continue;
            }
            let pair = if x < y { (x, y) } else { (y, x) };
            if !visited_pairs.insert(pair) {
                continue;
            }
            // Collect ancestors of `x` in the proof forest to find the lowest common ancestor.
            let mut anc_x: HashSet<u32> = HashSet::new();
            let mut cur = x;
            anc_x.insert(cur);
            while let Some((p, _)) = self.pf_parent[cur as usize] {
                anc_x.insert(p);
                cur = p;
            }
            let mut lca = y;
            while !anc_x.contains(&lca) {
                let Some((p, _)) = self.pf_parent[lca as usize] else {
                    break;
                };
                lca = p;
            }
            for mut walk in [x, y] {
                while walk != lca {
                    let Some((p, edge)) = self.pf_parent[walk as usize] else {
                        break;
                    };
                    match edge {
                        EufEdge::AssertedEq(sat_lit) => out_eq_lits.push(sat_lit),
                        EufEdge::Congruence(u, v) => {
                            let (_, ref ca) = nodes[u as usize];
                            let (_, ref cb) = nodes[v as usize];
                            for (&aa, &bb) in ca.iter().zip(cb.iter()) {
                                if aa != bb {
                                    work.push((aa, bb));
                                }
                            }
                        }
                    }
                    walk = p;
                }
            }
        }
    }
}

/// Check EUF consistency of the current SAT assignment using pre-interned `tpl` + reusable
/// `euf` scratch state, returning 0 or more minimal EUF conflict clauses `(sat_lits, fo_lits)`.
pub(super) fn check_euf_conflicts<A: AsFoAtom>(
    tpl: &EufTemplate,
    euf: &mut FoEuf,
    solver: &CdclSolver,
    var_atoms: &[A],
    max_conflicts: usize,
) -> Vec<(Vec<u32>, Vec<FoLit>)> {
    euf.reset(tpl);

    // 1. Merge all TRUE positive equalities (pure integer UF/CC, zero FoTerm hashing!).
    for &(v, lid, rid) in &tpl.eq_var_ids {
        if solver.val[v] > 0 {
            euf.merge(lid, rid, EufEdge::AssertedEq(make_lit(v, true)), &tpl.nodes);
        }
    }

    let mut conflicts: Vec<(Vec<u32>, Vec<FoLit>)> = Vec::new();
    let mut prem_lits: Vec<u32> = Vec::new();

    // 2. Check all FALSE equalities (asserted disequalities `a != b`).
    for &(v, lid, rid) in &tpl.eq_var_ids {
        if solver.val[v] < 0 && euf.find(lid) == euf.find(rid) {
            prem_lits.clear();
            euf.explain(lid, rid, &tpl.nodes, &mut prem_lits);
            prem_lits.sort_unstable();
            prem_lits.dedup();
            let mut sat_lits = Vec::with_capacity(prem_lits.len() + 1);
            let mut fo_lits = Vec::with_capacity(prem_lits.len() + 1);
            let mut all_ok = true;
            for &pl in &prem_lits {
                let Some(atom) = var_atoms[lit_var(pl)].as_fo_atom() else {
                    debug_assert!(false, "EUF explanation referenced non-ground SAT atom");
                    all_ok = false;
                    break;
                };
                sat_lits.push(lit_neg(pl));
                fo_lits.push(FoLit {
                    positive: false,
                    atom: atom.clone(),
                });
            }
            if !all_ok {
                continue;
            }
            if let Some(atom) = var_atoms[v].as_fo_atom() {
                sat_lits.push(make_lit(v, true));
                fo_lits.push(FoLit {
                    positive: true,
                    atom: atom.clone(),
                });
                conflicts.push((sat_lits, fo_lits));
                if conflicts.len() >= max_conflicts {
                    return conflicts;
                }
            }
        }
    }

    // 3. Check predicate congruence conflicts: `P(ā)` TRUE and `P(b̄)` FALSE with `a_i ==_cc b_i`.
    for group in &tpl.pred_groups {
        let mut pos_by_sig: HashMap<Vec<u32>, (usize, &[u32])> = HashMap::new();
        let mut neg_list: Vec<(usize, &[u32], Vec<u32>)> = Vec::new();
        for (v, ids) in group {
            let val = solver.val[*v];
            if val == 0 {
                continue;
            }
            let reps: Vec<u32> = ids.iter().map(|&id| euf.find(id)).collect();
            if val > 0 {
                pos_by_sig.entry(reps).or_insert((*v, ids.as_slice()));
            } else {
                neg_list.push((*v, ids.as_slice(), reps));
            }
        }
        for (nv, n_ids, n_reps) in neg_list {
            if let Some(&(pv, p_ids)) = pos_by_sig.get(&n_reps) {
                prem_lits.clear();
                for (&pi, &ni) in p_ids.iter().zip(n_ids.iter()) {
                    euf.explain(pi, ni, &tpl.nodes, &mut prem_lits);
                }
                prem_lits.sort_unstable();
                prem_lits.dedup();
                let mut sat_lits = Vec::with_capacity(prem_lits.len() + 2);
                let mut fo_lits = Vec::with_capacity(prem_lits.len() + 2);
                let mut all_ok = true;
                for &pl in &prem_lits {
                    let Some(atom) = var_atoms[lit_var(pl)].as_fo_atom() else {
                        debug_assert!(false, "EUF explanation referenced non-ground SAT atom");
                        all_ok = false;
                        break;
                    };
                    sat_lits.push(lit_neg(pl));
                    fo_lits.push(FoLit {
                        positive: false,
                        atom: atom.clone(),
                    });
                }
                if !all_ok {
                    continue;
                }
                if let (Some(pa), Some(na)) =
                    (var_atoms[pv].as_fo_atom(), var_atoms[nv].as_fo_atom())
                {
                    sat_lits.push(make_lit(pv, false));
                    fo_lits.push(FoLit {
                        positive: false,
                        atom: pa.clone(),
                    });
                    sat_lits.push(make_lit(nv, true));
                    fo_lits.push(FoLit {
                        positive: true,
                        atom: na.clone(),
                    });
                    conflicts.push((sat_lits, fo_lits));
                    if conflicts.len() >= max_conflicts {
                        return conflicts;
                    }
                }
            }
        }
    }

    conflicts
}

/// Tier-2 Eager EUF Theory Propagation (runs on already-closed `euf` after `check_euf_conflicts`
/// finds 0 conflicts): discovers unassigned `eq_vars` forced TRUE by congruence closure or FALSE
/// by an asserted disequality between their congruence classes, emitting minimal `GroundEufLemma`
/// reason clauses and enqueuing them into `solver`!
fn propagate_euf_implied(
    tpl: &EufTemplate,
    euf: &mut FoEuf,
    solver: &mut CdclSolver,
    var_atoms: &[FoAtom],
    arena: &mut ClauseArena,
    max_props: usize,
) -> usize {
    let cur_lvl = solver.decision_level();
    // Map `(min(rep_l, rep_r), max(rep_l, rep_r)) -> (vd, dl, dr)` for currently FALSE equalities.
    let mut diseq_map: HashMap<(u32, u32), (usize, u32, u32)> = HashMap::new();
    for &(vd, dl, dr) in &tpl.eq_var_ids {
        if solver.val[vd] < 0 {
            let rl = euf.find(dl);
            let rr = euf.find(dr);
            if rl != rr {
                let key = if rl < rr { (rl, rr) } else { (rr, rl) };
                diseq_map.entry(key).or_insert((vd, dl, dr));
            }
        }
    }

    let mut prem_lits: Vec<u32> = Vec::new();
    let mut props = 0usize;
    for &(v, lid, rid) in &tpl.eq_var_ids {
        if props >= max_props {
            break;
        }
        if solver.val[v] != 0 {
            continue;
        }
        let rl = euf.find(lid);
        let rr = euf.find(rid);
        if rl == rr {
            // Implied TRUE: `¬eq_1 ∨ ... ∨ +(lid = rid)`.
            prem_lits.clear();
            euf.explain(lid, rid, &tpl.nodes, &mut prem_lits);
            prem_lits.sort_unstable();
            prem_lits.dedup();
            let max_f_lvl = prem_lits
                .iter()
                .map(|&pl| solver.level[lit_var(pl)])
                .max()
                .unwrap_or(0);
            if max_f_lvl != cur_lvl {
                continue;
            }
            let prop_lit = make_lit(v, true);
            let mut sat_lits = Vec::with_capacity(prem_lits.len() + 1);
            let mut fo_lits = Vec::with_capacity(prem_lits.len() + 1);
            sat_lits.push(prop_lit);
            fo_lits.push(FoLit {
                positive: true,
                atom: var_atoms[v].clone(),
            });
            for &pl in &prem_lits {
                sat_lits.push(lit_neg(pl));
                fo_lits.push(FoLit {
                    positive: false,
                    atom: var_atoms[lit_var(pl)].clone(),
                });
            }
            if sat_lits.len() >= 2 {
                sat_lits[1..]
                    .sort_by(|&a, &b| solver.level[lit_var(b)].cmp(&solver.level[lit_var(a)]));
            }
            let lemma_cid = arena.alloc(fo_lits, StepOrigin::GroundEufLemma, 0, 0);
            let scid = solver.clauses.len();
            if sat_lits.len() >= 2 {
                solver.watches[sat_lits[0] as usize].push(scid);
                solver.watches[sat_lits[1] as usize].push(scid);
            }
            solver.clauses.push(SatClause {
                lits: sat_lits,
                proof: SatClauseProof::EufLemma(lemma_cid),
            });
            let ok = solver.enqueue(prop_lit, Some(scid));
            debug_assert!(ok);
            props += 1;
        } else {
            let key = if rl < rr { (rl, rr) } else { (rr, rl) };
            if let Some(&(vd, dl, dr)) = diseq_map.get(&key) {
                // Implied FALSE: `¬eq_1 ∨ ... ∨ +(dl = dr) ∨ ¬(lid = rid)`.
                prem_lits.clear();
                let rdl = euf.find(dl);
                if rl == rdl {
                    euf.explain(lid, dl, &tpl.nodes, &mut prem_lits);
                    euf.explain(rid, dr, &tpl.nodes, &mut prem_lits);
                } else {
                    euf.explain(lid, dr, &tpl.nodes, &mut prem_lits);
                    euf.explain(rid, dl, &tpl.nodes, &mut prem_lits);
                }
                prem_lits.sort_unstable();
                prem_lits.dedup();
                let max_f_lvl = prem_lits
                    .iter()
                    .map(|&pl| solver.level[lit_var(pl)])
                    .max()
                    .unwrap_or(0)
                    .max(solver.level[vd]);
                if max_f_lvl != cur_lvl {
                    continue;
                }
                let prop_lit = make_lit(v, false);
                let mut sat_lits = Vec::with_capacity(prem_lits.len() + 2);
                let mut fo_lits = Vec::with_capacity(prem_lits.len() + 2);
                sat_lits.push(prop_lit);
                fo_lits.push(FoLit {
                    positive: false,
                    atom: var_atoms[v].clone(),
                });
                sat_lits.push(make_lit(vd, true));
                fo_lits.push(FoLit {
                    positive: true,
                    atom: var_atoms[vd].clone(),
                });
                for &pl in &prem_lits {
                    sat_lits.push(lit_neg(pl));
                    fo_lits.push(FoLit {
                        positive: false,
                        atom: var_atoms[lit_var(pl)].clone(),
                    });
                }
                if sat_lits.len() >= 2 {
                    sat_lits[1..]
                        .sort_by(|&a, &b| solver.level[lit_var(b)].cmp(&solver.level[lit_var(a)]));
                }
                let lemma_cid = arena.alloc(fo_lits, StepOrigin::GroundEufLemma, 0, 0);
                let scid = solver.clauses.len();
                if sat_lits.len() >= 2 {
                    solver.watches[sat_lits[0] as usize].push(scid);
                    solver.watches[sat_lits[1] as usize].push(scid);
                }
                solver.clauses.push(SatClause {
                    lits: sat_lits,
                    proof: SatClauseProof::EufLemma(lemma_cid),
                });
                let ok = solver.enqueue(prop_lit, Some(scid));
                debug_assert!(ok);
                props += 1;
            }
        }
    }
    props
}

#[cfg(test)]
mod tests;

#[derive(Default)]
struct SatFrame {
    id: usize,
    next: usize,
    conflict: Option<ClauseId>,
    steps: Vec<(usize, ClauseId)>,
    chunked: Option<bool>,
    chunk_lits: usize,
    // Populated only for chains which need intermediate resolvents.
    resolvent: HashSet<u32>,
}

impl SatFrame {
    fn new(id: usize) -> Self {
        Self {
            id,
            ..Self::default()
        }
    }

    fn resolve(
        &mut self,
        chunked: bool,
        pivot: usize,
        parent: &SatClause,
        cid: ClauseId,
        arena: &ClauseArena,
        atom_at: &impl Fn(usize) -> Option<SatAtom>,
    ) -> Option<()> {
        if self.next == 0 {
            self.conflict = Some(cid);
            if chunked {
                self.resolvent.extend(&parent.lits);
            }
        } else {
            let key = atom_at(pivot)?.canonical_key();
            let idx = arena
                .sat_lits(cid)
                .iter()
                .position(|l| l.atom.canonical_key() == key)?;
            if chunked {
                let lit = *parent.lits.iter().find(|&&l| lit_var(l) == pivot)?;
                if !self.resolvent.remove(&lit_neg(lit)) {
                    return Some(());
                }
                self.resolvent
                    .extend(parent.lits.iter().copied().filter(|&l| lit_var(l) != pivot));
            }
            self.chunk_lits = self.chunk_lits.saturating_add(parent.lits.len() + 2);
            self.steps.push((idx, cid));
        }
        Some(())
    }
}

/// Collect reachable nodes from `root` in strict topological (postorder) order.
/// Returns `None` if any `Derived` edge breaks acyclicity (`pid >= id`).
fn collect_reachable_topo(root: usize, clauses: &[SatClause]) -> Option<Vec<usize>> {
    if root >= clauses.len() {
        return None;
    }
    let mut state = vec![0u8; clauses.len()]; // 0 = unseen, 1 = visiting, 2 = done
    let mut topo = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((id, expanded)) = stack.pop() {
        if expanded {
            if state[id] != 2 {
                state[id] = 2;
                topo.push(id);
            }
            continue;
        }
        if state[id] == 2 {
            continue;
        }
        if state[id] == 1 {
            return None;
        }
        state[id] = 1;
        stack.push((id, true));
        if let SatClauseProof::Derived(chain) = &clauses[id].proof {
            for &(_, pid) in chain {
                if pid >= id {
                    return None;
                }
                if state[pid] == 0 {
                    stack.push((pid, false));
                } else if state[pid] == 1 {
                    return None;
                }
            }
        }
    }
    Some(topo)
}

/// Densely compact a CDCL proof DAG to only nodes reachable from `root` in topological order.
fn compact_sat_dag(root: usize, clauses: &[SatClause]) -> Option<(Vec<SatClause>, usize)> {
    if root >= clauses.len() || !clauses[root].lits.is_empty() {
        return None;
    }
    let topo = collect_reachable_topo(root, clauses)?;
    let mut remap = vec![usize::MAX; clauses.len()];
    let mut out = Vec::with_capacity(topo.len());
    for old_id in topo {
        let new_id = out.len();
        remap[old_id] = new_id;
        let cl = &clauses[old_id];
        let proof = match &cl.proof {
            SatClauseProof::Input(c) => SatClauseProof::Input(*c),
            SatClauseProof::EufLemma(c) => SatClauseProof::EufLemma(*c),
            SatClauseProof::Derived(chain) => {
                let mut nchain = Vec::with_capacity(chain.len());
                for &(piv, pid) in chain {
                    let np = remap[pid];
                    if np >= new_id {
                        return None;
                    }
                    nchain.push((piv, np));
                }
                SatClauseProof::Derived(nchain)
            }
        };
        out.push(SatClause {
            lits: cl.lits.clone(),
            proof,
        });
    }
    let new_root = remap[root];
    if new_root >= out.len() || !out[new_root].lits.is_empty() {
        return None;
    }
    Some((out, new_root))
}

/// Strictly verified left-associative resolution chain rebuilder.
/// Drops dead steps (pivot already absent), subsumes prefixes when a parent clause lacks
/// the pivot, stops early on empty clause, and rejects any tautology or mismatched polarity.
fn rebuild_chain_forward(
    mapped_chain: &[(usize, usize)],
    new_clauses: &[SatClause],
    start_from: usize,
    mut should_skip: impl FnMut(usize, usize, usize) -> bool,
) -> Option<(Vec<u32>, Vec<(usize, usize)>)> {
    if start_from >= mapped_chain.len() {
        return None;
    }
    let start_pid = mapped_chain[start_from].1;
    let mut cur_lits: HashSet<u32> = new_clauses.get(start_pid)?.lits.iter().copied().collect();
    let mut out_chain: Vec<(usize, usize)> = vec![(0, start_pid)];
    if cur_lits.is_empty() {
        return Some((Vec::new(), out_chain));
    }
    for (step_idx, &(piv, pid_new)) in mapped_chain.iter().enumerate().skip(start_from + 1) {
        if should_skip(step_idx, piv, pid_new) {
            continue;
        }
        let p_lits = &new_clauses.get(pid_new)?.lits;
        if p_lits.is_empty() {
            return Some((Vec::new(), vec![(0, pid_new)]));
        }
        let pos_p = make_lit(piv, true);
        let neg_p = make_lit(piv, false);
        let has_pos = cur_lits.contains(&pos_p);
        let has_neg = cur_lits.contains(&neg_p);
        if !has_pos && !has_neg {
            // Pivot already eliminated earlier in the chain -> dead resolution step.
            continue;
        }
        if has_pos && has_neg {
            return None;
        }
        let l_cur = if has_pos { pos_p } else { neg_p };
        let l_other = lit_neg(l_cur);
        if !p_lits.contains(&l_other) {
            if !p_lits.contains(&l_cur) {
                // Strengthened parent lacks the pivot completely -> subsumes the prefix!
                cur_lits.clear();
                cur_lits.extend(p_lits.iter().copied());
                out_chain.clear();
                out_chain.push((0, pid_new));
                continue;
            }
            return None;
        }
        // Reject tautological resolvents cleanly.
        for &ql in p_lits {
            if ql != l_other && cur_lits.contains(&lit_neg(ql)) {
                return None;
            }
        }
        cur_lits.remove(&l_cur);
        for &ql in p_lits {
            if ql != l_other {
                cur_lits.insert(ql);
            }
        }
        out_chain.push((piv, pid_new));
        if cur_lits.is_empty() {
            break;
        }
    }
    let mut res: Vec<u32> = cur_lits.into_iter().collect();
    res.sort_unstable();
    Some((res, out_chain))
}

/// Fontaine–Merz–Paleo (2011) `LowerUnits` (LU): lower every shared unit clause (`use_count >= 2`,
/// at most one unit per variable) out of interior resolution chains and re-resolve it AT MOST ONCE
/// at the proof root in reverse topological order. Strictly verified at every step.
fn lower_units_pass(root: usize, clauses: &[SatClause]) -> Option<(Vec<SatClause>, usize)> {
    let topo = collect_reachable_topo(root, clauses)?;
    let mut use_count = vec![0usize; clauses.len()];
    for &id in &topo {
        if let SatClauseProof::Derived(chain) = &clauses[id].proof {
            for &(_, pid) in chain {
                use_count[pid] = use_count[pid].saturating_add(1);
            }
        }
    }
    let mut units: Vec<(usize, u32)> = Vec::new();
    let mut unit_rank: Vec<Option<usize>> = vec![None; clauses.len()];
    let mut seen_unit_var: HashSet<usize> = HashSet::new();
    for &id in &topo {
        if id != root && clauses[id].lits.len() == 1 && use_count[id] >= 2 {
            let ul = clauses[id].lits[0];
            if seen_unit_var.insert(lit_var(ul)) {
                unit_rank[id] = Some(units.len());
                units.push((id, ul));
            }
        }
    }
    if units.is_empty() {
        return None;
    }

    let mut remap = vec![usize::MAX; clauses.len()];
    let mut new_clauses: Vec<SatClause> = Vec::with_capacity(topo.len() + 2);
    let mut skipped_any = false;

    for &id in &topo {
        match &clauses[id].proof {
            SatClauseProof::Input(c) => {
                let nid = new_clauses.len();
                new_clauses.push(SatClause {
                    lits: clauses[id].lits.clone(),
                    proof: SatClauseProof::Input(*c),
                });
                remap[id] = nid;
            }
            SatClauseProof::EufLemma(c) => {
                let nid = new_clauses.len();
                new_clauses.push(SatClause {
                    lits: clauses[id].lits.clone(),
                    proof: SatClauseProof::EufLemma(*c),
                });
                remap[id] = nid;
            }
            SatClauseProof::Derived(chain) => {
                if chain.is_empty() {
                    return None;
                }
                let mapped: Vec<(usize, usize)> =
                    chain.iter().map(|&(piv, pid)| (piv, remap[pid])).collect();
                let my_rank = unit_rank[id];
                let can_skip_orig = |orig_pid: usize| -> bool {
                    match (unit_rank[orig_pid], my_rank) {
                        (Some(r_u), Some(r_self)) => r_u < r_self,
                        (Some(_), None) => true,
                        _ => false,
                    }
                };
                // If `chain[0].1` itself is a lowered unit resolved at step 1, start at step 1.
                let start_from = if chain.len() >= 2
                    && can_skip_orig(chain[0].1)
                    && clauses[chain[0].1].lits.len() == 1
                    && lit_var(clauses[chain[0].1].lits[0]) == chain[1].0
                {
                    1usize
                } else {
                    0usize
                };
                let mut local_skipped = start_from > 0;
                let rebuilt = rebuild_chain_forward(&mapped, &new_clauses, start_from, |idx, _, _| {
                    let orig_pid = chain[idx].1;
                    if can_skip_orig(orig_pid) {
                        local_skipped = true;
                        true
                    } else {
                        false
                    }
                })
                .or_else(|| {
                    // Fallback for this node only: keep lowered units if skipping caused a
                    // local tautology (still 100% sound since all prior nodes are in `new_clauses`).
                    local_skipped = false;
                    rebuild_chain_forward(&mapped, &new_clauses, 0, |_, _, _| false)
                })?;
                if local_skipped {
                    skipped_any = true;
                }
                let (res, out_chain) = rebuilt;
                let nid = if out_chain.len() == 1 {
                    out_chain[0].1
                } else {
                    let idx = new_clauses.len();
                    new_clauses.push(SatClause {
                        lits: res.clone(),
                        proof: SatClauseProof::Derived(out_chain),
                    });
                    idx
                };
                remap[id] = nid;
                if res.is_empty() && id != root {
                    return compact_sat_dag(nid, &new_clauses);
                }
            }
        }
    }
    if !skipped_any {
        return None;
    }

    let mut cur_id = remap[root];
    let mut cur_lits: HashSet<u32> = new_clauses[cur_id].lits.iter().copied().collect();
    if !cur_lits.is_empty() {
        let mut bottom_chain: Vec<(usize, usize)> = vec![(0, cur_id)];
        for &(orig_u, orig_ul) in units.iter().rev() {
            let need_lit = lit_neg(orig_ul);
            if !cur_lits.contains(&need_lit) {
                continue;
            }
            let u_new = remap[orig_u];
            let u_lits = &new_clauses[u_new].lits;
            if u_lits.is_empty() {
                return compact_sat_dag(u_new, &new_clauses);
            }
            if !u_lits.contains(&orig_ul) {
                if !u_lits.contains(&need_lit) {
                    cur_lits.clear();
                    cur_lits.extend(u_lits.iter().copied());
                    bottom_chain.clear();
                    bottom_chain.push((0, u_new));
                    if cur_lits.is_empty() {
                        break;
                    }
                    continue;
                }
                return None;
            }
            for &ql in u_lits {
                if ql != orig_ul && cur_lits.contains(&lit_neg(ql)) {
                    return None;
                }
            }
            cur_lits.remove(&need_lit);
            for &ql in u_lits {
                if ql != orig_ul {
                    cur_lits.insert(ql);
                }
            }
            bottom_chain.push((lit_var(orig_ul), u_new));
            if cur_lits.is_empty() {
                break;
            }
        }
        if !cur_lits.is_empty() {
            return None;
        }
        cur_id = if bottom_chain.len() == 1 {
            bottom_chain[0].1
        } else {
            let idx = new_clauses.len();
            new_clauses.push(SatClause {
                lits: Vec::new(),
                proof: SatClauseProof::Derived(bottom_chain),
            });
            idx
        };
    }
    compact_sat_dag(cur_id, &new_clauses)
}

/// Fontaine–Merz–Paleo (2011) `RecyclePivotsWithIntersection` (RPI): compute per-node
/// guaranteed-resolved literal sets `R_out` in reverse topological order (with exact opposite-
/// literal subtraction `(R_out \ {l_other}) ∪ {l_self}` to preserve regularity), prune redundant
/// resolution steps whose pivot is guaranteed resolved downstream, and strictly verify the
/// reconstructed DAG in one forward pass.
fn recycle_pivots_pass(root: usize, clauses: &[SatClause]) -> Option<(Vec<SatClause>, usize)> {
    const MAX_R_OUT_SIZE: usize = 192;
    let topo = collect_reachable_topo(root, clauses)?;

    // 1. Precompute exact left-pivot polarity `step_left_lit[id][k]` for each `Derived` chain.
    let mut step_left_lit: Vec<Vec<Option<u32>>> = vec![Vec::new(); clauses.len()];
    for &id in &topo {
        let SatClauseProof::Derived(chain) = &clauses[id].proof else {
            continue;
        };
        if chain.len() < 2 {
            continue;
        }
        let mut lits_left = vec![None; chain.len()];
        let mut running: HashSet<u32> = clauses[chain[0].1].lits.iter().copied().collect();
        for (k, &(piv, pid)) in chain.iter().enumerate().skip(1) {
            let pos_p = make_lit(piv, true);
            let neg_p = make_lit(piv, false);
            let p_lits = &clauses[pid].lits;
            let l_left = if running.contains(&pos_p) && p_lits.contains(&neg_p) {
                Some(pos_p)
            } else if running.contains(&neg_p) && p_lits.contains(&pos_p) {
                Some(neg_p)
            } else {
                None
            };
            lits_left[k] = l_left;
            if let Some(ll) = l_left {
                let lr = lit_neg(ll);
                running.remove(&ll);
                for &ql in p_lits {
                    if ql != lr {
                        running.insert(ql);
                    }
                }
            }
        }
        step_left_lit[id] = lits_left;
    }

    // 2. Reverse-topological intersection of `R_out` sets and pruning decisions.
    let mut r_out: Vec<Option<HashSet<u32>>> = vec![None; clauses.len()];
    let mut drop_right: Vec<Vec<bool>> = vec![Vec::new(); clauses.len()];
    let mut drop_left_start: Vec<usize> = vec![0; clauses.len()];
    let mut any_pruned = false;
    r_out[root] = Some(HashSet::new());

    let intersect_direct = |slot: &mut Option<HashSet<u32>>, src: &HashSet<u32>| match slot {
        None => *slot = Some(src.clone()),
        Some(existing) => existing.retain(|l| src.contains(l)),
    };
    let intersect_shifted = |slot: &mut Option<HashSet<u32>>,
                             src: &HashSet<u32>,
                             remove_lit: u32,
                             add_lit: u32| match slot {
        None => {
            let mut next = src.clone();
            next.remove(&remove_lit);
            if next.len() < MAX_R_OUT_SIZE {
                next.insert(add_lit);
            }
            *slot = Some(next);
        }
        Some(existing) => {
            existing.retain(|&l| l == add_lit || (l != remove_lit && src.contains(&l)));
        }
    };

    for &id in topo.iter().rev() {
        let Some(mut cur_r) = r_out[id].take() else {
            continue;
        };
        let SatClauseProof::Derived(chain) = &clauses[id].proof else {
            continue;
        };
        if chain.is_empty() {
            continue;
        }
        if chain.len() == 1 {
            intersect_direct(&mut r_out[chain[0].1], &cur_r);
            continue;
        }
        let mut drops = vec![false; chain.len()];
        let mut start_k = 0usize;
        for k in (1..chain.len()).rev() {
            let (_, pid) = chain[k];
            let Some(l_left) = step_left_lit[id][k] else {
                intersect_direct(&mut r_out[pid], &cur_r);
                continue;
            };
            let l_right = lit_neg(l_left);
            if cur_r.contains(&l_left) {
                drops[k] = true;
                any_pruned = true;
            } else if cur_r.contains(&l_right) {
                start_k = k;
                any_pruned = true;
                intersect_direct(&mut r_out[pid], &cur_r);
                break;
            } else {
                intersect_shifted(&mut r_out[pid], &cur_r, l_left, l_right);
                cur_r.remove(&l_right);
                if cur_r.len() < MAX_R_OUT_SIZE {
                    cur_r.insert(l_left);
                }
            }
        }
        if start_k == 0 {
            intersect_direct(&mut r_out[chain[0].1], &cur_r);
        }
        drop_right[id] = drops;
        drop_left_start[id] = start_k;
    }
    if !any_pruned {
        return None;
    }

    // 2b. Compute live reachability from `root` under `(drop_left_start, drop_right)` so dead
    //     orphaned subgraphs are skipped and cannot trigger spurious tautology aborts in step 3.
    let mut live = vec![false; clauses.len()];
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if id >= clauses.len() || live[id] {
            continue;
        }
        live[id] = true;
        if let SatClauseProof::Derived(chain) = &clauses[id].proof {
            if chain.is_empty() {
                return None;
            }
            let start_from = drop_left_start[id];
            if start_from >= chain.len() {
                return None;
            }
            let drops = &drop_right[id];
            let first_pid = chain[start_from].1;
            if !live[first_pid] {
                stack.push(first_pid);
            }
            for (k, &(_, pid)) in chain.iter().enumerate().skip(start_from + 1) {
                if !drops.get(k).copied().unwrap_or(false) && !live[pid] {
                    stack.push(pid);
                }
            }
        }
    }

    // 3. Single forward reconstruction & strict verification pass over live nodes only.
    let mut remap = vec![usize::MAX; clauses.len()];
    let mut new_clauses: Vec<SatClause> = Vec::with_capacity(topo.len());
    for &id in &topo {
        if !live[id] {
            continue;
        }
        match &clauses[id].proof {
            SatClauseProof::Input(c) => {
                let nid = new_clauses.len();
                new_clauses.push(SatClause {
                    lits: clauses[id].lits.clone(),
                    proof: SatClauseProof::Input(*c),
                });
                remap[id] = nid;
            }
            SatClauseProof::EufLemma(c) => {
                let nid = new_clauses.len();
                new_clauses.push(SatClause {
                    lits: clauses[id].lits.clone(),
                    proof: SatClauseProof::EufLemma(*c),
                });
                remap[id] = nid;
            }
            SatClauseProof::Derived(chain) => {
                if chain.is_empty() {
                    return None;
                }
                let start_from = drop_left_start[id];
                let drops = &drop_right[id];
                let mapped: Vec<(usize, usize)> = chain
                    .iter()
                    .enumerate()
                    .map(|(idx, &(piv, pid))| {
                        if idx == start_from
                            || (idx > start_from && !drops.get(idx).copied().unwrap_or(false))
                        {
                            (piv, remap[pid])
                        } else {
                            (piv, usize::MAX)
                        }
                    })
                    .collect();
                let (res, out_chain) =
                    rebuild_chain_forward(&mapped, &new_clauses, start_from, |idx, _, _| {
                        drops.get(idx).copied().unwrap_or(false)
                    })?;
                let nid = if out_chain.len() == 1 {
                    out_chain[0].1
                } else {
                    let idx = new_clauses.len();
                    new_clauses.push(SatClause {
                        lits: res.clone(),
                        proof: SatClauseProof::Derived(out_chain),
                    });
                    idx
                };
                remap[id] = nid;
                if res.is_empty() {
                    return compact_sat_dag(nid, &new_clauses);
                }
            }
        }
    }
    let final_root = remap[root];
    if final_root >= new_clauses.len() || !new_clauses[final_root].lits.is_empty() {
        return None;
    }
    compact_sat_dag(final_root, &new_clauses)
}

/// Linear-time 0-TCB CDCL proof-DAG compression combining `LowerUnits` (LU) and
/// `RecyclePivotsWithIntersection` (RPI) with strict chain verification.
/// Returns `Some((compressed_clauses, compressed_root))` only when `(lit_weight, steps, nodes)`
/// strictly improves over the input DAG.
pub(super) fn compress_sat_proof_dag(
    root: usize,
    clauses: &[SatClause],
) -> Option<(Vec<SatClause>, usize)> {
    const MAX_RPI_NODES: usize = 32_768;
    const MAX_RPI_STEPS: usize = 65_536;
    const MAX_LU_ONLY_NODES: usize = 98_304;
    const MAX_LU_ONLY_STEPS: usize = 196_608;

    let (orig_nodes, orig_steps, orig_lit_w, _) = inspect_sat_proof_dag(root, clauses);
    if orig_steps <= 4 || orig_nodes > MAX_LU_ONLY_NODES || orig_steps > MAX_LU_ONLY_STEPS {
        return None;
    }
    let orig_score = (orig_lit_w, orig_steps, orig_nodes);
    let mut best_score = orig_score;
    let mut best_dag: Option<(Vec<SatClause>, usize)> = None;

    // Pass 1: O(N) LowerUnits (LU) — runs even on oversized proofs up to 131k nodes / 262k steps!
    if let Some((lu_cl, lu_root)) = lower_units_pass(root, clauses) {
        let (n, s, w, _) = inspect_sat_proof_dag(lu_root, &lu_cl);
        if (w, s, n) < best_score {
            best_score = (w, s, n);
            best_dag = Some((lu_cl, lu_root));
        }
    }
    let (cur_steps, cur_nodes) = (best_score.1, best_score.2);
    if cur_nodes > MAX_RPI_NODES || cur_steps > MAX_RPI_STEPS {
        return best_dag;
    }
    // Pass 2: RecyclePivotsWithIntersection (RPI) on best DAG so far
    let rpi_cand = match &best_dag {
        Some((cl, r)) => recycle_pivots_pass(*r, cl),
        None => recycle_pivots_pass(root, clauses),
    };
    let mut rpi_improved = false;
    if let Some((rp_cl, rp_root)) = rpi_cand {
        let (n, s, w, _) = inspect_sat_proof_dag(rp_root, &rp_cl);
        if (w, s, n) < best_score {
            best_score = (w, s, n);
            best_dag = Some((rp_cl, rp_root));
            rpi_improved = true;
        }
    }
    // Pass 3: Second LowerUnits pass if RPI created newly shared units
    if rpi_improved {
        if let Some((ref cl, r)) = best_dag {
            if let Some((lu2_cl, lu2_root)) = lower_units_pass(r, cl) {
                let (n, s, w, _) = inspect_sat_proof_dag(lu2_root, &lu2_cl);
                if (w, s, n) < best_score {
                    best_dag = Some((lu2_cl, lu2_root));
                }
            }
        }
    }
    best_dag
}

/// Inspect a CDCL refutation DAG rooted at `root`: returns `(reachable_nodes, total_chain_steps,
/// weighted_lit_steps, sorted_leaf_clause_ids)` using iterative traversal (stack-safe on arbitrary depth).
fn inspect_sat_proof_dag(root: usize, clauses: &[SatClause]) -> (usize, usize, usize, Vec<usize>) {
    let mut visited = vec![false; clauses.len()];
    let mut stack = vec![root];
    let mut nodes = 0usize;
    let mut steps = 0usize;
    let mut lit_weight = 0usize;
    let mut leaves = Vec::new();
    while let Some(id) = stack.pop() {
        if id >= clauses.len() || visited[id] {
            continue;
        }
        visited[id] = true;
        nodes += 1;
        match &clauses[id].proof {
            SatClauseProof::Input(_) | SatClauseProof::EufLemma(_) => leaves.push(id),
            SatClauseProof::Derived(chain) => {
                steps = steps.saturating_add(chain.len());
                // Kernel replay cost in `prove_sat_chain_rec` scales with each parent clause's
                // literal width plus the derived clause's own curried literals.
                lit_weight = lit_weight.saturating_add(clauses[id].lits.len());
                for &(_, parent_id) in chain {
                    if parent_id < clauses.len() {
                        let parent_w = clauses[parent_id].lits.len().max(1).saturating_add(2);
                        lit_weight = lit_weight.saturating_add(parent_w);
                        if !visited[parent_id] {
                            stack.push(parent_id);
                        }
                    }
                }
            }
        }
    }
    leaves.sort_unstable();
    (nodes, steps, lit_weight, leaves)
}

enum Level0Simp {
    Unsat {
        clauses: Vec<SatClause>,
        atoms: Vec<FoAtom>,
        final_id: usize,
    },
    Simplified {
        core_atoms: Vec<FoAtom>,
        remapped: Vec<(usize, Vec<u32>, SatClauseProof)>,
        existing_sat: HashSet<Vec<u32>>,
        total_lits: usize,
    },
}

/// Run pure decision-level-0 BCP on `cur_leaves` ONCE, materializing each forced unit theorem
/// ONCE in `arena` and pre-resolving level-0 falsified literals out of every surviving leaf.
/// Eliminates repeated `sinj`/`snz`/`v_i != v_j` chains from every subsequent CDCL conflict
/// while recording `StrippedRelLeaf` + `l0_diseq_units` so `SymLiftCtx` sees pure relational clauses!
#[allow(clippy::too_many_arguments)]
fn simplify_core_level0(
    cur_clauses: &[SatClause],
    cur_atoms: &[FoAtom],
    cur_leaves: &[usize],
    arena: &mut ClauseArena,
    mut lift_ctx: Option<&mut super::sym_lift::SymLiftCtx>,
    l0_diseq_units: &mut HashMap<(FoTerm, FoTerm), ClauseId>,
    max_arena: usize,
) -> Level0Simp {
    // 1. Densely remap variables referenced by `cur_leaves`.
    let mut var_map: HashMap<usize, usize> = HashMap::new();
    let mut raw_atoms: Vec<FoAtom> = Vec::new();
    let mut raw_clauses: Vec<(usize, Vec<u32>, SatClauseProof)> =
        Vec::with_capacity(cur_leaves.len());
    for &lid in cur_leaves {
        let cl = &cur_clauses[lid];
        let mut nlits = Vec::with_capacity(cl.lits.len());
        for &l in &cl.lits {
            let ov = lit_var(l);
            let nv = *var_map.entry(ov).or_insert_with(|| {
                let id = raw_atoms.len();
                raw_atoms.push(cur_atoms[ov].clone());
                id
            });
            nlits.push(make_lit(nv, lit_is_pos(l)));
        }
        nlits.sort_unstable();
        nlits.dedup();
        raw_clauses.push((lid, nlits, cl.proof.clone()));
    }

    // 2. Run pure level-0 BCP without any branching decisions.
    let mut l0_sat = CdclSolver::new(raw_atoms.len());
    let mut l0_confl: Option<usize> = None;
    for (_, nlits, proof) in &raw_clauses {
        if let Err(c) = l0_sat.add_clause_level0(nlits.clone(), proof.clone()) {
            l0_confl = Some(c);
            break;
        }
    }
    if l0_confl.is_none() {
        l0_confl = l0_sat.propagate();
    }
    if let Some(confl) = l0_confl {
        let c_chain = l0_sat.analyze_level0_unsat(confl);
        let c_final = l0_sat.clauses.len();
        l0_sat.clauses.push(SatClause {
            lits: Vec::new(),
            proof: SatClauseProof::Derived(c_chain),
        });
        return Level0Simp::Unsat {
            clauses: l0_sat.clauses,
            atoms: raw_atoms,
            final_id: c_final,
        };
    }

    // 3. Fast path: no level-0 propagations -> deduplicate and return zero-overhead.
    if l0_sat.trail.is_empty() || arena.len() + l0_sat.trail.len() + raw_clauses.len() >= max_arena {
        let mut existing_sat: HashSet<Vec<u32>> = HashSet::with_capacity(raw_clauses.len());
        let mut remapped = Vec::with_capacity(raw_clauses.len());
        let mut total_lits = 0usize;
        for (lid, nlits, proof) in raw_clauses {
            if existing_sat.insert(nlits.clone()) {
                total_lits = total_lits.saturating_add(nlits.len());
                remapped.push((lid, nlits, proof));
            }
        }
        return Level0Simp::Simplified {
            core_atoms: raw_atoms,
            remapped,
            existing_sat,
            total_lits,
        };
    }

    // 4. Materialize one 1-literal theorem `unit_cid[v]` per level-0 trail literal in forward order.
    let mut unit_cid: Vec<Option<ClauseId>> = vec![None; raw_atoms.len()];
    for &tlit in &l0_sat.trail {
        let v = lit_var(tlit);
        let Some(rcid) = l0_sat.reason[v] else {
            continue;
        };
        let leaf_cid = match l0_sat.clauses[rcid].proof {
            SatClauseProof::Input(c) | SatClauseProof::EufLemma(c) => c,
            SatClauseProof::Derived(_) => continue,
        };
        let mut other_steps: Vec<(usize, ClauseId)> = Vec::new();
        let mut seen_ov: HashSet<usize> = HashSet::new();
        let mut all_ok = true;
        for &ql in &l0_sat.clauses[rcid].lits {
            let ov = lit_var(ql);
            if ov == v || !seen_ov.insert(ov) {
                continue;
            }
            if let Some(uc) = unit_cid[ov] {
                other_steps.push((0usize, uc));
            } else {
                all_ok = false;
                break;
            }
        }
        if !all_ok || arena.len() + 4 >= max_arena {
            continue;
        }
        let u_cid = if other_steps.is_empty() && arena.get(leaf_cid).lits.len() == 1 {
            leaf_cid
        } else {
            let u_lit = FoLit {
                positive: lit_is_pos(tlit),
                atom: raw_atoms[v].clone(),
            };
            let mut cur_cid = leaf_cid;
            let mut cur_lits = arena.get(leaf_cid).lits.clone();
            if other_steps.is_empty() {
                cur_cid = arena.alloc(
                    vec![u_lit],
                    StepOrigin::SatChain {
                        conflict: cur_cid,
                        steps: Vec::new(),
                    },
                    0,
                    1,
                );
            } else {
                for chunk in other_steps.chunks(32) {
                    let killed: std::collections::BTreeSet<(bool, FoAtom)> = chunk
                        .iter()
                        .map(|&(_, uc)| {
                            let ul = &arena.get(uc).lits[0];
                            (!ul.positive, ul.atom.canonical_eq_key())
                        })
                        .collect();
                    cur_lits.retain(|l| !killed.contains(&(l.positive, l.atom.canonical_eq_key())));
                    let target = if cur_lits.len() == 1 {
                        vec![u_lit.clone()]
                    } else {
                        cur_lits.clone()
                    };
                    cur_cid = arena.alloc(
                        target,
                        StepOrigin::SatChain {
                            conflict: cur_cid,
                            steps: chunk.to_vec(),
                        },
                        0,
                        1,
                    );
                }
            }
            if arena.get(cur_cid).lits.len() != 1 {
                continue;
            }
            cur_cid
        };
        unit_cid[v] = Some(u_cid);
        if !lit_is_pos(tlit) {
            if let FoAtom::Eq(l, r) = &raw_atoms[v] {
                if l != r {
                    l0_diseq_units
                        .entry(super::sym_lift::canon_term_pair(l, r))
                        .or_insert(u_cid);
                }
            }
        }
    }

    // 5. Strip level-0 falsified literals out of every surviving leaf and drop satisfied leaves.
    let mut stripped_raw: Vec<(usize, Vec<u32>, SatClauseProof)> =
        Vec::with_capacity(raw_clauses.len());
    for (lid, nlits, proof) in raw_clauses {
        if nlits.iter().any(|&l| l0_sat.eval_lit(l) > 0) {
            continue;
        }
        let mut kept = Vec::with_capacity(nlits.len());
        let mut falsified = Vec::new();
        for &l in &nlits {
            if l0_sat.eval_lit(l) < 0 {
                falsified.push(l);
            } else {
                kept.push(l);
            }
        }
        if falsified.is_empty() {
            stripped_raw.push((lid, kept, proof));
            continue;
        }
        let orig_cid = match proof {
            SatClauseProof::Input(c) | SatClauseProof::EufLemma(c) => c,
            SatClauseProof::Derived(_) => {
                stripped_raw.push((lid, nlits, proof));
                continue;
            }
        };
        let mut falsified_units: HashMap<(bool, FoAtom), (ClauseId, super::term::FoLit)> =
            HashMap::with_capacity(falsified.len());
        let mut seen_fv: HashSet<usize> = HashSet::new();
        let mut all_units_ready = true;
        let mut all_pos_eq_guards = true;
        let mut new_guards: Vec<(FoTerm, FoTerm)> = Vec::new();
        for &fl in &falsified {
            let fv = lit_var(fl);
            if !seen_fv.insert(fv) {
                continue;
            }
            let Some(uc) = unit_cid[fv] else {
                all_units_ready = false;
                break;
            };
            let u_lits = &arena.get(uc).lits;
            if u_lits.len() != 1 {
                all_units_ready = false;
                break;
            }
            let u_lit = &u_lits[0];
            falsified_units.insert(
                (!u_lit.positive, u_lit.atom.canonical_eq_key()),
                (uc, u_lit.clone()),
            );
            if lit_is_pos(fl) {
                if let FoAtom::Eq(l, r) = &raw_atoms[fv] {
                    if l != r {
                        new_guards.push(super::sym_lift::canon_term_pair(l, r));
                    } else {
                        all_pos_eq_guards = false;
                    }
                } else {
                    all_pos_eq_guards = false;
                }
            } else {
                all_pos_eq_guards = false;
            }
        }
        if !all_units_ready || arena.len() + (falsified_units.len() / 32) + 4 >= max_arena {
            stripped_raw.push((lid, nlits, proof));
            continue;
        }
        // Only emit `StepOrigin::UnitCut` when neither `orig_cid` nor any unit `uc` lives in
        // `arena.sat_clauses` (AVATAR split/export clauses encode `sat_lits`, not `clause.lits`!).
        let can_unit_cut = !arena.sat_clauses.contains_key(&orig_cid)
            && !matches!(
                arena.get(orig_cid).origin,
                StepOrigin::AvatarExport { .. } | StepOrigin::AvatarSplit { .. }
            )
            && falsified_units
                .values()
                .all(|&(uc, _)| !arena.sat_clauses.contains_key(&uc));
        let cur_cid = if can_unit_cut {
            let orig_lits = &arena.get(orig_cid).lits;
            let mut unit_cuts: Vec<(usize, ClauseId, u32, bool, super::term::FoSubst)> =
                Vec::with_capacity(falsified_units.len());
            let mut surv_lits: Vec<super::term::FoLit> = Vec::with_capacity(kept.len());
            let mut cut_ok = true;
            for (lit_idx, o_lit) in orig_lits.iter().enumerate() {
                let key = (o_lit.positive, o_lit.atom.canonical_eq_key());
                if let Some((uc, u_lit)) = falsified_units.get(&key) {
                    if o_lit.atom == u_lit.atom {
                        unit_cuts.push((lit_idx, *uc, 0, false, super::term::FoSubst::new()));
                    } else if o_lit.atom.eq_mod_symm(&u_lit.atom) {
                        unit_cuts.push((lit_idx, *uc, 0, true, super::term::FoSubst::new()));
                    } else {
                        cut_ok = false;
                        break;
                    }
                } else {
                    surv_lits.push(o_lit.clone());
                }
            }
            if !cut_ok || unit_cuts.is_empty() || surv_lits.len() != kept.len() {
                stripped_raw.push((lid, nlits, proof));
                continue;
            }
            arena.alloc(
                surv_lits,
                StepOrigin::UnitCut {
                    parent: orig_cid,
                    cuts: unit_cuts,
                },
                0,
                1,
            )
        } else {
            let steps: Vec<(usize, ClauseId)> =
                falsified_units.values().map(|&(uc, _)| (0usize, uc)).collect();
            let mark = arena.len();
            let mut cur_cid = orig_cid;
            let mut cur_lits = arena.get(orig_cid).lits.clone();
            for chunk in steps.chunks(32) {
                let killed: std::collections::BTreeSet<(bool, FoAtom)> = chunk
                    .iter()
                    .map(|&(_, uc)| {
                        let ul = &arena.get(uc).lits[0];
                        (!ul.positive, ul.atom.canonical_eq_key())
                    })
                    .collect();
                cur_lits.retain(|l| !killed.contains(&(l.positive, l.atom.canonical_eq_key())));
                cur_cid = arena.alloc(
                    cur_lits.clone(),
                    StepOrigin::SatChain {
                        conflict: cur_cid,
                        steps: chunk.to_vec(),
                    },
                    0,
                    1,
                );
            }
            if arena.get(cur_cid).lits.len() != kept.len() {
                arena.truncate(mark);
                stripped_raw.push((lid, nlits, proof));
                continue;
            }
            cur_cid
        };
        if all_pos_eq_guards {
            if let Some(lc) = lift_ctx.as_deref_mut() {
                if let Some((parent, subst, mut prev_guards)) =
                    lc.resolve_relational_leaf(arena, orig_cid)
                {
                    prev_guards.extend(new_guards);
                    lc.stripped_leaves.insert(
                        cur_cid,
                        super::sym_lift::StrippedRelLeaf {
                            parent,
                            subst,
                            guards: prev_guards,
                        },
                    );
                }
            }
        }
        stripped_raw.push((lid, kept, SatClauseProof::Input(cur_cid)));
    }

    // 6. Re-densify variables over the remaining unassigned atoms and deduplicate clauses!
    let mut dense_map: HashMap<usize, usize> = HashMap::new();
    let mut core_atoms: Vec<FoAtom> = Vec::new();
    let mut remapped: Vec<(usize, Vec<u32>, SatClauseProof)> =
        Vec::with_capacity(stripped_raw.len());
    let mut existing_sat: HashSet<Vec<u32>> = HashSet::with_capacity(stripped_raw.len());
    let mut total_lits = 0usize;
    for (lid, klits, proof) in stripped_raw {
        let mut dlits = Vec::with_capacity(klits.len());
        for l in klits {
            let rv = lit_var(l);
            let dv = *dense_map.entry(rv).or_insert_with(|| {
                let id = core_atoms.len();
                core_atoms.push(raw_atoms[rv].clone());
                id
            });
            dlits.push(make_lit(dv, lit_is_pos(l)));
        }
        dlits.sort_unstable();
        dlits.dedup();
        if existing_sat.insert(dlits.clone()) {
            total_lits = total_lits.saturating_add(dlits.len());
            remapped.push((lid, dlits, proof));
        }
    }
    Level0Simp::Simplified {
        core_atoms,
        remapped,
        existing_sat,
        total_lits,
    }
}

/// Finalize a level-0 CDCL conflict into a materialized `ClauseArena` empty clause,
/// applying up to 6 iterative multi-order UNSAT-core proof-trimming passes (plus level-0
/// unit pre-simplification and active in-loop 0-TCB `UniversalLift` symmetry compression when
/// `lift_ctx` is provided) on non-trivial proofs (`total_chain_steps > 80`) to drastically
/// shrink Herbrand/EPR/EUF proof DAGs so they fit cleanly within `felix-kernel` limits.
/// Always keeps the strictly smallest proof DAG found (monotonic improvement, 0-TCB).
pub(super) fn finalize_sat_unsat_proof(
    confl_cid: usize,
    sat: &mut CdclSolver,
    var_atoms: &[FoAtom],
    arena: &mut ClauseArena,
    trim_cap: usize,
    mut lift_ctx: Option<&mut super::sym_lift::SymLiftCtx>,
    mut charge: impl FnMut(usize) -> bool,
) -> Option<ClauseId> {
    let chain = sat.analyze_level0_unsat(confl_cid);
    let final_id = sat.clauses.len();
    sat.clauses.push(SatClause {
        lits: Vec::new(),
        proof: SatClauseProof::Derived(chain),
    });

    let lift_overhead = |leaves: &[usize],
                         clauses: &[SatClause],
                         arena: &ClauseArena,
                         lc: Option<&super::sym_lift::SymLiftCtx>|
     -> (usize, usize) {
        let Some(lc) = lc else {
            return (0, 0);
        };
        if lc.lift_inner_steps.is_empty() && lc.stripped_leaves.is_empty() {
            return (0, 0);
        }
        let mut seen = HashSet::new();
        let mut extra_steps = 0usize;
        let mut direct_guard_steps = 0usize;
        for &lid in leaves {
            if let Some(SatClause {
                proof: SatClauseProof::Input(cid),
                ..
            }) = clauses.get(lid)
            {
                if let Some(info) = lc.stripped_leaves.get(cid) {
                    let is_direct = match &arena.get(*cid).origin {
                        StepOrigin::DirectGuardStrip { .. } => true,
                        StepOrigin::DedupLit { parent, .. } => matches!(
                            arena.get(*parent).origin,
                            StepOrigin::DirectGuardStrip { .. }
                        ),
                        _ => false,
                    };
                    if is_direct {
                        direct_guard_steps =
                            direct_guard_steps.saturating_add(info.guards.len());
                    } else {
                        extra_steps = extra_steps.saturating_add(info.guards.len());
                    }
                }
                if let Some(lparent) = lc.lift_parent_of(arena, *cid) {
                    if seen.insert(lparent) {
                        extra_steps = extra_steps.saturating_add(
                            lc.lift_inner_steps.get(&lparent).copied().unwrap_or(0),
                        );
                    }
                }
            }
        }
        (
            extra_steps
                .saturating_mul(3)
                .saturating_add(direct_guard_steps),
            extra_steps.saturating_add(direct_guard_steps),
        )
    };

    let mut best_core: Option<(Vec<SatClause>, Vec<FoAtom>, usize)> = None;

    if trim_cap >= 8 {
        let (orig_nodes, orig_steps, orig_lit_w, orig_leaves) =
            inspect_sat_proof_dag(final_id, &sat.clauses);
        let (ol_w, ol_s) = lift_overhead(&orig_leaves, &sat.clauses, arena, lift_ctx.as_deref());
        let mut best_score = (
            orig_lit_w.saturating_add(ol_w),
            orig_steps.saturating_add(ol_s),
            orig_nodes,
        );
        let mut cur_core: Option<(Vec<SatClause>, Vec<FoAtom>, Vec<usize>, usize)> = None;
        // Fast linear-time LU + RPI compression BEFORE iterative trimming (and even on
        // medium proofs `40 < orig_steps <= 80` that skip multi-pass core re-solving!).
        if orig_steps > 40 {
            if let Some((comp_cl, comp_root)) = compress_sat_proof_dag(final_id, &sat.clauses) {
                let (cn, cs, cw, clv) = inspect_sat_proof_dag(comp_root, &comp_cl);
                let (cl_w, cl_s) =
                    lift_overhead(&clv, &comp_cl, arena, lift_ctx.as_deref());
                let comp_score = (cw.saturating_add(cl_w), cs.saturating_add(cl_s), cn);
                if comp_score < best_score {
                    best_score = comp_score;
                    best_core = Some((comp_cl.clone(), var_atoms.to_vec(), comp_root));
                    cur_core = Some((comp_cl, var_atoms.to_vec(), clv, comp_root));
                }
            }
        }
        let mut l0_diseq_units: HashMap<(FoTerm, FoTerm), ClauseId> = lift_ctx
            .as_deref()
            .map_or_else(HashMap::new, |lc| lc.l0_diseq_units.clone());
        let search_lift_count = lift_ctx.as_deref().map_or(0, |lc| lc.lifted.len());
        let mut referenced_search_lifts: HashSet<ClauseId> = HashSet::new();
        if let Some(lc) = lift_ctx.as_deref() {
            if !lc.lifted.is_empty() {
                for &lid in &orig_leaves {
                    let cid_opt = match sat.clauses[lid].proof {
                        SatClauseProof::Input(c) | SatClauseProof::EufLemma(c) => Some(c),
                        SatClauseProof::Derived(_) => None,
                    };
                    if let Some(c) = cid_opt {
                        if let Some(lp) = lc.lift_parent_of(arena, c) {
                            referenced_search_lifts.insert(lp);
                        }
                    }
                }
            }
        }
        let deep_proof = orig_steps > 2_000 || search_lift_count > 0;
        if deep_proof {
            if let Some(lc) = lift_ctx.as_deref_mut() {
                lc.enable_deep_limits();
            }
        }
        let max_lift_rounds = if deep_proof { 16usize } else { 8usize };
        if orig_steps > 80 && !orig_leaves.is_empty() && orig_leaves.len() <= 16_384 {
            let max_passes = if trim_cap >= 1_024 {
                6usize
            } else if trim_cap >= 384 {
                4usize
            } else {
                2usize
            };
            let mut trim_work_left = if deep_proof {
                trim_cap.min(16_384)
            } else if orig_steps > 2_000 {
                trim_cap.min(3_072)
            } else {
                trim_cap.min(1_024)
            };
            let lift_max_arena = arena.len().saturating_add(32_768);
            let mut consecutive_timeouts = 0usize;
            for pass in 0..max_passes {
                let (cur_clauses, cur_atoms, cur_leaves): (
                    &[SatClause],
                    &[FoAtom],
                    &[usize],
                ) = match &cur_core {
                    Some((cl, at, lv, _)) => (cl.as_slice(), at.as_slice(), lv.as_slice()),
                    None => (&sat.clauses, var_atoms, &orig_leaves),
                };
                if cur_leaves.is_empty() || trim_work_left < 8 {
                    break;
                }
                let l0_cost = (cur_leaves.len() / 64).max(1);
                if l0_cost > trim_work_left {
                    break;
                }
                trim_work_left = trim_work_left.saturating_sub(l0_cost);
                if !charge(l0_cost) {
                    return None;
                }
                let (core_atoms, mut remapped, mut existing_sat, mut total_lits) =
                    match simplify_core_level0(
                        cur_clauses,
                        cur_atoms,
                        cur_leaves,
                        arena,
                        lift_ctx.as_deref_mut(),
                        &mut l0_diseq_units,
                        lift_max_arena,
                    ) {
                        Level0Simp::Unsat {
                            clauses,
                            atoms,
                            final_id: l0_fid,
                        } => {
                            let (c_nodes, c_steps, c_lit_w, c_leaves) =
                                inspect_sat_proof_dag(l0_fid, &clauses);
                            let (cl_w, cl_s) =
                                lift_overhead(&c_leaves, &clauses, arena, lift_ctx.as_deref());
                            let cand_score = (
                                c_lit_w.saturating_add(cl_w),
                                c_steps.saturating_add(cl_s),
                                c_nodes,
                            );
                            if cand_score < best_score {
                                best_core = Some((clauses, atoms, l0_fid));
                            }
                            break;
                        }
                        Level0Simp::Simplified {
                            core_atoms,
                            remapped,
                            existing_sat,
                            total_lits,
                        } => (core_atoms, remapped, existing_sat, total_lits),
                    };

                // Inject guard-stripped instances of any already-discovered `UniversalLift`
                // lemmas BEFORE Conflict #1 so subsequent trimming passes start already compressed!
                let can_active_lift = orig_steps > 160
                    && !l0_diseq_units.is_empty()
                    && lift_ctx.as_deref().is_some_and(|lc| lc.is_active());
                if can_active_lift {
                    if let Some(lc) = lift_ctx.as_deref_mut() {
                        if !lc.lifted.is_empty() {
                            // Keep Pass 0 free of unreferenced early search lifts so ranked
                            // core lifting drives compression; on Pass >= 1 pre-inject all
                            // core-lifted lemmas plus referenced search lifts.
                            let existing_lemmas: Vec<_> = lc
                                .lifted
                                .iter()
                                .enumerate()
                                .filter(|&(idx, lem)| {
                                    if pass == 0 {
                                        referenced_search_lifts.contains(&lem.cid)
                                    } else {
                                        idx >= search_lift_count
                                            || referenced_search_lifts.contains(&lem.cid)
                                    }
                                })
                                .map(|(_, lem)| lem.clone())
                                .collect();
                            if !existing_lemmas.is_empty() {
                                let lift_insts = lc.instantiate_lemmas_stripped(
                                    &existing_lemmas,
                                    &core_atoms,
                                    &l0_diseq_units,
                                    &mut existing_sat,
                                    256,
                                    lift_max_arena,
                                    arena,
                                );
                                for inst in lift_insts {
                                    total_lits = total_lits.saturating_add(inst.1.len());
                                    remapped.push(inst);
                                }
                            }
                        }
                    }
                }
                let setup_cost = ((cur_leaves.len() + core_atoms.len() + total_lits / 4) / 64)
                    .max(1);
                if setup_cost > trim_work_left {
                    break;
                }
                trim_work_left = trim_work_left.saturating_sub(setup_cost);
                if !charge(setup_cost) {
                    return None;
                }
                // Compute Jeroslow-Wang variable activity weights (`2^-|C|`, short core clauses dominate).
                let mut jw_score = vec![0.0f64; core_atoms.len()];
                for (_, lits, _) in &remapped {
                    let w = 2.0f64.powi(-(lits.len().clamp(1, 30) as i32));
                    for &l in lits {
                        jw_score[lit_var(l)] += w;
                    }
                }
                // Diverse deterministic clause orderings + phase/activity combinations across
                // trimming passes (all shortest-first for maximal BCP; guard-stripped lifted
                // lemmas carry `lid == 0` so they naturally lead their length bucket):
                match pass % 4 {
                    0 => remapped.sort_by_key(|(lid, lits, _)| (lits.len(), *lid)),
                    1 => remapped
                        .sort_by_key(|(lid, lits, _)| (lits.len(), std::cmp::Reverse(*lid))),
                    2 => remapped.sort_by_key(|(lid, lits, _)| {
                        let pos = lits.iter().filter(|&&l| lit_is_pos(l)).count();
                        (lits.len(), pos, *lid)
                    }),
                    _ => remapped.sort_by_key(|(lid, lits, _)| {
                        let pos = lits.iter().filter(|&&l| lit_is_pos(l)).count();
                        (lits.len(), std::cmp::Reverse(pos), *lid)
                    }),
                }
                let mut core_sat = CdclSolver::new(core_atoms.len());
                if pass != 1 && pass != 5 {
                    core_sat.activity = jw_score;
                }
                if pass >= 3 {
                    core_sat.saved_phase.fill(true);
                }
                let mut core_root: Option<usize> = None;
                let mut loaded_units: HashSet<u32> = HashSet::new();
                let mut loaded_bins: HashMap<u32, Vec<u32>> = HashMap::new();
                for (_, mut nlits, proof) in remapped {
                    nlits.sort_unstable();
                    nlits.dedup();
                    // Fast O(1) unit/binary forward subsumption gated to `pass >= 1` so Pass-0
                    // preserves exact CDCL clause order & `sym_lift` leaf cones while Passes 1..5
                    // still shrink redundant clauses!
                    if pass >= 1 {
                        if nlits.len() >= 2 && nlits.iter().any(|l| loaded_units.contains(l)) {
                            continue;
                        }
                        if nlits.len() >= 3
                            && nlits.iter().any(|l| {
                                loaded_bins.get(l).is_some_and(|bs| {
                                    bs.iter().any(|&other| nlits.binary_search(&other).is_ok())
                                })
                            })
                        {
                            continue;
                        }
                    }
                    let is_unit = nlits.len() == 1;
                    let bin_pair = (nlits.len() == 2).then(|| (nlits[0], nlits[1]));
                    let u_lit = is_unit.then(|| nlits[0]);
                    if let Err(c) = core_sat.add_clause_level0(nlits, proof) {
                        core_root = Some(c);
                        break;
                    }
                    if pass >= 1 {
                        if let Some(ul) = u_lit {
                            loaded_units.insert(ul);
                        } else if let Some((a, b)) = bin_pair {
                            let e1 = loaded_bins.entry(a).or_default();
                            if e1.len() < 16 {
                                e1.push(b);
                            }
                            let e2 = loaded_bins.entry(b).or_default();
                            if e2.len() < 16 {
                                e2.push(a);
                            }
                        }
                    }
                }
                let mut scan_from = core_sat.clauses.len();
                if core_root.is_none() {
                    let remaining_passes = max_passes - pass;
                    let div = if pass == 0 && remaining_passes > 2 {
                        2
                    } else {
                        remaining_passes.min(3)
                    };
                    let pass_work = (trim_work_left / div).max(16).min(trim_work_left);
                    let mut confl_rem = pass_work.saturating_mul(8);
                    let mut total_confls = 0usize;
                    let mut restart_idx = 0usize;
                    let mut lift_rounds = 0usize;
                    let mut timed_out = false;
                    let mut is_sat = false;

                    while confl_rem > 0 {
                        let do_chunk_lift = can_active_lift
                            && lift_rounds < max_lift_rounds
                            && lift_ctx.as_deref().is_some_and(|lc| lc.can_lift_more());
                        let chunk = if do_chunk_lift {
                            (if lift_rounds < 4 { 96 } else { 192 }).min(confl_rem)
                        } else {
                            confl_rem
                        };
                        let outcome = if pass % 2 == 0 || can_active_lift {
                            core_sat.solve_for_model_luby(chunk, 64, &mut restart_idx)
                        } else {
                            core_sat.solve_for_model(chunk)
                        };
                        total_confls = total_confls.saturating_add(core_sat.last_conflicts);
                        confl_rem = confl_rem.saturating_sub(core_sat.last_conflicts.max(1));
                        match outcome {
                            SatModelOutcome::Unsat(c) => {
                                core_root = Some(c);
                                break;
                            }
                            SatModelOutcome::Sat => {
                                is_sat = true;
                                break;
                            }
                            SatModelOutcome::BudgetExceeded => {
                                if !do_chunk_lift || confl_rem == 0 {
                                    timed_out = true;
                                    break;
                                }
                                lift_rounds += 1;
                                if let Some(lc) = lift_ctx.as_deref_mut() {
                                    let (max_v, max_l, max_n) =
                                        if lc.lifted.len() < 12 && lift_rounds <= 2 {
                                            (7, 6, 3)
                                        } else {
                                            (9, 8, 3)
                                        };
                                    let new_lems = lc.lift_recent_core_clauses(
                                        scan_from,
                                        &core_sat.clauses,
                                        &core_atoms,
                                        max_v,
                                        max_l,
                                        max_n,
                                        lift_max_arena,
                                        arena,
                                    );
                                    scan_from = core_sat.clauses.len();
                                    if !new_lems.is_empty() {
                                        let new_insts = lc.instantiate_lemmas_stripped(
                                            &new_lems,
                                            &core_atoms,
                                            &l0_diseq_units,
                                            &mut existing_sat,
                                            256,
                                            lift_max_arena,
                                            arena,
                                        );
                                        if !new_insts.is_empty() {
                                            core_sat.backtrack(0);
                                            for (_, nlits, proof) in new_insts {
                                                if let Err(c) =
                                                    core_sat.add_clause_level0(nlits, proof)
                                                {
                                                    core_root = Some(c);
                                                    break;
                                                }
                                            }
                                            if core_root.is_some() {
                                                break;
                                            }
                                            if let Some(c) = core_sat.propagate() {
                                                core_root = Some(c);
                                                break;
                                            }
                                            scan_from = core_sat.clauses.len();
                                        }
                                    }
                                }
                            }
                        }
                    }

                    if core_root.is_some() {
                        consecutive_timeouts = 0;
                        let confl_cost = (total_confls / 8).min(trim_work_left);
                        trim_work_left = trim_work_left.saturating_sub(confl_cost);
                        if confl_cost > 0 && !charge(confl_cost) {
                            return None;
                        }
                    } else if is_sat {
                        let confl_cost = (total_confls / 8).min(trim_work_left);
                        if confl_cost > 0 && !charge(confl_cost) {
                            return None;
                        }
                        break;
                    } else if timed_out {
                        consecutive_timeouts += 1;
                        let confl_cost = (total_confls / 8).max(1).min(trim_work_left);
                        trim_work_left = trim_work_left.saturating_sub(confl_cost);
                        if !charge(confl_cost) {
                            return None;
                        }
                        if consecutive_timeouts >= 2 {
                            break;
                        }
                        continue;
                    }
                } else {
                    consecutive_timeouts = 0;
                }
                let Some(c_root) = core_root else {
                    break;
                };
                let c_chain = core_sat.analyze_level0_unsat(c_root);
                let mut c_final = core_sat.clauses.len();
                core_sat.clauses.push(SatClause {
                    lits: Vec::new(),
                    proof: SatClauseProof::Derived(c_chain),
                });
                let (mut c_nodes, mut c_steps, mut c_lit_w, mut c_leaves) =
                    inspect_sat_proof_dag(c_final, &core_sat.clauses);
                // Post-UNSAT lift pass: harvest additional lemma waves when the SAT proof core
                // still exceeds 2,500 steps and `lift_ctx` has room under its deep cap.
                if pass < 3 && c_steps > 2_500 && can_active_lift && pass + 1 < max_passes {
                    if let Some(lc) = lift_ctx.as_deref_mut() {
                        if lc.lifted.len() < 32 && lc.can_lift_more() {
                            let _ = lc.lift_recent_core_clauses(
                                scan_from,
                                &core_sat.clauses,
                                &core_atoms,
                                9,
                                8,
                                4,
                                lift_max_arena,
                                arena,
                            );
                        }
                    }
                }
                if c_steps > 40 {
                    if let Some((comp_cl, comp_root)) =
                        compress_sat_proof_dag(c_final, &core_sat.clauses)
                    {
                        let (cn, cs, cw, clv) = inspect_sat_proof_dag(comp_root, &comp_cl);
                        let (ol_w, ol_s) = lift_overhead(
                            &c_leaves,
                            &core_sat.clauses,
                            arena,
                            lift_ctx.as_deref(),
                        );
                        let (nl_w, nl_s) =
                            lift_overhead(&clv, &comp_cl, arena, lift_ctx.as_deref());
                        if (cw.saturating_add(nl_w), cs.saturating_add(nl_s), cn)
                            < (c_lit_w.saturating_add(ol_w), c_steps.saturating_add(ol_s), c_nodes)
                        {
                            core_sat.clauses = comp_cl;
                            c_final = comp_root;
                            c_nodes = cn;
                            c_steps = cs;
                            c_lit_w = cw;
                            c_leaves = clv;
                        }
                    }
                }
                let (cl_w, cl_s) =
                    lift_overhead(&c_leaves, &core_sat.clauses, arena, lift_ctx.as_deref());
                let cand_score = (
                    c_lit_w.saturating_add(cl_w),
                    c_steps.saturating_add(cl_s),
                    c_nodes,
                );
                let improved_score = cand_score < best_score;
                let shrank_leaves = c_leaves.len() < cur_leaves.len();
                let reached_target = c_steps <= 80 || pass + 1 == max_passes;
                if improved_score {
                    best_score = cand_score;
                    if reached_target {
                        best_core = Some((core_sat.clauses, core_atoms, c_final));
                        break;
                    }
                    best_core = Some((core_sat.clauses.clone(), core_atoms.clone(), c_final));
                }
                if reached_target {
                    break;
                }
                if improved_score || shrank_leaves {
                    cur_core = Some((core_sat.clauses, core_atoms, c_leaves, c_final));
                }
            }
        }
    }

    let mut memo = HashMap::new();
    match best_core {
        Some((ref cl, ref at, fid)) => {
            materialize_sat_proof(fid, cl, at, arena, &mut memo, || charge(1))
        }
        None => materialize_sat_proof(final_id, &sat.clauses, var_atoms, arena, &mut memo, || {
            charge(1)
        }),
    }
}

/// Materialize only the reachable CDCL proof in postorder (ground `FoAtom` wrapper).
pub(super) fn materialize_sat_proof(
    sat_cid: usize,
    clauses: &[SatClause],
    var_atoms: &[FoAtom],
    arena: &mut ClauseArena,
    memo: &mut HashMap<usize, ClauseId>,
    charge: impl FnMut() -> bool,
) -> Option<ClauseId> {
    materialize_sat_proof_with(
        sat_cid,
        clauses,
        |v| var_atoms.get(v).cloned().map(SatAtom::Ground),
        arena,
        memo,
        charge,
    )
}

/// Materialize only the reachable CDCL proof in postorder for generalized `SatAtom`s
/// (both ground atoms and non-ground AVATAR components).
pub(super) fn materialize_sat_proof_atoms(
    sat_cid: usize,
    clauses: &[SatClause],
    var_atoms: &[SatAtom],
    arena: &mut ClauseArena,
    memo: &mut HashMap<usize, ClauseId>,
    charge: impl FnMut() -> bool,
) -> Option<ClauseId> {
    materialize_sat_proof_with(
        sat_cid,
        clauses,
        |v| var_atoms.get(v).cloned(),
        arena,
        memo,
        charge,
    )
}

pub(super) fn materialize_sat_proof_with(
    sat_cid: usize,
    clauses: &[SatClause],
    atom_at: impl Fn(usize) -> Option<SatAtom>,
    arena: &mut ClauseArena,
    memo: &mut HashMap<usize, ClauseId>,
    mut charge: impl FnMut() -> bool,
) -> Option<ClauseId> {
    if let Some(&cid) = memo.get(&sat_cid) {
        return Some(cid);
    }
    let mut stack = vec![SatFrame::new(sat_cid)];
    let mut credit = 0;
    while let Some(frame) = stack.last_mut() {
        // One iteration per new node and per consumed edge, including memo hits.
        // Use the same block size as BudgetTracker::prepay, within the pass cap.
        if credit == 0 {
            if !charge() {
                return None;
            }
            credit = 32;
        }
        credit -= 1;

        let clause = clauses.get(frame.id)?;
        let cid = match &clause.proof {
            SatClauseProof::Input(c) | SatClauseProof::EufLemma(c) => *c,
            SatClauseProof::Derived(chain) => {
                // Conflict first. Short, narrow chains visit reasons in forward trail
                // order. Long or wide chains resolve in log order and reverse each chunk
                // bounded by BOTH step count and literal weight so kernel replay depth
                // stays well below 2048 even on high-width Ramsey/Herbrand proofs.
                let chunked = *frame.chunked.get_or_insert_with(|| {
                    if chain.len() > SAT_CHAIN_CHUNK_SIZE + 1 {
                        return true;
                    }
                    let mut w = 0usize;
                    for &(_, pid) in chain {
                        w = w.saturating_add(clauses.get(pid).map_or(0, |c| c.lits.len() + 2));
                        if w > SAT_CHAIN_CHUNK_LIT_BUDGET {
                            return true;
                        }
                    }
                    false
                });
                let index = if frame.next == 0 || chunked {
                    frame.next
                } else {
                    chain.len() - frame.next
                };
                let &(pivot, parent) = chain.get(index)?;
                // CDCL appends a learned clause after all its antecedents.
                if parent >= frame.id {
                    return None;
                }
                let Some(&cid) = memo.get(&parent) else {
                    stack.push(SatFrame::new(parent));
                    continue;
                };
                if arena.is_empty_refutation(cid) {
                    cid
                } else {
                    frame.resolve(chunked, pivot, &clauses[parent], cid, arena, &atom_at)?;
                    frame.next += 1;
                    let last = frame.next == chain.len();
                    let flush_chunk = frame.steps.len() == SAT_CHAIN_CHUNK_SIZE
                        || (chunked
                            && frame.chunk_lits >= SAT_CHAIN_CHUNK_LIT_BUDGET
                            && !frame.steps.is_empty())
                        || (last && (!chunked || !frame.steps.is_empty()));
                    if flush_chunk {
                        if chunked {
                            frame.steps.reverse();
                        }
                        frame.chunk_lits = 0;
                        let raw_lits: Vec<u32> = if last {
                            clause.lits.clone()
                        } else {
                            let mut sorted: Vec<_> = frame.resolvent.iter().copied().collect();
                            sorted.sort_unstable();
                            sorted
                        };
                        let sat_lits: Vec<SatLit> = raw_lits
                            .iter()
                            .map(|&l| {
                                Some(SatLit {
                                    positive: lit_is_pos(l),
                                    atom: atom_at(lit_var(l))?,
                                })
                            })
                            .collect::<Option<Vec<_>>>()?;
                        let origin = StepOrigin::SatChain {
                            steps: std::mem::take(&mut frame.steps),
                            conflict: frame.conflict?,
                        };
                        let all_ground = sat_lits
                            .iter()
                            .all(|sl| matches!(sl.atom, SatAtom::Ground(_)));
                        let new_cid = if all_ground {
                            let fo_lits = sat_lits
                                .into_iter()
                                .map(|sl| match sl.atom {
                                    SatAtom::Ground(atom) => FoLit {
                                        positive: sl.positive,
                                        atom,
                                    },
                                    SatAtom::Comp(_) => unreachable!(),
                                })
                                .collect();
                            arena.alloc(fo_lits, origin, 0, 0)
                        } else {
                            let c = arena.alloc(Vec::new(), origin, 0, 0);
                            arena.sat_clauses.insert(c, sat_lits);
                            c
                        };
                        frame.conflict = Some(new_cid);
                    }
                    if !last {
                        continue;
                    }
                    frame.conflict?
                }
            }
        };
        memo.insert(frame.id, cid);
        stack.pop();
    }
    memo.get(&sat_cid).copied()
}

/// Fast pure-`std` CDCL + Ground EUF (`DPLL(T)`) refutation pass over the ground subset of
/// `base_surviving`. Returns `GroundCdclOutcome::Refuted` when EUF-unsatisfiable,
/// `GroundCdclOutcome::CompleteSat` when pure-ground and a complete EUF-consistent model is found,
/// or `GroundCdclOutcome::Unknown` otherwise.
pub(super) fn run_ground_cdcl_euf_pass(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    is_cc_safe: impl Fn(SymId) -> bool,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> GroundCdclOutcome {
    let mut ground_indices: Vec<usize> = Vec::new();
    let mut has_non_unit_ground = false;
    for &idx in base_surviving {
        let cl = &inputs[idx];
        if cl.lits.iter().all(|l| l.atom.is_ground()) {
            if cl.lits.len() >= 2 {
                has_non_unit_ground = true;
            }
            ground_indices.push(idx);
            if ground_indices.len() > MAX_GROUND_CLAUSES.min(budget.max_clauses()) {
                return GroundCdclOutcome::Unknown {
                    work_used: 0,
                    clauses_generated: 0,
                };
            }
        }
    }
    if ground_indices.len() < 4 || !has_non_unit_ground || pass_work_cap == 0 {
        return GroundCdclOutcome::Unknown {
            work_used: 0,
            clauses_generated: 0,
        };
    }

    let is_pure_ground = ground_indices.len() == base_surviving.len();
    let mut arena = ClauseArena::new();
    let mut ground_cids = Vec::with_capacity(ground_indices.len());
    for idx in ground_indices {
        let inp = &inputs[idx];
        let raw_cid = arena.alloc(
            inp.lits.clone(),
            StepOrigin::Input(inp.meta.clone()),
            0,
            if inp.meta.is_conjecture { 0 } else { 1 },
        );
        let cid = deduplicate_literals(raw_cid, &mut arena);
        ground_cids.push(cid);
    }
    run_ground_cdcl_euf_on_arena(
        arena,
        ground_cids,
        is_pure_ground,
        is_cc_safe,
        budget,
        pass_work_cap,
    )
}

/// Core 2WL CDCL + Ground EUF (`DPLL(T)`) loop over pre-populated ground `ClauseId`s in `arena`
/// (shared by both the direct ground pass and the Finite-Herbrand EPR grounding pass).
pub(super) fn run_ground_cdcl_euf_on_arena(
    mut arena: ClauseArena,
    ground_cids: Vec<ClauseId>,
    is_complete_ground: bool,
    is_cc_safe: impl Fn(SymId) -> bool,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> GroundCdclOutcome {
    if ground_cids.len() < 2 || pass_work_cap == 0 || !budget.consume_work(1) {
        return GroundCdclOutcome::Unknown {
            work_used: 0,
            clauses_generated: 0,
        };
    }

    let mut atom_to_var: HashMap<FoAtom, usize> = HashMap::new();
    let mut var_atoms: Vec<FoAtom> = Vec::new();
    let mut eq_vars: Vec<usize> = Vec::new();
    let mut pred_vars_by_sym: BTreeMap<SymId, Vec<usize>> = BTreeMap::new();
    let mut refl_eq_vars: Vec<usize> = Vec::new();

    let mut intern_atom = |atom: &FoAtom| -> usize {
        let key = atom.canonical_eq_key();
        if let Some(&v) = atom_to_var.get(&key) {
            return v;
        }
        let v = var_atoms.len();
        match &key {
            FoAtom::Eq(l, r) => {
                eq_vars.push(v);
                if l == r {
                    refl_eq_vars.push(v);
                }
            }
            FoAtom::Pred(p, _) => {
                pred_vars_by_sym.entry(*p).or_default().push(v);
            }
        }
        atom_to_var.insert(key.clone(), v);
        var_atoms.push(key);
        v
    };

    let mut encoded_inputs: Vec<(ClauseId, Vec<u32>)> = Vec::with_capacity(ground_cids.len());
    for cid in ground_cids {
        let cl = arena.get(cid);
        if cl.is_empty() {
            return GroundCdclOutcome::Refuted(SaturationOutcome::Refuted {
                arena,
                empty_clause: cid,
                work_used: 1,
                clauses_generated: encoded_inputs.len() + 1,
            });
        }
        if cl.is_tautology() {
            continue;
        }
        let mut sat_lits = Vec::with_capacity(cl.lits.len());
        for l in &cl.lits {
            let v = intern_atom(&l.atom);
            sat_lits.push(make_lit(v, l.positive));
        }
        encoded_inputs.push((cid, sat_lits));
    }

    if var_atoms.is_empty() || encoded_inputs.len() < 2 {
        return GroundCdclOutcome::Unknown {
            work_used: 1,
            clauses_generated: encoded_inputs.len(),
        };
    }

    let mut solver = CdclSolver::new(var_atoms.len());
    let mut work_used = 1usize;
    let mut clauses_generated = encoded_inputs.len();
    // One retained clause consumes one slot, including initial inputs, learned
    // clauses, and auxiliary theory lemmas. Charge before mutating either arena.
    let clause_limit = budget.max_clauses();
    macro_rules! reserve_clause {
        () => {{
            if clauses_generated >= clause_limit {
                return GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated,
                };
            }
            clauses_generated += 1;
        }};
    }

    // Seed trivial reflexivity unit lemmas `+(a = a)` for any `a != a` appearing in inputs.
    for &v in &refl_eq_vars {
        reserve_clause!();
        let refl_cid = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: var_atoms[v].clone(),
            }],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );

        let _ =
            solver.add_clause_level0(vec![make_lit(v, true)], SatClauseProof::EufLemma(refl_cid));
    }

    let finish_unsat = |confl_cid: usize,
                        solver: &mut CdclSolver,
                        arena: &mut ClauseArena,
                        budget: &mut BudgetTracker,
                        mut work_used: usize,
                        clauses_generated: usize|
     -> GroundCdclOutcome {
        let trim_cap = (pass_work_cap.saturating_sub(work_used) / 4)
            .min(budget.remaining_work() / 4);
        let mut lift_ctx = super::sym_lift::SymLiftCtx::from_arena(arena);
        let Some(empty) = finalize_sat_unsat_proof(
            confl_cid,
            solver,
            &var_atoms,
            arena,
            trim_cap,
            lift_ctx.is_active().then_some(&mut lift_ctx),
            |units| {
                if work_used.saturating_add(units) > pass_work_cap || !budget.consume_work(units) {
                    return false;
                }
                work_used += units;
                true
            },
        ) else {
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated,
            };
        };
        if arena.get(empty).is_empty() {
            GroundCdclOutcome::Refuted(SaturationOutcome::Refuted {
                arena: std::mem::replace(arena, ClauseArena::new()),
                empty_clause: empty,
                work_used,
                clauses_generated,
            })
        } else {
            GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated,
            }
        }
    };

    for (cid, sat_lits) in encoded_inputs {
        if let Err(confl_cid) = solver.add_clause_level0(sat_lits, SatClauseProof::Input(cid)) {
            return finish_unsat(
                confl_cid,
                &mut solver,
                &mut arena,
                budget,
                work_used,
                clauses_generated,
            );
        }
    }

    let mut conflicts_count = 0usize;
    let mut conflicts_since_restart = 0usize;
    let mut restart_idx = 0usize;
    let mut restart_limit = LUBY_RESTART_BASE.saturating_mul(luby_seq(0));
    let mut euf_lemmas_count = 0usize;
    let mut decisions_since_euf = 0usize;
    let is_pure_ground = is_complete_ground;
    let is_tier2 = budget.is_tier2();
    let is_tier3 = budget.is_tier3();
    let max_conflicts = if is_pure_ground {
        if is_tier3 {
            24_000
        } else if is_tier2 {
            12_000
        } else {
            MAX_CDCL_CONFLICTS
        }
    } else {
        1_200
    };
    let max_euf_lemmas = if is_pure_ground {
        if is_tier3 {
            12_000
        } else if is_tier2 {
            6_000
        } else {
            MAX_EUF_LEMMAS
        }
    } else {
        400
    };
    let eager_euf_stride = if is_pure_ground {
        if is_tier2 {
            if eq_vars.len() > 600 {
                8usize
            } else {
                2usize
            }
        } else if eq_vars.len() > 600 {
            16usize
        } else {
            6usize
        }
    } else {
        32usize
    };
    let euf_max_conflicts = if is_tier2 { 64usize } else { 8usize };
    let euf_tpl = if !eq_vars.is_empty() {
        let build_cost = (var_atoms.len() / 64).max(1);
        if work_used.saturating_add(build_cost) > pass_work_cap || !budget.consume_work(build_cost)
        {
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated,
            };
        }
        work_used += build_cost;
        EufTemplate::build(&var_atoms, &eq_vars, &pred_vars_by_sym, &is_cc_safe)
    } else {
        None
    };
    let mut euf_scratch = euf_tpl.as_ref().map(|tpl| FoEuf::new(tpl.nodes.len()));

    loop {
        if let Some(mut confl_cid) = solver.propagate() {
            loop {
                conflicts_count += 1;
                conflicts_since_restart += 1;
                if conflicts_count.is_multiple_of(8) {
                    if work_used.saturating_add(1) > pass_work_cap || !budget.consume_work(1) {
                        return GroundCdclOutcome::Unknown {
                            work_used,
                            clauses_generated,
                        };
                    }
                    work_used += 1;
                }
                if conflicts_count > max_conflicts {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated,
                    };
                }
                if solver.decision_level() == 0 {
                    return finish_unsat(
                        confl_cid,
                        &mut solver,
                        &mut arena,
                        budget,
                        work_used,
                        clauses_generated,
                    );
                }
                reserve_clause!();
                let (learned, bt_level, chain) = solver.analyze_conflict(confl_cid, is_tier2);
                solver.backtrack(bt_level);
                solver.add_learned_and_enqueue(learned, chain);

                match solver.propagate() {
                    Some(next_c) => confl_cid = next_c,
                    None => break,
                }
            }
        }

        if conflicts_since_restart >= restart_limit {
            if solver.decision_level() > 0 {
                solver.backtrack(0);
                decisions_since_euf = 0;
            }
            conflicts_since_restart = 0;
            restart_idx = restart_idx.saturating_add(1);
            restart_limit = LUBY_RESTART_BASE.saturating_mul(luby_seq(restart_idx));
        }

        // Eager partial-assignment EUF conflict check (after propagation at level 0 or every
        // `eager_euf_stride` decisions): prunes invalid equality models high in the search tree!
        let next_dec = solver.pick_branch_lit();
        let should_check_euf = euf_tpl.is_some()
            && (next_dec.is_none()
                || solver.decision_level() == 0
                || decisions_since_euf >= eager_euf_stride);

        if should_check_euf {
            decisions_since_euf = 0;
            // Charge work proportional to EUF check cost (nodes + equalities + pred atoms).
            let euf_cost = euf_tpl
                .as_ref()
                .map_or(1, |tpl| {
                    ((tpl.nodes.len() + tpl.eq_var_ids.len() + tpl.pred_atom_count) / 512).max(1)
                });
            if work_used.saturating_add(euf_cost) > pass_work_cap || !budget.consume_work(euf_cost)
            {
                return GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated,
                };
            }
            work_used += euf_cost;
            let euf_confls = match (&euf_tpl, &mut euf_scratch) {
                (Some(tpl), Some(euf)) => {
                    check_euf_conflicts(tpl, euf, &solver, &var_atoms, euf_max_conflicts)
                }
                _ => Vec::new(),
            };
            if !euf_confls.is_empty() {
                euf_lemmas_count += euf_confls.len();
                if euf_lemmas_count > max_euf_lemmas {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated,
                    };
                }
                // Pick the conflict clause with the LOWEST maximum decision level (sharpest backjump!).
                let best_idx = euf_confls
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, (sl, _))| {
                        let max_l = sl
                            .iter()
                            .map(|&l| solver.level[lit_var(l)])
                            .max()
                            .unwrap_or(0);
                        (max_l, sl.len())
                    })
                    .map(|(i, _)| i)
                    .unwrap_or(0);
                let mut euf_confls = euf_confls;
                let (best_sat, best_fo) = euf_confls.swap_remove(best_idx);
                reserve_clause!();
                let lemma_cid = arena.alloc(best_fo, StepOrigin::GroundEufLemma, 0, 0);

                let confl_cid = solver.add_euf_conflict_clause(best_sat, lemma_cid);
                if solver.decision_level() == 0 {
                    return finish_unsat(
                        confl_cid,
                        &mut solver,
                        &mut arena,
                        budget,
                        work_used,
                        clauses_generated,
                    );
                }
                reserve_clause!();
                let (learned, bt_level, chain) = solver.analyze_conflict(confl_cid, is_tier2);
                solver.backtrack(bt_level);
                solver.add_learned_and_enqueue(learned, chain);

                // Also register up to 3 extra EUF conflicts discovered in the same check as
                // permanent watched clauses so CDCL never re-explores those invalid equalities!
                for (mut extra_sat, extra_fo) in euf_confls.into_iter().take(3) {
                    extra_sat.sort_unstable();
                    extra_sat.dedup();
                    if extra_sat.len() >= 2 {
                        reserve_clause!();
                        let ecid_arena = arena.alloc(extra_fo, StepOrigin::GroundEufLemma, 0, 0);

                        // Place the two unassigned / highest-level literals first for 2WL soundness.
                        extra_sat.sort_by(|&a, &b| {
                            let ea = solver.eval_lit(a);
                            let eb = solver.eval_lit(b);
                            let key = |l: u32, ev: i8| {
                                if ev > 0 {
                                    (2u8, usize::MAX)
                                } else if ev == 0 {
                                    (1u8, usize::MAX)
                                } else {
                                    (0u8, solver.level[lit_var(l)])
                                }
                            };
                            key(b, eb).cmp(&key(a, ea))
                        });
                        // Only attach if at least 2 literals are not falsified at current level.
                        if solver.eval_lit(extra_sat[0]) >= 0 && solver.eval_lit(extra_sat[1]) >= 0
                        {
                            let scid = solver.clauses.len();
                            solver.watches[extra_sat[0] as usize].push(scid);
                            solver.watches[extra_sat[1] as usize].push(scid);
                            solver.clauses.push(SatClause {
                                lits: extra_sat,
                                proof: SatClauseProof::EufLemma(ecid_arena),
                            });
                        }
                    }
                }
                continue;
            } else if is_tier2 && is_pure_ground {
                // Tier-2 Eager EUF Theory Propagation: derive forced equalities/disequalities
                // directly from the congruence closure and re-enter BCP immediately!
                let prop_cap = (if solver.decision_level() == 0 {
                    48usize
                } else {
                    16usize
                })
                .min(clause_limit.saturating_sub(clauses_generated))
                .min(max_euf_lemmas.saturating_sub(euf_lemmas_count));
                let propagated = match (&euf_tpl, &mut euf_scratch) {
                    (Some(tpl), Some(euf)) => propagate_euf_implied(
                        tpl,
                        euf,
                        &mut solver,
                        &var_atoms,
                        &mut arena,
                        prop_cap,
                    ),
                    _ => 0,
                };
                if propagated > 0 {
                    euf_lemmas_count += propagated;
                    clauses_generated += propagated;
                    if euf_lemmas_count > max_euf_lemmas {
                        return GroundCdclOutcome::Unknown {
                            work_used,
                            clauses_generated,
                        };
                    }
                    continue;
                }
            }
        }

        let Some(dec_lit) = next_dec else {
            // Complete SAT model passed EUF consistency -> ground subset is EUF-SAT
            // ONLY when EUF checked every equality & non-nullary symbol completely!
            return if is_pure_ground
                && (eq_vars.is_empty() || euf_tpl.as_ref().is_some_and(|t| t.complete))
            {
                GroundCdclOutcome::CompleteSat {
                    work_used,
                    clauses_generated,
                }
            } else {
                GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated,
                }
            };
        };

        solver.new_decision_level();
        let ok = solver.enqueue(dec_lit, None);
        debug_assert!(ok);
        decisions_since_euf += 1;
    }
}
