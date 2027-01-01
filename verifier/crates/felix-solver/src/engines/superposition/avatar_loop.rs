//! AVATAR policy for the common given-clause driver. SAT assumptions are
//! tracked through the first-order proof DAG. Only an unconditional empty
//! clause or a fully materialized SAT conflict can end the pass.
mod model;
mod splitting;
#[cfg(test)]
mod tests;

use super::avatar::{
    check_euf_conflicts, lit_is_pos, lit_neg, lit_var, make_lit, materialize_sat_proof_atoms,
    CdclSolver, EufTemplate, FoEuf, SatClause, SatClauseProof, SatModelOutcome,
};
use super::calculus::{AvatarComp, ClauseArena, SatAtom, SatLit, SplitPart, StepOrigin};
use super::cnf::RawInputClause;
use super::search::{
    clause_hash_fast, clause_lits_equiv,
    inferences::Derived,
    live::Branch,
    saturation::{run, End, Pass, Policy},
    split::partition_var_disjoint_components,
    SaturationOutcome, StrategySpec,
};
use super::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, SymMeta, VarId};
use crate::engines::BudgetTracker;
use std::collections::{HashMap, HashSet};

pub(super) fn saturate_pass_avatar(
    inputs: &[RawInputClause],
    base: &[usize],
    aliases: &[RawInputClause],
    strategy: StrategySpec,
    table: &SymMeta,
    budget: &mut BudgetTracker,
    cap: usize,
) -> SaturationOutcome {
    run(
        Avatar::new(),
        inputs,
        base,
        aliases,
        strategy,
        table,
        budget,
        cap,
    )
}

struct Avatar {
    assertions: Vec<Vec<u32>>,
    sat: CdclSolver,
    atom_to_var: HashMap<FoAtom, usize>,
    comp_to_var: HashMap<AvatarComp, usize>,
    atoms: Vec<SatAtom>,
    assumptions: HashMap<u32, ClauseId>,
    watchers: Vec<SplitWatcher>,
    dormant: Vec<ClauseId>,
    sleeping: HashSet<ClauseId>,
    /// Vampire-style reduction-frozen clauses `(old_cid, blocking_diff)`:
    /// `old_cid` stays frozen until at least one SAT literal in `blocking_diff` flips false.
    frozen: Vec<(ClauseId, Vec<u32>)>,
    frozen_set: HashSet<ClauseId>,
    conflicts: HashSet<Vec<u32>>,
    switches: usize,
    evictions: usize,
    model: Vec<u32>,
    seen: AvatarSeen,
    /// Incremental ground EUF theory propagator for rejecting EUF-inconsistent SAT models
    /// (`a = b, b = c, a ≠ c`, `a = b, P(a), ¬P(b)`) before saturation spends work on them.
    euf_tpl: Option<EufTemplate>,
    euf_scratch: Option<FoEuf>,
    euf_built_atoms: usize,
    euf_eq_count: usize,
    euf_dirty: bool,
    euf_disabled: bool,
    euf_check_credit: usize,
}

impl Avatar {
    fn new() -> Self {
        Self {
            sat: CdclSolver::new(0),
            assertions: vec![],
            atom_to_var: HashMap::new(),
            comp_to_var: HashMap::new(),
            atoms: vec![],
            assumptions: HashMap::new(),
            watchers: vec![],
            dormant: vec![],
            sleeping: HashSet::new(),
            frozen: vec![],
            frozen_set: HashSet::new(),
            conflicts: HashSet::new(),
            switches: 0,
            evictions: 0,
            model: vec![],
            seen: AvatarSeen::default(),
            euf_tpl: None,
            euf_scratch: None,
            euf_built_atoms: 0,
            euf_eq_count: 0,
            euf_dirty: false,
            euf_disabled: false,
            euf_check_credit: 0,
        }
    }

    fn holds(&self, id: ClauseId) -> bool {
        assertions_valid_in_model(&self.assertions[id.0 as usize], &self.sat)
    }
}

impl Policy for Avatar {
    const AVATAR: bool = true;
    fn remember(&mut self, id: ClauseId, arena: &ClauseArena) -> bool {
        let (admitted, dropped_variant) = self.seen.insert(id, arena, &self.assertions);
        if dropped_variant {
            self.seen.incomplete = true;
        }
        admitted
    }
    fn incomplete_seen(&self) -> bool {
        self.seen.incomplete
    }
    fn forget(&mut self, id: ClauseId, arena: &ClauseArena) {
        self.seen.remove(id, arena);
    }
    fn eligible(&self, old: ClauseId, new: ClauseId) -> bool {
        is_subset_sorted(
            &self.assertions[old.0 as usize],
            &self.assertions[new.0 as usize],
        )
    }
    fn refresh(&mut self, arena: &ClauseArena) {
        self.assertions.truncate(arena.len());
        sync_assertions(arena, &mut self.assertions);
    }
    fn valid(&mut self, pass: &mut Pass<'_>, id: ClauseId) -> bool {
        if self.holds(id) {
            return true;
        }
        self.suspend(pass, id);
        false
    }
    fn valid_reducer(&self, other: ClauseId) -> bool {
        self.holds(other)
    }
    fn unconditional(&self, id: ClauseId) -> bool {
        self.assertions
            .get(id.0 as usize)
            .is_some_and(Vec::is_empty)
    }
    fn freeze_reduced(&mut self, pass: &mut Pass<'_>, old: ClauseId, new: ClauseId) {
        if old == new || self.frozen_set.contains(&old) {
            return;
        }
        let diff = diff_sorted(
            &self.assertions[new.0 as usize],
            &self.assertions[old.0 as usize],
        );
        if diff.is_empty() {
            return;
        }
        if self.frozen.len() >= 2048 {
            pass.complete = false;
            return;
        }
        self.frozen_set.insert(old);
        self.frozen.push((old, diff));
    }
    fn empty(&mut self, pass: &mut Pass<'_>, id: ClauseId) -> Result<(), End> {
        if self.assertions[id.0 as usize].is_empty() {
            return Err(End::Refuted(id));
        }
        self.export(pass, id, true)
    }
    fn split(&mut self, pass: &mut Pass<'_>, id: ClauseId) -> Result<bool, End> {
        self.partition(pass, id)
    }
    fn observe_ground_unit(&mut self, pass: &mut Pass<'_>, id: ClauseId) -> Result<(), End> {
        self.feed_ground_unit(pass, id)
    }
    fn reserve(&mut self, pass: &mut Pass<'_>) {
        let max_evictions = if pass.is_deep() { 12 } else { 3 };
        if pass.is_tier2() && self.evictions < max_evictions {
            let arena = &pass.arena;
            let seen = &mut self.seen;
            if pass.live.residence.evict_with(
                |id| {
                    !matches!(
                        arena.get(id).origin,
                        StepOrigin::AvatarAssume | StepOrigin::AvatarAssumeComp { .. }
                    )
                },
                |id| seen.remove(id, arena),
            ) {
                self.evictions += 1;
                pass.complete = false;
            }
        }
    }
    fn infer(&mut self, pass: &mut Pass<'_>, id: ClauseId, age: u32) -> Result<Derived, End> {
        let support = &self.assertions[id.0 as usize];
        pass.infer::<Self>(
            id,
            age,
            Branch {
                eligible: |old: ClauseId| {
                    is_subset_sorted(support, &self.assertions[old.0 as usize])
                },
                valid: |other: ClauseId| {
                    assertions_valid_in_model(&self.assertions[other.0 as usize], &self.sat)
                },
                forget: |old, arena: &ClauseArena| self.seen.remove(old, arena),
            },
        )
    }
}
const MAX_AVATAR_VARS: usize = 512;
const MAX_MODEL_SWITCHES: usize = 256;
const MAX_SAT_CONFLICTS_PER_SOLVE: usize = 1_500;

#[inline]
fn is_subset_sorted(sub: &[u32], sup: &[u32]) -> bool {
    if sub.is_empty() {
        return true;
    }
    if sub.len() > sup.len() {
        return false;
    }
    let mut j = 0usize;
    for &x in sub {
        while j < sup.len() && sup[j] < x {
            j += 1;
        }
        if j >= sup.len() || sup[j] != x {
            return false;
        }
        j += 1;
    }
    true
}

#[inline]
fn diff_sorted(sup: &[u32], sub: &[u32]) -> Vec<u32> {
    if sup.is_empty() {
        return Vec::new();
    }
    if sub.is_empty() {
        return sup.to_vec();
    }
    let mut out = Vec::new();
    let mut j = 0usize;
    for &x in sup {
        while j < sub.len() && sub[j] < x {
            j += 1;
        }
        if j >= sub.len() || sub[j] != x {
            out.push(x);
        }
    }
    out
}

fn union_sorted(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Automatically compute exact sorted SAT assertion sets for every newly-allocated clause in
/// `arena[clause_assertions.len()..]` directly from its `StepOrigin` parents!
fn sync_assertions(arena: &ClauseArena, clause_assertions: &mut Vec<Vec<u32>>) {
    while clause_assertions.len() < arena.len() {
        let idx = clause_assertions.len();
        let a = match &arena.clauses[idx].origin {
            StepOrigin::Input(_)
            | StepOrigin::GroundEufLemma
            | StepOrigin::DynamicAlias
            | StepOrigin::UniversalLift { .. }
            | StepOrigin::LiftGuardAssume { .. }
            | StepOrigin::SatChain { .. }
            | StepOrigin::AvatarExport { .. }
            | StepOrigin::AvatarSplit { .. } => Vec::new(),
            StepOrigin::AvatarAssume | StepOrigin::AvatarAssumeComp { .. } => Vec::new(),
            StepOrigin::DedupLit { parent, .. }
            | StepOrigin::Factoring { parent, .. }
            | StepOrigin::EqualityResolution { parent, .. }
            | StepOrigin::EqualityFactoring { parent, .. }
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
            | StepOrigin::GroundInstance { parent, .. } => {
                clause_assertions[parent.0 as usize].clone()
            }
            StepOrigin::HoBetaSubst(data) => clause_assertions[data.parent.0 as usize].clone(),
            StepOrigin::LeibnizElim(data) => clause_assertions[data.parent.0 as usize].clone(),
            StepOrigin::PosPredExt { fwd, bwd, .. } => union_sorted(
                &clause_assertions[fwd.0 as usize],
                &clause_assertions[bwd.0 as usize],
            ),
            StepOrigin::Resolution { c1, c2, .. } => union_sorted(
                &clause_assertions[c1.0 as usize],
                &clause_assertions[c2.0 as usize],
            ),
            StepOrigin::UnitPredDiseq { pos_c, neg_c, .. } => union_sorted(
                &clause_assertions[pos_c.0 as usize],
                &clause_assertions[neg_c.0 as usize],
            ),
            StepOrigin::Superposition { eq_c, target_c, .. }
            | StepOrigin::Demodulation { eq_c, target_c, .. }
            | StepOrigin::LambdaSup { eq_c, target_c, .. } => union_sorted(
                &clause_assertions[eq_c.0 as usize],
                &clause_assertions[target_c.0 as usize],
            ),
            StepOrigin::UnitCut { parent, cuts } => {
                let mut acc = clause_assertions[parent.0 as usize].clone();
                for &(_, u_cid, _, _, _) in cuts {
                    acc = union_sorted(&acc, &clause_assertions[u_cid.0 as usize]);
                }
                acc
            }
            StepOrigin::DirectGuardStrip {
                parent,
                guard_units,
                ..
            } => {
                let mut acc = clause_assertions[parent.0 as usize].clone();
                for &u_cid in guard_units {
                    acc = union_sorted(&acc, &clause_assertions[u_cid.0 as usize]);
                }
                acc
            }
        };
        clause_assertions.push(a);
    }
}

#[inline]
fn assertions_valid_in_model(a: &[u32], sat: &CdclSolver) -> bool {
    a.iter().all(|&l| sat.eval_lit(l) > 0)
}

#[inline]
fn eq_atoms_flipped(a: &FoAtom, b: &FoAtom) -> bool {
    match (a, b) {
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => !(l1 == l2 && r1 == r2) && l1 == r2 && r1 == l2,
        _ => false,
    }
}

struct SplitWatcher {
    cid: ClauseId,
    /// `(lit_idx_in_cid, sat_lit)` for each ground literal in `cid`.
    ground_lits: Vec<(usize, u32)>,
    /// Non-ground residual literal indices in `cid`.
    nonground_idxs: Vec<usize>,
    /// Cached stripped child `ClauseId` already spawned (when `ground_lits` are all false).
    stripped_cid: Option<ClauseId>,
}

/// Assertion-aware O(1) 64-bit hashed clause deduplication table: keeps at most 4
/// distinct non-subsumed assertion variants per literal set in the current SAT model
/// (replacing the longest-assertion variant if a strictly shorter one arrives). Prevents
/// combinatorial `2^k` assertion-subset duplication while preserving cross-branch reuse!
#[derive(Default)]
struct AvatarSeen {
    buckets: HashMap<u64, Vec<ClauseId>>,
    incomplete: bool,
}

impl AvatarSeen {
    fn insert(
        &mut self,
        cid: ClauseId,
        arena: &ClauseArena,
        assertions: &[Vec<u32>],
    ) -> (bool, bool) {
        let lits = &arena.get(cid).lits;
        let cur_a = &assertions[cid.0 as usize];
        let h = clause_hash_fast(lits);
        let bucket = self.buckets.entry(h).or_default();
        let mut match_cnt = 0usize;
        let mut worst_pos = 0usize;
        let mut worst_len = 0usize;
        for (pos, &old_cid) in bucket.iter().enumerate() {
            if old_cid == cid {
                return (false, false);
            }
            if lits_equiv_simple(&arena.get(old_cid).lits, lits) {
                let old_a = &assertions[old_cid.0 as usize];
                if is_subset_sorted(old_a, cur_a) {
                    return (false, false);
                }
                if match_cnt == 0 || old_a.len() > worst_len {
                    worst_pos = pos;
                    worst_len = old_a.len();
                }
                match_cnt += 1;
            }
        }
        if match_cnt < 4 {
            bucket.push(cid);
            return (true, false);
        }
        if cur_a.len() < worst_len {
            bucket[worst_pos] = cid;
            return (true, true);
        }
        (false, true)
    }

    fn remove(&mut self, cid: ClauseId, arena: &ClauseArena) {
        let lits = &arena.get(cid).lits;
        let h = clause_hash_fast(lits);
        if let Some(bucket) = self.buckets.get_mut(&h) {
            if let Some(pos) = bucket.iter().position(|&x| x == cid) {
                bucket.swap_remove(pos);
            }
        }
    }

    fn clear(&mut self) {
        self.buckets.clear();
    }
}

fn lits_equiv_simple(a: &[FoLit], b: &[FoLit]) -> bool {
    clause_lits_equiv(a, b)
}
