//! Stable active slots, passive tickets, and indices share the same
//! lifecycle. Proof arena entries remain available after retirement.
mod reduction;
#[cfg(test)]
mod tests;
use super::super::calculus::{
    backward_subsumption_demodulate_single_rule, binary_resolve_inferences, clause_feature_mask,
    forward_demodulate_single_rule, subsumes_lits, subsumes_lits_metered, BinaryClauseIndex,
    ClauseArena, CondEqRule, CondRewriteIndex, InjectivityRule, StepOrigin, UnitEqRule,
    UnitLitIndex,
};
use super::super::ordering::{select_literals, SymPrecedence};
use super::super::term::{
    term_sort, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, FoolSyms, HoMeta, SymId, VAR_ID_MASK,
};
use super::super::unify::match_atom_orient;
use super::dtree::{Cell, DTree};
use super::fvi::{FeatureVector, FeatureVectorTree};
use super::super::ho_infer::{
    choice_inferences, ChoiceAxiom, GuardedCongTable, GuardedHoTypeTable, RigidCtxIndex,
};
use super::inferences::{
    detect_extensionality_lit, ChainingIndex, Derived, InferenceIndex, Mode, Round, Stop,
    UnitRules, UrrIndex,
};
use super::residence::Residence;
use super::{
    lit_head_tag, register_unit_eq_rules, AcTracker, ActiveEntry, ProblemAnalysis, RewriteIndex,
    StrategySpec, MAX_DERIVED_PER_GIVEN,
};
use std::collections::HashMap;

type Constructors = HashMap<(SymId, FoTerm), Vec<(ClauseId, usize, bool)>>;

pub(crate) struct Selection<'a> {
    pub strategy: StrategySpec,
    pub analysis: ProblemAnalysis,
    pub precedence: SymPrecedence,
    pub skolem: &'a [bool],
    pub def_elim_protected: &'a [bool],
    pub cc_safe: &'a [bool],
    /// Original symbol flags populated ONLY when `ho.ho_app_by_sym` is non-empty (empty on FOF).
    pub is_original: &'a [bool],
    pub sym_sorts: Vec<u16>,
    pub fool: Option<FoolSyms>,
    pub arg_cong: &'a [(u16, SymId, u16)],
    pub ho: &'a HoMeta,
    pub ho_cong_sources: &'a [super::super::cnf::InputSource],
    pub ho_type_guard_sources: &'a [super::super::cnf::InputSource],
    pub tier2: bool,
    pub deep: bool,
}

#[derive(Default)]
pub(crate) struct LiveSet {
    pub residence: Residence,
    pub active: Vec<ActiveEntry>,
    pub alive: Vec<bool>,
    pub units: UnitLitIndex,
    pub max_demod_weight: usize,
    pub ac: AcTracker,
    pub projectors: HashMap<SymId, Vec<(ClauseId, bool)>>,
    pub injectivity: HashMap<SymId, Vec<InjectivityRule>>,
    fvi: FeatureVectorTree<usize>,
    binary: BinaryClauseIndex,
    cond_rewrites: CondRewriteIndex,
    rewrites: RewriteIndex,
    by_rhs: Constructors,
    lit_heads: HashMap<(bool, Option<SymId>), Vec<usize>>,
    /// DTree instance indices for fast backward unit subsumption & backward Unit BSR
    /// (indexing `Eq(l, r)` symmetrically under `SymId(0)` so equality units never fall back
    /// to O(|Active|) linear scans).
    bw_pred_pos: DTree<usize>,
    bw_pred_neg: DTree<usize>,
    bw_eq_pos: DTree<usize>,
    bw_eq_neg: DTree<usize>,
    /// Long clauses (`lits.len() > 10` or background seeds with `lits.len() > 6`) bypass `bw_*`
    /// DTrees and sit here so backward unit subsumption remains complete at near-zero build cost.
    bw_overflow: Vec<usize>,
    bw_dead: usize,
    bw_scratch: Vec<Cell>,
    bw_cands: Vec<usize>,
    inference: InferenceIndex,
    urr: UrrIndex,
    pub chaining: ChainingIndex,
    pub choice_axioms: Vec<ChoiceAxiom>,
    seen_choice_insts: std::collections::HashSet<(usize, FoTerm)>,
    pub guarded_cong: GuardedCongTable,
    pub guarded_ho_type: GuardedHoTypeTable,
    pub rigid_ctx: RigidCtxIndex,
    ext_clauses: Vec<(ClauseId, usize, usize, u16)>,
    dead: usize,
}

/// Plain saturation does not need a model or SAT literals.
pub(crate) struct Branch<Eligible, Valid, Forget> {
    pub eligible: Eligible,
    pub valid: Valid,
    pub forget: Forget,
}

impl LiveSet {
    #[inline]
    pub(crate) fn rewrites(&self) -> &RewriteIndex {
        &self.rewrites
    }

    fn activate(
        &mut self,
        id: ClauseId,
        arena: &ClauseArena,
        policy: &Selection<'_>,
    ) -> (usize, Option<FeatureVector>, Vec<CondEqRule>) {
        let clause = arena.get(id);
        let lits = &clause.lits;
        let selected = select_literals(
            policy.strategy.ordering,
            policy.strategy.lit_sel,
            lits,
            &policy.precedence,
            &policy.analysis.sym_freqs,
            &policy.analysis.eq_like_preds,
            &policy.analysis.unary_rare_tier,
            policy.strategy.relaxed_dom,
            policy.skolem,
            policy.tier2,
            |l| self.inference.count_partners(l),
        );
        let (pos_cnt, neg_cnt, sym_mask) = clause_feature_mask(lits);
        let slot = self.active.len();
        self.residence.activate(id);
        self.active.push(ActiveEntry {
            cid: id,
            selected,
            max_var: clause.max_var(),
            pos_cnt,
            neg_cnt,
            sym_mask,
            lit_len: lits.len().min(u16::MAX as usize) as u16,
            max_lit_weight: max_weight(lits),
        });
        self.alive.push(true);
        let fv = if lits.len() >= 2 {
            let fv = FeatureVector::from_lits(lits);
            self.fvi.insert(slot, fv);
            Some(fv)
        } else {
            None
        };
        if lits.len() == 2 {
            self.binary.insert(id, slot, lits, clause.deriv_dist);
        }
        let added_conds =
            if policy.tier2 && policy.analysis.has_eq && (2..=8).contains(&lits.len()) {
                self.cond_rewrites.insert_clause(
                    id,
                    slot,
                    lits,
                    self.active[slot].max_var,
                    clause.deriv_dist,
                    policy.strategy.ordering,
                    &policy.precedence,
                    &policy.sym_sorts,
                    policy.skolem,
                )
            } else {
                Vec::new()
            };
        if !policy.ho.ho_app_by_sym.is_empty() && !policy.is_original.is_empty() {
            self.rigid_ctx.observe_clause(
                clause,
                policy.is_original,
                policy.fool,
                &policy.sym_sorts,
            );
        }
        (slot, fv, added_conds)
    }

    pub(crate) fn deactivate(
        &mut self,
        slot: usize,
        arena: &ClauseArena,
        mut forget: impl FnMut(ClauseId, &ClauseArena),
    ) {
        if let Some(id) = retire(
            &mut self.alive,
            &self.active,
            &mut self.residence,
            &mut self.dead,
            &mut self.bw_dead,
            slot,
        ) {
            forget(id, arena);
        }
    }

    pub(crate) fn compact(&mut self) {
        let alive = &self.alive;
        self.dead = 0;
        self.fvi.compact(|&s| alive[s]);
        self.inference.compact(alive);
        self.rewrites.compact(alive);
        for items in self.lit_heads.values_mut() {
            items.retain(|&slot| alive[slot]);
        }
        // Compact `bw_*` DTrees lazily (at >= max(256, active/3) retirements) so high-churn
        // Tier-2 problems do not pay 4 DTree bottom-up sweeps every 64 retirements.
        if self.bw_dead >= (self.active.len() / 3).max(256) {
            self.bw_dead = 0;
            self.bw_pred_pos.compact(|&slot| alive[slot]);
            self.bw_pred_neg.compact(|&slot| alive[slot]);
            self.bw_eq_pos.compact(|&slot| alive[slot]);
            self.bw_eq_neg.compact(|&slot| alive[slot]);
            self.bw_overflow.retain(|&slot| alive[slot]);
        }
        for items in self.by_rhs.values_mut() {
            items.retain(|&(_, slot, _)| alive[slot]);
        }
        self.units.compact(alive);
        self.binary.compact(alive);
        self.cond_rewrites.compact(alive);
        self.urr.compact(alive);
        self.chaining.compact(alive);
        self.ext_clauses.retain(|&(_, slot, _, _)| alive[slot]);
    }

    fn index_heads(&mut self, slot: usize, lits: &[FoLit], is_seed: bool) {
        let index_bw = lits.len() <= if is_seed { 6 } else { 10 };
        if !index_bw {
            self.bw_overflow.push(slot);
        }
        for lit in lits {
            let items = self.lit_heads.entry(lit_head_tag(lit)).or_default();
            if items.last() != Some(&slot) {
                items.push(slot);
            }
            if !index_bw {
                continue;
            }
            match &lit.atom {
                FoAtom::Pred(p, args) if !args.is_empty() => {
                    let dt = if lit.positive {
                        &mut self.bw_pred_pos
                    } else {
                        &mut self.bw_pred_neg
                    };
                    dt.insert_pred(*p, args, slot, &mut self.bw_scratch);
                }
                FoAtom::Eq(l, r) => {
                    let dt = if lit.positive {
                        &mut self.bw_eq_pos
                    } else {
                        &mut self.bw_eq_neg
                    };
                    dt.insert_pair(l, r, slot, &mut self.bw_scratch);
                    if l != r {
                        dt.insert_pair(r, l, slot, &mut self.bw_scratch);
                    }
                }
                _ => {}
            }
        }
        if self.dead >= (self.active.len() / 8).max(64) {
            self.compact();
        }
    }
    /// Background axioms in set-of-support mode do not generate pairs
    /// among themselves.
    pub(crate) fn seed(
        &mut self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
    ) -> Option<ClauseId> {
        let (slot, _, _) = self.activate(id, arena, policy);
        let clause = arena.get(id);
        self.index_heads(slot, &clause.lits, true);
        self.inference.index_seed(
            slot,
            &clause.lits,
            &self.active[slot].selected,
            policy.strategy.ordering,
            &policy.precedence,
            policy.analysis.has_eq,
            policy.strategy.eq_proxy,
        );
        if policy.strategy.use_urr {
            self.urr
                .insert_clause(id, slot, &clause.lits, self.active[slot].max_var);
        }
        if !self.chaining.is_empty() {
            self.chaining
                .index_clause(slot, &clause.lits, &self.active[slot].selected);
        }
        if policy.strategy.ext_res && policy.analysis.has_eq {
            self.ext_clauses
                .retain(|&(_, s, _, _)| self.alive.get(s).copied().unwrap_or(false));
            if self.ext_clauses.len() < 16 {
                if let Some((ext_lit, ext_sort)) = detect_extensionality_lit(&clause.lits) {
                    self.ext_clauses.push((id, slot, ext_lit, ext_sort));
                }
            }
        }
        let [unit] = clause.lits.as_slice() else {
            return None;
        };
        self.units.insert(id, slot, unit.clone(), clause.deriv_dist);
        let FoLit {
            positive: true,
            atom: FoAtom::Eq(left, right),
        } = unit
        else {
            return None;
        };
        register_unit_eq_rules(
            id,
            slot,
            left,
            right,
            clause.deriv_dist,
            policy.strategy.ordering,
            &policy.precedence,
            &policy.sym_sorts,
            &mut self.rewrites,
            &mut self.max_demod_weight,
        );
        let (left, right) = (left.clone(), right.clone());
        self.ac
            .record_unit_eq(id, &left, &right, &policy.sym_sorts, arena)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn advance(
        &mut self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        age: u32,
        max_arena: usize,
        mode: Mode,
        mut branch: Branch<
            impl Fn(ClauseId) -> bool,
            impl Fn(ClauseId) -> bool,
            impl FnMut(ClauseId, &ClauseArena),
        >,
        mut charge: impl FnMut(usize) -> bool,
    ) -> Result<Derived, Stop> {
        let (slot, fv_opt, added_conds) = self.activate(id, arena, policy);
        let mut unit_derived = vec![];
        let mut simplified = vec![];
        if let [unit] = arena.get(id).lits.as_slice() {
            let unit = unit.clone();
            self.subsume_previous(
                &unit,
                arena,
                &policy.sym_sorts,
                &branch.eligible,
                &mut branch.forget,
                &mut charge,
            )?;
            if policy.tier2 {
                self.unit_resolve_previous(
                    id,
                    slot,
                    &unit,
                    age,
                    max_arena,
                    policy.deep,
                    arena,
                    &policy.sym_sorts,
                    &mut simplified,
                    &branch.eligible,
                    &mut branch.forget,
                    &mut charge,
                )?;
            }
            let dist = arena.get(id).deriv_dist;
            self.units.insert(id, slot, unit.clone(), dist);
            if policy.tier2 && policy.analysis.has_eq && !self.cond_rewrites.is_empty() {
                let matching_rules = self.cond_rewrites.rules_for_unit_guard(&unit, &self.alive, 6);
                if !matching_rules.is_empty() && !charge(1) {
                    return Err(Stop::Work);
                }
                let is_avatar = matches!(mode, Mode::Avatar { .. });
                for rule in &matching_rules {
                    if !(branch.valid)(rule.clause_id) {
                        continue;
                    }
                    // Unit-triggered contextual BSD: in Plain mode assertions are empty so retiring
                    // is sound; in AVATAR mode pass `allow_retire_in_avatar = false` (`true` for
                    // `is_avatar` + `force_non_retire = true`) so `old` is preserved alongside `new`.
                    self.bsd_previous(
                        rule,
                        arena,
                        policy,
                        max_arena,
                        is_avatar,
                        true,
                        32,
                        4,
                        &mut simplified,
                        &branch.eligible,
                        &branch.valid,
                        &mut branch.forget,
                        &mut charge,
                    )?;
                }
            }
            if let FoLit {
                positive: true,
                atom: FoAtom::Eq(left, right),
            } = unit
            {
                UnitRules {
                    ac: &mut self.ac,
                    projectors: &self.projectors,
                    injectivity: &self.injectivity,
                    by_rhs: &mut self.by_rhs,
                    alive: &self.alive,
                    sym_sorts: &policy.sym_sorts,
                }
                .derive(
                    id,
                    slot,
                    &left,
                    &right,
                    age,
                    arena,
                    &mut unit_derived,
                    &branch.valid,
                );
                let rules = register_unit_eq_rules(
                    id,
                    slot,
                    &left,
                    &right,
                    dist,
                    policy.strategy.ordering,
                    &policy.precedence,
                    &policy.sym_sorts,
                    &mut self.rewrites,
                    &mut self.max_demod_weight,
                );
                for rule in rules.iter().filter(|r| r.preoriented) {
                    self.rewrite_previous(
                        rule,
                        arena,
                        policy,
                        max_arena,
                        &mut simplified,
                        &branch.eligible,
                        &mut branch.forget,
                        &mut charge,
                    )?;
                }
            }
        } else if let Some(fv) = fv_opt {
            if (2..=5).contains(&arena.get(id).lits.len()) && !self.fvi.is_empty() {
                self.subsume_previous_multi(
                    slot,
                    id,
                    &fv,
                    arena,
                    &policy.sym_sorts,
                    &branch.eligible,
                    &mut branch.forget,
                    &mut charge,
                )?;
            }
            if !added_conds.is_empty() {
                let is_avatar = matches!(mode, Mode::Avatar { .. });
                for rule in &added_conds {
                    self.bsd_previous(
                        rule,
                        arena,
                        policy,
                        max_arena,
                        is_avatar,
                        false,
                        128,
                        16,
                        &mut simplified,
                        &branch.eligible,
                        &branch.valid,
                        &mut branch.forget,
                        &mut charge,
                    )?;
                }
            }
        }
        // Index literal heads after backward subsumption, so a unit
        // cannot subsume itself.
        self.index_heads(slot, &arena.get(id).lits, false);
        if policy.strategy.use_urr {
            let max_var = self.active[slot].max_var;
            self.urr
                .insert_clause(id, slot, &arena.get(id).lits, max_var);
            self.urr.derive_for_given(
                id,
                &self.active[slot].selected,
                max_var,
                &self.alive,
                &policy.sym_sorts,
                age,
                max_arena,
                arena,
                &branch.valid,
                &mut charge,
                &mut unit_derived,
            )?;
        }
        if policy.strategy.ext_res && policy.analysis.has_eq {
            self.extensionality_inferences(
                id,
                slot,
                age,
                max_arena,
                arena,
                &policy.sym_sorts,
                &branch.valid,
                &mut charge,
                &mut unit_derived,
            )?;
        }
        if !self.chaining.is_empty() {
            self.chaining.derive_for_given(
                id,
                slot,
                &self.active,
                &self.alive,
                policy.strategy.ordering,
                &policy.precedence,
                &policy.sym_sorts,
                age,
                max_arena,
                arena,
                &branch.valid,
                &mut charge,
                &mut unit_derived,
            )?;
        }
        if !self.choice_axioms.is_empty() && unit_derived.len() < MAX_DERIVED_PER_GIVEN {
            let before = unit_derived.len();
            choice_inferences(
                id,
                &self.choice_axioms,
                &mut self.seen_choice_insts,
                &policy.sym_sorts,
                age,
                max_arena,
                arena,
                &mut unit_derived,
            );
            let added = unit_derived.len().saturating_sub(before);
            if added > 0 && !charge(added) {
                return Err(Stop::Work);
            }
        }
        if !self.guarded_cong.is_empty() && unit_derived.len() < MAX_DERIVED_PER_GIVEN {
            let before = unit_derived.len();
            self.guarded_cong.derive_for_given(
                id,
                self.active[slot].sym_mask,
                policy.fool,
                &policy.sym_sorts,
                age,
                max_arena,
                arena,
                &mut unit_derived,
            );
            let added = unit_derived.len().saturating_sub(before);
            if added > 0 && !charge(added) {
                return Err(Stop::Work);
            }
        }
        if !self.guarded_ho_type.is_empty() && unit_derived.len() < MAX_DERIVED_PER_GIVEN {
            let before = unit_derived.len();
            self.guarded_ho_type.derive_for_given(
                id,
                policy.fool,
                &policy.sym_sorts,
                age,
                max_arena,
                arena,
                &mut unit_derived,
            );
            let added = unit_derived.len().saturating_sub(before);
            if added > 0 && !charge(added) {
                return Err(Stop::Work);
            }
        }
        self.inference.generate(
            Round {
                given_slot: slot,
                active: &self.active,
                alive: &self.alive,
                ordering: policy.strategy.ordering,
                prec: &policy.precedence,
                sym_sorts: &policy.sym_sorts,
                fool: policy.fool,
                arg_cong: policy.arg_cong,
                ho: policy.ho,
                gen_age: age,
                max_arena,
                has_eq: policy.analysis.has_eq,
                eq_proxy: policy.strategy.eq_proxy,
                deep: policy.deep,
                mode,
            },
            arena,
            unit_derived,
            simplified,
            charge,
        )
    }

    /// Vampire `er=filter`-style Extensionality Resolution: resolves recognized extensionality
    /// clauses (`X = Y ∨ R`) against selected negative equalities `s ≠ t` (at least one non-var
    /// side) via ordinary `StepOrigin::Resolution` (100% sound, AVATAR-safe, completeness-preserving).
    /// Uses a dedicated local cap (`MAX_EXT_DERIVED_PER_GIVEN`) so extensionality never starves
    /// `Round::resolve` or `Round::superpose`.
    #[allow(clippy::too_many_arguments)]
    fn extensionality_inferences(
        &mut self,
        id: ClauseId,
        slot: usize,
        age: u32,
        max_arena: usize,
        arena: &mut ClauseArena,
        sym_sorts: &[u16],
        valid: &impl Fn(ClauseId) -> bool,
        charge: &mut impl FnMut(usize) -> bool,
        out: &mut Vec<ClauseId>,
    ) -> Result<(), Stop> {
        const MAX_EXT_DERIVED_PER_GIVEN: usize = 24;
        const MAX_EXT_BACKWARD_SCAN: usize = 256;
        const MAX_EXT_BACKWARD_PARTNERS: usize = 32;
        let mut ext_added = 0usize;

        // Forward extensionality: selected negative equalities `s ≠ t` of `id` against active
        // extensionality clauses.
        if !self.ext_clauses.is_empty() && out.len() < MAX_DERIVED_PER_GIVEN {
            let neg_eqs: Vec<(usize, u16)> = {
                let lits = &arena.get(id).lits;
                self.active[slot]
                    .selected
                    .iter()
                    .filter_map(|&li| {
                        let lit = &lits[li];
                        if lit.positive {
                            return None;
                        }
                        if let FoAtom::Eq(l, r) = &lit.atom {
                            if matches!(l, FoTerm::Var(_)) && matches!(r, FoTerm::Var(_)) {
                                return None;
                            }
                            let sort = if sym_sorts.is_empty() {
                                0
                            } else {
                                term_sort(l, sym_sorts)
                            };
                            Some((li, sort))
                        } else {
                            None
                        }
                    })
                    .collect()
            };
            for (li, eq_sort) in neg_eqs {
                if ext_added >= MAX_EXT_DERIVED_PER_GIVEN || out.len() >= MAX_DERIVED_PER_GIVEN {
                    break;
                }
                for &(ext_cid, ext_slot, ext_lit, ext_sort) in &self.ext_clauses {
                    if ext_added >= MAX_EXT_DERIVED_PER_GIVEN || out.len() >= MAX_DERIVED_PER_GIVEN
                    {
                        break;
                    }
                    if ext_cid == id
                        || !self.alive.get(ext_slot).copied().unwrap_or(false)
                        || (!sym_sorts.is_empty() && ext_sort != eq_sort)
                        || self.active[ext_slot].selected.contains(&ext_lit)
                        || !valid(ext_cid)
                    {
                        continue;
                    }
                    if arena.len() >= max_arena {
                        return Err(Stop::Arena);
                    }
                    if !charge(1) {
                        return Err(Stop::Work);
                    }
                    let before = out.len();
                    binary_resolve_inferences(
                        ext_cid,
                        &[ext_lit],
                        self.active[ext_slot].max_var,
                        id,
                        &[li],
                        sym_sorts,
                        arena,
                        age,
                        out,
                    );
                    ext_added += out.len() - before;
                }
            }
        }
        // Register new input/age<=1 extensionality clause (compacting dead entries first so
        // AVATAR switches never exhaust the 16-clause cap) and run backward extensionality
        // against newest-first sort-matching active negative equalities.
        let ext_info = {
            let cl = arena.get(id);
            if cl.age <= 1 {
                self.ext_clauses
                    .retain(|&(_, s, _, _)| self.alive.get(s).copied().unwrap_or(false));
                if self.ext_clauses.len() < 16 {
                    detect_extensionality_lit(&cl.lits)
                } else {
                    None
                }
            } else {
                None
            }
        };
        if let Some((ext_lit, ext_sort)) = ext_info {
            self.ext_clauses.push((id, slot, ext_lit, ext_sort));
            if !self.active[slot].selected.contains(&ext_lit)
                && ext_added < MAX_EXT_DERIVED_PER_GIVEN
                && out.len() < MAX_DERIVED_PER_GIVEN
            {
                let given_max_var = self.active[slot].max_var;
                let mut raw_scanned = 0usize;
                let mut matched_partners = 0usize;
                let mut candidates: Vec<(ClauseId, Vec<usize>)> = Vec::new();
                for &other_slot in self
                    .inference
                    .all_neg_eq()
                    .iter()
                    .rev()
                    .take(MAX_EXT_BACKWARD_SCAN)
                {
                    raw_scanned += 1;
                    if other_slot == slot
                        || !self.alive.get(other_slot).copied().unwrap_or(false)
                    {
                        continue;
                    }
                    let other_cid = self.active[other_slot].cid;
                    if !valid(other_cid) {
                        continue;
                    }
                    let neg_sels: Vec<usize> = {
                        let lits = &arena.get(other_cid).lits;
                        self.active[other_slot]
                            .selected
                            .iter()
                            .copied()
                            .filter(|&li| {
                                let lit = &lits[li];
                                if lit.positive {
                                    return false;
                                }
                                let FoAtom::Eq(l, r) = &lit.atom else {
                                    return false;
                                };
                                if matches!(l, FoTerm::Var(_)) && matches!(r, FoTerm::Var(_)) {
                                    return false;
                                }
                                sym_sorts.is_empty() || term_sort(l, sym_sorts) == ext_sort
                            })
                            .collect()
                    };
                    if !neg_sels.is_empty() {
                        candidates.push((other_cid, neg_sels));
                        matched_partners += 1;
                        if matched_partners >= MAX_EXT_BACKWARD_PARTNERS {
                            break;
                        }
                    }
                }
                let scan_work = raw_scanned / 64;
                if scan_work > 0 && !charge(scan_work) {
                    return Err(Stop::Work);
                }
                for (other_cid, neg_sels) in candidates {
                    if ext_added >= MAX_EXT_DERIVED_PER_GIVEN || out.len() >= MAX_DERIVED_PER_GIVEN
                    {
                        break;
                    }
                    if arena.len() >= max_arena {
                        return Err(Stop::Arena);
                    }
                    if !charge(1) {
                        return Err(Stop::Work);
                    }
                    let before = out.len();
                    binary_resolve_inferences(
                        id,
                        &[ext_lit],
                        given_max_var,
                        other_cid,
                        &neg_sels,
                        sym_sorts,
                        arena,
                        age,
                        out,
                    );
                    ext_added += out.len() - before;
                }
            }
        }
        Ok(())
    }

    /// Populate `self.bw_cands` with candidate active slots whose literal may be an instance
    /// of `(want_positive, atom)`. Uses bounded/zero-clone DTree instance lookup for all
    /// non-trivial predicates and equalities, falling back to flat `lit_heads` for 0-ary
    /// predicates or all-var queries. Returns `(used_dtree, raw_retrieved)`.
    fn collect_bw_candidates(
        &mut self,
        want_positive: bool,
        atom: &FoAtom,
        max_nodes: usize,
        max_out: usize,
        include_overflow: bool,
    ) -> (bool, usize) {
        self.bw_cands.clear();
        match atom {
            FoAtom::Pred(p, args) => {
                if args.is_empty() || args.iter().all(|a| matches!(a, FoTerm::Var(_))) {
                    if let Some(slots) = self.lit_heads.get(&(want_positive, Some(*p))) {
                        self.bw_cands.extend_from_slice(slots);
                    }
                    let raw = self.bw_cands.len();
                    return (false, raw);
                }
                let dt = if want_positive {
                    &self.bw_pred_pos
                } else {
                    &self.bw_pred_neg
                };
                dt.retrieve_instances_pred_bounded(
                    *p,
                    args,
                    max_nodes,
                    max_out,
                    &mut self.bw_scratch,
                    &mut self.bw_cands,
                );
                if include_overflow && !self.bw_overflow.is_empty() {
                    self.bw_cands.extend_from_slice(&self.bw_overflow);
                }
                let raw = self.bw_cands.len();
                self.bw_cands.sort_unstable();
                self.bw_cands.dedup();
                (true, raw)
            }
            FoAtom::Eq(l, r) => {
                if matches!(l, FoTerm::Var(_)) && matches!(r, FoTerm::Var(_)) {
                    if let Some(slots) = self.lit_heads.get(&(want_positive, None)) {
                        self.bw_cands.extend_from_slice(slots);
                    }
                    let raw = self.bw_cands.len();
                    return (false, raw);
                }
                let dt = if want_positive {
                    &self.bw_eq_pos
                } else {
                    &self.bw_eq_neg
                };
                dt.retrieve_instances_pair_bounded(
                    l,
                    r,
                    max_nodes,
                    max_out,
                    &mut self.bw_scratch,
                    &mut self.bw_cands,
                );
                if include_overflow && !self.bw_overflow.is_empty() {
                    self.bw_cands.extend_from_slice(&self.bw_overflow);
                }
                let raw = self.bw_cands.len();
                self.bw_cands.sort_unstable();
                self.bw_cands.dedup();
                (true, raw)
            }
        }
    }

    fn subsume_previous(
        &mut self,
        unit: &FoLit,
        arena: &ClauseArena,
        sym_sorts: &[u16],
        eligible: &impl Fn(ClauseId) -> bool,
        forget: &mut impl FnMut(ClauseId, &ClauseArena),
        charge: &mut impl FnMut(usize) -> bool,
    ) -> Result<(), Stop> {
        let (_, raw_len) = self.collect_bw_candidates(unit.positive, &unit.atom, 0, 0, true);
        if self.bw_cands.is_empty() {
            return Ok(());
        }
        let ret_work = raw_len / 128;
        if ret_work > 0 && !charge(ret_work) {
            return Err(Stop::Work);
        }
        let cands = std::mem::take(&mut self.bw_cands);
        let one = std::slice::from_ref(unit);
        let (pos, neg, mask) = clause_feature_mask(one);
        let mut scanned = 0usize;
        let mut dead_skips = 0usize;
        let mut res = Ok(());
        for &slot in &cands {
            if !self.alive[slot] {
                dead_skips += 1;
                if dead_skips.is_multiple_of(256) && !charge(1) {
                    res = Err(Stop::Work);
                    break;
                }
                continue;
            }
            scanned += 1;
            if scanned.is_multiple_of(64) && !charge(1) {
                res = Err(Stop::Work);
                break;
            }
            let old = &self.active[slot];
            if eligible(old.cid)
                && pos <= old.pos_cnt
                && neg <= old.neg_cnt
                && (mask & !old.sym_mask) == 0
                && subsumes_lits(one, &arena.get(old.cid).lits, sym_sorts)
            {
                if let Some(id) = retire(
                    &mut self.alive,
                    &self.active,
                    &mut self.residence,
                    &mut self.dead,
                    &mut self.bw_dead,
                    slot,
                ) {
                    forget(id, arena);
                }
            }
        }
        self.bw_cands = cands;
        res
    }

    /// Vampire-style Backward Unit Subsumption Resolution (Unit BSR): when a new unit clause
    /// `U = [u]` is activated, retrieve candidate active multi-literal clauses via DTree
    /// instance indices (eliminating O(|Active|) equality scans and the 512 raw-slot cap)
    /// and cut matching opposite-sign literals `¬σ(u)` out of live active clauses via
    /// `StepOrigin::UnitCut`. Shortened clauses bypass derived weight caps via `simplified`.
    #[allow(clippy::too_many_arguments)]
    fn unit_resolve_previous(
        &mut self,
        unit_cid: ClauseId,
        unit_slot: usize,
        unit: &FoLit,
        age: u32,
        max_arena: usize,
        deep: bool,
        arena: &mut ClauseArena,
        sym_sorts: &[u16],
        simplified: &mut Vec<ClauseId>,
        eligible: &impl Fn(ClauseId) -> bool,
        forget: &mut impl FnMut(ClauseId, &ClauseArena),
        charge: &mut impl FnMut(usize) -> bool,
    ) -> Result<(), Stop> {
        if matches!(
            &unit.atom,
            FoAtom::Eq(FoTerm::Var(_), FoTerm::Var(_))
        ) {
            return Ok(());
        }
        // On Tier-2 (`!deep`), skip high-fanout 1-variable unary predicate units `±P(X)`
        // (e.g. generic typing guards) whose opposite `lit_heads` bucket exceeds 256.
        if !deep {
            if let FoAtom::Pred(p, args) = &unit.atom {
                if args.len() == 1 && matches!(args[0], FoTerm::Var(_)) {
                    let bucket_len = self
                        .lit_heads
                        .get(&(!unit.positive, Some(*p)))
                        .map_or(0, Vec::len);
                    if bucket_len > 256 {
                        return Ok(());
                    }
                }
            }
        }
        let (max_nodes, max_out) = if deep { (0usize, 0usize) } else { (1024usize, 256usize) };
        let (used_dtree, raw_len) =
            self.collect_bw_candidates(!unit.positive, &unit.atom, max_nodes, max_out, false);
        if self.bw_cands.is_empty() {
            return Ok(());
        }
        let ret_work = raw_len / 128;
        if ret_work > 0 && !charge(ret_work) {
            return Err(Stop::Work);
        }
        let cands = std::mem::take(&mut self.bw_cands);
        let mut slots: Vec<usize> = Vec::new();
        let mut raw_seen = 0usize;
        // Tier-3 (`deep`) scans the full DTree retrieval. Tier-2 bounds
        // retrieval and sets `live_cap = 64`.
        let raw_cap = if used_dtree { usize::MAX } else { 512 };
        let live_cap = if !deep {
            64
        } else if used_dtree {
            256
        } else {
            128
        };
        let mut res = Ok(());
        for &s in cands.iter().rev().take(raw_cap) {
            raw_seen += 1;
            if raw_seen.is_multiple_of(64) && !charge(1) {
                res = Err(Stop::Work);
                break;
            }
            if s != unit_slot && self.alive[s] && self.active[s].lit_len >= 2 {
                slots.push(s);
                if slots.len() >= live_cap {
                    break;
                }
            }
        }
        self.bw_cands = cands;
        res?;
        if slots.is_empty() {
            return Ok(());
        }
        let unit_cl = arena.get(unit_cid);
        let unit_max_var = unit_cl.max_var();
        let unit_dist = unit_cl.deriv_dist;
        let unit_weight = unit.weight();
        let mut scanned = 0usize;
        for old_slot in slots {
            if !self.alive[old_slot] {
                continue;
            }
            scanned += 1;
            if scanned.is_multiple_of(32) && !charge(1) {
                return Err(Stop::Work);
            }
            let old_entry = &self.active[old_slot];
            let old_cid = old_entry.cid;
            if !eligible(old_cid) || usize::from(old_entry.max_lit_weight) < unit_weight {
                continue;
            }
            let offset = old_entry.max_var;
            if offset.saturating_add(unit_max_var) > VAR_ID_MASK {
                continue;
            }
            let hit = {
                let old_cl = arena.get(old_cid);
                let mut cuts: Vec<(usize, ClauseId, u32, bool, FoSubst)> = Vec::new();
                for (i, lit) in old_cl.lits.iter().enumerate() {
                    if lit.positive == unit.positive || lit.weight() < unit_weight {
                        continue;
                    }
                    if let Some((mut matcher, eq_flipped)) =
                        match_atom_orient(&unit.atom, &lit.atom, sym_sorts)
                    {
                        matcher.shift_keys(offset);
                        cuts.push((i, unit_cid, offset, eq_flipped, matcher));
                    }
                }
                if cuts.is_empty() {
                    None
                } else {
                    let mut cut_flags = vec![false; old_cl.lits.len()];
                    for &(i, _, _, _, _) in &cuts {
                        cut_flags[i] = true;
                    }
                    let new_lits: Vec<FoLit> = old_cl
                        .lits
                        .iter()
                        .enumerate()
                        .filter(|&(k, _)| !cut_flags[k])
                        .map(|(_, l)| l.clone())
                        .collect();
                    Some((new_lits, cuts, old_cl.deriv_dist.min(unit_dist)))
                }
            };
            let Some((new_lits, cuts, dist)) = hit else {
                continue;
            };
            if arena.len() >= max_arena {
                return Err(Stop::Arena);
            }
            let new_cid = arena.alloc(
                new_lits,
                StepOrigin::UnitCut {
                    parent: old_cid,
                    cuts,
                },
                age,
                dist,
            );
            if let Some(retired_id) = retire(
                &mut self.alive,
                &self.active,
                &mut self.residence,
                &mut self.dead,
                &mut self.bw_dead,
                old_slot,
            ) {
                forget(retired_id, arena);
            }
            simplified.push(new_cid);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn subsume_previous_multi(
        &mut self,
        new_slot: usize,
        new_id: ClauseId,
        fv: &FeatureVector,
        arena: &ClauseArena,
        sym_sorts: &[u16],
        eligible: &impl Fn(ClauseId) -> bool,
        forget: &mut impl FnMut(ClauseId, &ClauseArena),
        charge: &mut impl FnMut(usize) -> bool,
    ) -> Result<(), Stop> {
        let new_lits = &arena.get(new_id).lits;
        let new_max_w = self.active[new_slot].max_lit_weight;
        let mut cands = Vec::new();
        let mut visited = 0usize;
        let alive = &self.alive;
        let active = &self.active;
        let min_len = new_lits.len();
        self.fvi.find_subsumed(
            fv,
            64,
            1024,
            &mut visited,
            |s| {
                s != new_slot
                    && alive[s]
                    && usize::from(active[s].lit_len) >= min_len
                    && active[s].max_lit_weight >= new_max_w
                    && eligible(active[s].cid)
            },
            &mut cands,
        );
        let tree_work = visited / 128;
        if tree_work > 0 && !charge(tree_work) {
            return Err(Stop::Work);
        }
        let mut checked = 0usize;
        let mut total_steps = 0usize;
        for slot in cands {
            if total_steps >= 512 {
                break;
            }
            if !self.alive[slot] {
                continue;
            }
            let old = &self.active[slot];
            checked += 1;
            if checked.is_multiple_of(32) && !charge(1) {
                return Err(Stop::Work);
            }
            let mut steps = 0usize;
            let hit = subsumes_lits_metered(
                new_lits,
                &arena.get(old.cid).lits,
                sym_sorts,
                &mut steps,
            );
            total_steps += steps;
            if hit {
                if let Some(id) = retire(
                    &mut self.alive,
                    &self.active,
                    &mut self.residence,
                    &mut self.dead,
                    &mut self.bw_dead,
                    slot,
                ) {
                    forget(id, arena);
                }
            }
        }
        let step_work = total_steps / 64;
        if step_work > 0 && !charge(step_work) {
            return Err(Stop::Work);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite_previous(
        &mut self,
        rule: &UnitEqRule,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        max_arena: usize,
        created: &mut Vec<ClauseId>,
        eligible: &impl Fn(ClauseId) -> bool,
        forget: &mut impl FnMut(ClauseId, &ClauseArena),
        charge: &mut impl FnMut(usize) -> bool,
    ) -> Result<(), Stop> {
        let mut inst_slots = Vec::new();
        self.inference
            .retrieve_demod_instances(&rule.from, &mut inst_slots);
        if inst_slots.is_empty() {
            return Ok(());
        }
        let mut scanned = 0usize;
        for slot in inst_slots {
            if slot == rule.slot || !self.alive[slot] {
                continue;
            }
            if arena.len() >= max_arena {
                return Err(Stop::Arena);
            }
            scanned += 1;
            if scanned.is_multiple_of(32) && !charge(1) {
                return Err(Stop::Work);
            }
            let old = self.active[slot].cid;
            let new = forward_demodulate_single_rule(
                old,
                rule,
                policy.skolem,
                policy.strategy.ordering,
                &policy.precedence,
                &policy.sym_sorts,
                arena,
            );
            if new != old {
                if eligible(old) {
                    if let Some(id) = retire(
                        &mut self.alive,
                        &self.active,
                        &mut self.residence,
                        &mut self.dead,
                        &mut self.bw_dead,
                        slot,
                    ) {
                        forget(id, arena);
                    }
                }
                created.push(new);
            }
        }
        Ok(())
    }

    /// Vampire-style Backward Subsumption Demodulation (BSD): when a newly activated
    /// conditional equality `rule` (`2..=5` lits) enters the active set, retrieve existing
    /// active clauses containing instances of `rule.from` via `demod_subterm_dtree` and
    /// simplify them in-place via FSD / unit-discharged contextual demodulation.
    /// In AVATAR mode, only retires `old` when `eligible(old) && !used_unit` so assertions
    /// never grow on retired clauses; otherwise emits the simplified clause alongside `old`.
    #[allow(clippy::too_many_arguments)]
    fn bsd_previous(
        &mut self,
        rule: &CondEqRule,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        max_arena: usize,
        is_avatar: bool,
        unit_triggered: bool,
        scan_cap: usize,
        rewrite_cap: usize,
        created: &mut Vec<ClauseId>,
        eligible: &impl Fn(ClauseId) -> bool,
        valid: &impl Fn(ClauseId) -> bool,
        forget: &mut impl FnMut(ClauseId, &ClauseArena),
        charge: &mut impl FnMut(usize) -> bool,
    ) -> Result<(), Stop> {
        let mut inst_slots = Vec::new();
        self.inference
            .retrieve_demod_instances(&rule.from, &mut inst_slots);
        if inst_slots.is_empty() {
            return Ok(());
        }
        let ret_cost = (inst_slots.len() / 64).max(1);
        if !charge(ret_cost) {
            return Err(Stop::Work);
        }
        let mut scanned = 0usize;
        let mut rewritten = 0usize;
        let mut checks_acc = 0usize;
        // Iterate newest/conjecture clauses first so background axioms do not starve BSD.
        for slot in inst_slots.into_iter().rev() {
            if slot == rule.slot || !self.alive[slot] {
                continue;
            }
            if scanned >= scan_cap || rewritten >= rewrite_cap {
                break;
            }
            if arena.len() >= max_arena {
                return Err(Stop::Arena);
            }
            let old = self.active[slot].cid;
            if !valid(old) || usize::from(self.active[slot].lit_len) > 16 {
                continue;
            }
            scanned += 1;
            let (bsd_res, checks) = backward_subsumption_demodulate_single_rule(
                old,
                rule,
                &self.units,
                &self.alive,
                policy.skolem,
                policy.strategy.ordering,
                &policy.precedence,
                &policy.sym_sorts,
                valid,
                arena,
            );
            checks_acc = checks_acc.saturating_add(checks).saturating_add(1);
            if checks_acc >= 16 {
                let units_cost = checks_acc / 16;
                checks_acc %= 16;
                if !charge(units_cost) {
                    return Err(Stop::Work);
                }
            }
            if let Some((new, used_unit)) = bsd_res {
                if eligible(old) && (!is_avatar || (!used_unit && !unit_triggered)) {
                    if let Some(id) = retire(
                        &mut self.alive,
                        &self.active,
                        &mut self.residence,
                        &mut self.dead,
                        &mut self.bw_dead,
                        slot,
                    ) {
                        forget(id, arena);
                    }
                }
                created.push(new);
                rewritten += 1;
            }
        }
        Ok(())
    }
}

/// A stale index hit can neither refund a second slot nor affect a
/// reactivated copy of the same proof ID at a newer slot.
fn retire(
    alive: &mut [bool],
    entries: &[ActiveEntry],
    residence: &mut Residence,
    dead: &mut usize,
    bw_dead: &mut usize,
    slot: usize,
) -> Option<ClauseId> {
    if !std::mem::replace(&mut alive[slot], false) {
        return None;
    }
    let id = entries[slot].cid;
    residence.deactivate(id);
    *dead += 1;
    *bw_dead += 1;
    Some(id)
}

fn max_weight(lits: &[FoLit]) -> u16 {
    lits.iter()
        .map(FoLit::weight)
        .max()
        .unwrap_or(0)
        .min(u16::MAX as usize) as u16
}
