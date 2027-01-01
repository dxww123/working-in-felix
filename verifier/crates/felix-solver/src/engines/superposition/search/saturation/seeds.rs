//! Generate the same seed batches in proof-arena order in both modes.
use super::super::{
    equality::projector_seeds, inputs::use_set_of_support, seed_horn_guard_and_eq_units,
    seed_one_guard_ctor_eqs, DISCONNECTED_DIST,
};
use super::{ClauseId, End, FoAtom, Pass, PassInputs, Policy};
use crate::engines::superposition::calculus::{
    deduplicate_literals, destructive_equality_resolve, detect_injectivity_rule,
    seed_unit_pred_diseqs, StepOrigin,
};
use crate::engines::superposition::ho_infer::{
    detect_choice_axiom, is_bool_tautology, seed_pos_pred_ext,
};
use crate::engines::superposition::search::inferences::{detect_trans_axiom, RegisterAxiom};

impl Pass<'_> {
    pub(super) fn seed<P: Policy>(
        &mut self,
        branch: &mut P,
        prepared: PassInputs,
    ) -> Result<(), End> {
        let sos = use_set_of_support(
            &prepared.active_inputs,
            &self.policy.strategy,
            self.policy.tier2,
        );
        self.complete &= !sos;
        let mut seeded_pairs: Vec<(ClauseId, bool)> = Vec::with_capacity(prepared.active_inputs.len());
        for (input, sine) in prepared
            .active_inputs
            .into_iter()
            .zip(prepared.input_sine_levels)
        {
            self.charge(1)?;
            let conjecture = input.meta.is_conjecture;
            let distance = if conjecture {
                0
            } else {
                sine.min(DISCONNECTED_DIST)
            };
            let init_age = if self.policy.strategy.sine_to_age && !conjecture {
                u32::from(distance.min(8)).saturating_mul(2)
            } else {
                0
            };
            let before_alloc = self.arena.len();
            let mut id = self
                .arena
                .alloc(input.lits, StepOrigin::Input(input.meta), init_age, distance);
            // Early input deduplication + Destructive Equality Resolution (`X != t ∨ C -> C[X := t]`)
            // BEFORE `def_elim`, `projector_seeds`, `injectivity`, and `seed_horn_guard_and_eq_units`
            // so Mizar/NBG/TPTP axioms with `X != t` guards (e.g. `t41_analmetr`, `SET003` `second5` /
            // `ordered_pair_predicate4`) simplify immediately and participate in startup seeding!
            if self.arena.len() < self.max_arena {
                id = deduplicate_literals(id, &mut self.arena);
                if self.arena.len() < self.max_arena {
                    let after_der = destructive_equality_resolve(id, &mut self.arena);
                    id = if after_der != id && self.arena.len() < self.max_arena {
                        deduplicate_literals(after_der, &mut self.arena)
                    } else {
                        after_der
                    };
                }
            }
            self.generated = self
                .generated
                .saturating_add(self.arena.len().saturating_sub(before_alloc));
            let cl = self.arena.get(id);
            if cl.is_empty() {
                branch.refresh(&self.arena);
                branch.empty(self, id)?;
                return Err(End::Refuted(id));
            }
            if cl.is_tautology() || is_bool_tautology(cl, self.policy.fool) {
                continue;
            }
            seeded_pairs.push((id, conjecture));
        }

        if self.policy.strategy.use_def_elim && seeded_pairs.len() >= 2 {
            let max_arena = self.max_arena;
            let protected = self.policy.def_elim_protected;
            let sym_sorts = &self.policy.sym_sorts;
            let before_arena = self.arena.len();
            let work = &mut self.work;
            let res = super::super::def_elim::eliminate_definitions(
                &mut seeded_pairs,
                protected,
                self.policy.analysis.ho_app_flags(),
                sym_sorts,
                &mut self.arena,
                max_arena,
                |units| {
                    if work.charge(units) {
                        Ok(())
                    } else {
                        Err(End::Work)
                    }
                },
            )?;
            self.generated = self
                .generated
                .saturating_add(self.arena.len().saturating_sub(before_arena));
            if res.dropped_any {
                self.complete = false;
            }
            if let Some(empty_cid) = res.refuted {
                branch.refresh(&self.arena);
                branch.empty(self, empty_cid)?;
                return Err(End::Refuted(empty_cid));
            }
        }

        // Pass 1: detect & quarantine transitivity and Hilbert choice axioms BEFORE seeding
        // any SoS background clause so `self.live.chaining.rels` is complete prior to
        // `LiveSet::seed` and duplicate axioms never escape quarantine.
        let mut surviving_pairs: Vec<(ClauseId, bool)> = Vec::with_capacity(seeded_pairs.len());
        let has_ho_cong_sources = !self.policy.ho_cong_sources.is_empty();
        let has_ho_type_guard_sources = !self.policy.ho_type_guard_sources.is_empty();
        for (id, conjecture) in seeded_pairs {
            if !conjecture && (has_ho_cong_sources || has_ho_type_guard_sources) {
                let mut probe = id;
                let mut cong_src = None;
                let mut tguard_src = None;
                for _ in 0..4 {
                    match &self.arena.get(probe).origin {
                        StepOrigin::Input(m) => {
                            if has_ho_cong_sources
                                && self.policy.ho_cong_sources.contains(&m.root_source)
                            {
                                cong_src = Some((m.root_source, m.source));
                            } else if has_ho_type_guard_sources
                                && self.policy.ho_type_guard_sources.contains(&m.root_source)
                            {
                                tguard_src = Some((m.root_source, m.source));
                            }
                            break;
                        }
                        StepOrigin::DedupLit { parent, .. } => probe = *parent,
                        _ => break,
                    }
                }
                if let Some((root_src, src)) = cong_src {
                    if self.live.guarded_cong.register_clause(
                        root_src,
                        src,
                        id,
                        self.arena.get(id),
                        self.policy.fool,
                    ) {
                        self.complete = false;
                        continue;
                    }
                } else if let Some((root_src, src)) = tguard_src {
                    if self.live.guarded_ho_type.register_clause(
                        root_src,
                        src,
                        id,
                        self.arena.get(id),
                        self.policy.fool,
                    ) {
                        self.complete = false;
                        continue;
                    }
                }
            }
            if !conjecture && self.policy.strategy.ordered_chaining {
                if let Some(ax) = detect_trans_axiom(
                    id,
                    self.arena.get(id),
                    &self.policy.sym_sorts,
                    self.policy.ho,
                    self.policy.fool,
                ) {
                    match self.live.chaining.register_axiom(ax) {
                        RegisterAxiom::Registered | RegisterAxiom::Duplicate => {
                            self.complete = false;
                            continue;
                        }
                        RegisterAxiom::Full => {}
                    }
                }
            }
            if !conjecture && self.policy.strategy.demand_choice {
                if let Some(cax) = detect_choice_axiom(
                    id,
                    self.arena.get(id),
                    self.policy.ho,
                    self.policy.fool,
                ) {
                    let is_dup = self.live.choice_axioms.iter().any(|existing| {
                        let existing_lits = &self.arena.get(existing.cid).lits;
                        let new_lits = &self.arena.get(id).lits;
                        existing.pattern == cax.pattern
                            && existing.pred_var.sort() == cax.pred_var.sort()
                            && ((existing_lits.len() == 2 && new_lits.len() == 2)
                                || super::super::clause_lits_equiv(existing_lits, new_lits))
                    });
                    if is_dup {
                        self.complete = false;
                        continue;
                    }
                    if self.live.choice_axioms.len() < 8 {
                        self.live.choice_axioms.push(cax);
                        self.complete = false;
                        continue;
                    }
                }
            }
            surviving_pairs.push((id, conjecture));
        }

        // Detect constructor exhaustion axioms and active recursive positions from root
        // unconditional clauses before AVATAR branching starts (work-metered).
        if P::AVATAR && self.policy.tier2 {
            let work = &mut self.work;
            self.exhaust = super::super::exhaust::ExhaustIndex::build(
                &surviving_pairs,
                &self.arena,
                self.policy.skolem,
                |units| {
                    if work.charge(units) {
                        Ok(())
                    } else {
                        Err(End::Work)
                    }
                },
            )?;
        }

        // Pass 2: admit surviving clauses with the full `ChainingIndex` relation set active.
        // In Tier-2/3 SoS mode, seed background unit clauses BEFORE background non-units so
        // `unit_subsumption_resolve` and `isolated_var_unit_cut` immediately shrink multi-guard
        // background clauses (e.g. Mizar `m1_subset_1` axioms) before they enter active indices.
        // In Tier-2/3 non-SoS mode, run a single bounded startup guard-peeling pass over wide
        // input clauses (`len >= 4`) against non-conjecture background unit clauses so isolated
        // existential guard literals (e.g. `¬m1_subset_1(E, u1(A))` via `existence_m1_subset_1`)
        // shrink BEFORE passive entry without disturbing conjecture-unit priority or small AVATAR splits!
        if sos && self.policy.tier2 {
            surviving_pairs.sort_by_key(|&(id, conj)| {
                let is_bg_unit = !conj && self.arena.get(id).lits.len() == 1;
                (!conj, !is_bg_unit)
            });
        } else if self.policy.tier2 && surviving_pairs.len() >= 2 {
            let has_wide = surviving_pairs
                .iter()
                .any(|&(id, _)| self.arena.get(id).lits.len() >= 4);
            if has_wide {
                let mut unit_idx = crate::engines::superposition::calculus::UnitLitIndex::default();
                let mut unit_alive: Vec<bool> = Vec::new();
                for &(id, conj) in &surviving_pairs {
                    if conj {
                        continue;
                    }
                    let cl = self.arena.get(id);
                    if let [u] = cl.lits.as_slice() {
                        let slot = unit_alive.len();
                        unit_alive.push(true);
                        unit_idx.insert(id, slot, u.clone(), cl.deriv_dist);
                    }
                }
                if !unit_alive.is_empty() {
                    let mut total_checks = 0usize;
                    let mut reduced_pairs = Vec::with_capacity(surviving_pairs.len());
                    for (mut id, conjecture) in surviving_pairs {
                        if self.arena.get(id).lits.len() >= 4 && self.arena.len() < self.max_arena {
                            let before = self.arena.len();
                            let (u_id, c1) = crate::engines::superposition::calculus::unit_subsumption_resolve(
                                id,
                                &unit_idx,
                                &unit_alive,
                                &self.policy.sym_sorts,
                                &|_| true,
                                &mut self.arena,
                            );
                            total_checks = total_checks.saturating_add(c1);
                            id = u_id;
                            if self.arena.get(id).lits.len() >= 2 && self.arena.len() < self.max_arena {
                                let (iso_id, c2) = crate::engines::superposition::calculus::isolated_var_unit_cut(
                                    id,
                                    &unit_idx,
                                    &unit_alive,
                                    &self.policy.sym_sorts,
                                    &|_| true,
                                    &mut self.arena,
                                );
                                total_checks = total_checks.saturating_add(c2);
                                id = iso_id;
                            }
                            if self.arena.len() > before && self.arena.len() < self.max_arena {
                                id = deduplicate_literals(id, &mut self.arena);
                                if self.arena.len() < self.max_arena {
                                    id = destructive_equality_resolve(id, &mut self.arena);
                                }
                            }
                            self.generated = self
                                .generated
                                .saturating_add(self.arena.len().saturating_sub(before));
                            let cl = self.arena.get(id);
                            if cl.is_empty() {
                                if total_checks > 0 {
                                    self.charge_checks(total_checks)?;
                                }
                                branch.refresh(&self.arena);
                                branch.empty(self, id)?;
                                return Err(End::Refuted(id));
                            }
                            let is_taut =
                                cl.is_tautology() || is_bool_tautology(cl, self.policy.fool);
                            if total_checks >= 64 {
                                self.charge_checks(total_checks)?;
                                total_checks = 0;
                            }
                            if is_taut {
                                continue;
                            }
                        }
                        reduced_pairs.push((id, conjecture));
                    }
                    if total_checks > 0 {
                        self.charge_checks(total_checks)?;
                    }
                    surviving_pairs = reduced_pairs;
                }
            }
        }
        let mut inputs = Vec::with_capacity(surviving_pairs.len());
        let rst_neg_eq_sos = sos && self.policy.strategy.eq_proxy == super::super::EqProxyMode::Rst;
        for (id, conjecture) in surviving_pairs {
            let is_neg_unit_diseq = rst_neg_eq_sos && {
                let lits = &self.arena.get(id).lits;
                lits.len() == 1
                    && !lits[0].positive
                    && matches!(lits[0].atom, FoAtom::Eq(_, _))
            };
            if sos && !conjecture && !is_neg_unit_diseq {
                self.background(branch, id, &mut inputs)?;
            } else {
                inputs.push(id);
                self.candidate(branch, id, false)?;
            }
        }

        let mut commutations = vec![];
        for &id in &inputs {
            let lits = &self.arena.get(id).lits;
            if lits.len() != 1 || !lits[0].positive {
                continue;
            }
            if let FoAtom::Eq(l, r) = lits[0].atom.clone() {
                if let Some(lemma) = self.live.ac.record_unit_eq(
                    id,
                    &l,
                    &r,
                    &self.policy.sym_sorts,
                    &mut self.arena,
                ) {
                    commutations.push(lemma);
                }
            }
        }
        if !self.policy.ho.ext_diff.is_empty() {
            let pred_exts =
                seed_pos_pred_ext(&inputs, self.policy.ho, self.policy.fool, &mut self.arena);
            commutations.extend(pred_exts);
        }
        self.batch(branch, commutations)?;
        let structural = self.policy.tier2 || P::AVATAR;
        let projectors = projector_seeds(
            &inputs,
            &self.policy.sym_sorts,
            &mut self.arena,
            structural,
            &mut self.live.projectors,
        );
        self.batch(branch, projectors)?;
        if structural {
            for &id in &inputs {
                if let Some(rule) = detect_injectivity_rule(id, self.arena.get(id)) {
                    self.live
                        .injectivity
                        .entry(rule.func)
                        .or_default()
                        .push(rule);
                }
            }
        }

        let seed_cap = if structural { 900 } else { 200 };
        let seed_subset_buf: Vec<ClauseId>;
        let seed_slice: Option<&[ClauseId]> = if inputs.len() <= seed_cap {
            Some(&inputs)
        } else if structural {
            // Wide-premise startup seeding (e.g. Mizar40 / TPTP with >900 clauses): instead of
            // bailing out completely, seed over the SInE-distance <= 2 / conjecture-symbol-overlapping
            // subset capped at `seed_cap` (900).
            let mut syms_buf = Vec::new();
            let mut ranked: Vec<(u8, bool, usize, usize, ClauseId)> = Vec::new();
            for &cid in &inputs {
                let cl = self.arena.get(cid);
                let mut touches_conj = cl.deriv_dist <= 2;
                if !touches_conj && self.policy.analysis.has_conjecture && cl.lits.len() <= 5 {
                    syms_buf.clear();
                    super::super::index::collect_clause_syms(&cl.lits, &mut syms_buf);
                    touches_conj = syms_buf
                        .iter()
                        .any(|&s| self.policy.analysis.sym_dist(s) <= 1);
                }
                if touches_conj {
                    ranked.push((
                        cl.deriv_dist,
                        cl.deriv_dist > 2,
                        cl.lits.len(),
                        cl.weight,
                        cid,
                    ));
                }
            }
            if ranked.len() > seed_cap {
                ranked.sort_unstable_by_key(|&(d, far, len, w, cid)| (d, far, len, w, cid.0));
                ranked.truncate(seed_cap);
            }
            seed_subset_buf = ranked.into_iter().map(|(_, _, _, _, cid)| cid).collect();
            (!seed_subset_buf.is_empty()).then_some(&seed_subset_buf)
        } else {
            None
        };
        if let Some(seed_inputs) = seed_slice {
            let before_arena = self.arena.len();
            let max_arena = self.max_arena;
            let work = &mut self.work;
            // Portfolio diversity: enable extended signed-guard/high-arity/alias/fwd-eq
            // startup seeding on Tier-3 deep passes and larger (`>= 24` clauses) Tier-2
            // URR/AVATAR passes, keeping lean baseline seeding on small algebraic problems
            // and pure KBO/LPO Tier-1/Tier-2 passes.
            let extended_seeds = structural
                && (self.policy.deep
                    || (seed_inputs.len() >= 24
                        && (self.policy.strategy.use_urr
                            || self.policy.strategy.use_avatar
                            || self.policy.strategy.sos)));
            let mut units = seed_horn_guard_and_eq_units(
                seed_inputs,
                self.policy.skolem,
                extended_seeds,
                max_arena,
                &self.policy.sym_sorts,
                &mut self.arena,
                |w| work.charge(w),
            )
            .map_err(|()| End::Work)?;
            if structural && self.arena.len() < self.max_arena {
                if !self.live.projectors.is_empty() || !self.live.injectivity.is_empty() {
                    units.extend(seed_one_guard_ctor_eqs(
                        seed_inputs,
                        &self.live.projectors,
                        &self.live.injectivity,
                        &self.policy.sym_sorts,
                        &mut self.arena,
                    ));
                }
                units.extend(seed_unit_pred_diseqs(
                    seed_inputs,
                    &self.policy.sym_sorts,
                    &mut self.arena,
                ));
            }
            self.generated = self.generated.saturating_add(
                self.arena
                    .len()
                    .saturating_sub(before_arena)
                    .saturating_sub(units.len()),
            );
            self.batch(branch, units)?;
        }
        Ok(())
    }

    fn background(
        &mut self,
        branch: &mut impl Policy,
        id: ClauseId,
        inputs: &mut Vec<ClauseId>,
    ) -> Result<(), End> {
        branch.refresh(&self.arena);
        let (id, reduce_checks) = self.live.reduce_candidate(
            id,
            &mut self.arena,
            &self.policy,
            |other| branch.eligible(other, id),
        );
        self.charge_checks(reduce_checks)?;
        branch.refresh(&self.arena);
        let clause = self.arena.get(id);
        if clause.is_empty() {
            branch.empty(self, id)?;
            return Ok(());
        }
        let mut sub_checks = 0usize;
        let skip = clause.is_tautology()
            || is_bool_tautology(clause, self.policy.fool)
            || self.live.subsumed(
                &clause.lits,
                &self.arena,
                None,
                &self.policy.sym_sorts,
                &mut sub_checks,
                |other| branch.eligible(other, id),
            );
        self.charge_checks(sub_checks)?;
        if skip || !branch.remember(id, &self.arena) {
            return Ok(());
        }
        if self.live.residence.retained() >= self.max_retained {
            return Err(End::Limit);
        }
        inputs.push(id);
        if let Some(lemma) = self.live.seed(id, &mut self.arena, &self.policy) {
            inputs.push(lemma);
        }
        branch.refresh(&self.arena);
        Ok(())
    }

    fn batch(&mut self, branch: &mut impl Policy, seeds: Vec<ClauseId>) -> Result<(), End> {
        for id in seeds {
            self.charge(1)?;
            self.generated = self.generated.saturating_add(1);
            self.candidate(branch, id, false)?;
        }
        Ok(())
    }
}
