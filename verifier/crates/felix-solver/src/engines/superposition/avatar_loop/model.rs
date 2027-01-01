//! Maintain the live branch after each SAT step. Dormant proofs occupy
//! arena space only. A model flip can affect the passive queue alone.
use super::*;

impl Avatar {
    pub(super) fn suspend(&mut self, pass: &mut Pass<'_>, id: ClauseId) {
        if matches!(
            pass.arena.get(id).origin,
            StepOrigin::AvatarAssume | StepOrigin::AvatarAssumeComp { .. }
        ) || self.sleeping.contains(&id)
        {
            return;
        }
        if self.dormant.len() >= 2048 {
            pass.complete = false;
            return;
        }
        self.sleeping.insert(id);
        self.dormant.push(id);
    }

    pub(super) fn admit(
        &mut self,
        pass: &mut Pass<'_>,
        id: ClauseId,
        priority: bool,
    ) -> Result<(), End> {
        if !pass.live.residence.contains(id) && self.remember(id, &pass.arena) {
            if !pass.has_room() {
                self.reserve(pass);
            }
            pass.enqueue(id, priority)?;
        }
        Ok(())
    }

    fn revise(&mut self, pass: &mut Pass<'_>) -> Result<(), End> {
        // Reset LRS weight ratchet on SAT model switch so newly revived branch clauses aren't clipped.
        pass.reset_lrs();
        let count = pass.live.active.len()
            + pass.live.residence.passive_count()
            + self.dormant.len()
            + self.frozen.len();
        pass.charge((count / 256).max(1))?;
        let mut changed = false;
        for slot in 0..pass.live.active.len() {
            if !pass.live.alive[slot] {
                continue;
            }
            let id = pass.live.active[slot].cid;
            if !self.holds(id) {
                changed = true;
                pass.live
                    .deactivate(slot, &pass.arena, |id, arena| self.forget(id, arena));
                self.suspend(pass, id);
            }
        }
        if changed {
            pass.live.compact();
        }

        // Every old ticket is withdrawn, even when another clause has
        // superseded its fingerprint in the bounded signature table.
        let passive = pass.live.residence.drain_passive();
        self.seen.clear();
        for (slot, entry) in pass.live.active.iter().enumerate() {
            if pass.live.alive[slot] {
                self.remember(entry.cid, &pass.arena);
            }
        }
        for id in passive {
            if self.holds(id) {
                let priority = matches!(pass.arena.get(id).origin, StepOrigin::AvatarAssume);
                self.admit(pass, id, priority)?;
            } else {
                self.suspend(pass, id);
            }
        }
        for id in std::mem::take(&mut self.dormant) {
            if self.holds(id) {
                self.sleeping.remove(&id);
                self.admit(pass, id, false)?;
            } else {
                self.dormant.push(id);
            }
        }
        for (id, diff) in std::mem::take(&mut self.frozen) {
            if assertions_valid_in_model(&diff, &self.sat) {
                self.frozen.push((id, diff));
            } else {
                self.frozen_set.remove(&id);
                if self.holds(id) {
                    let priority = matches!(pass.arena.get(id).origin, StepOrigin::AvatarAssume);
                    self.admit(pass, id, priority)?;
                } else {
                    self.suspend(pass, id);
                }
            }
        }
        Ok(())
    }

    pub(super) fn sync_model(&mut self, pass: &mut Pass<'_>) -> Result<(), End> {
        let previous = self.model.len();
        let flipped = self
            .model
            .iter()
            .enumerate()
            .any(|(v, &old)| self.sat.val[v] != 0 && make_lit(v, self.sat.val[v] > 0) != old);
        if flipped {
            self.revise(pass)?;
        }
        self.model.resize(self.sat.num_vars, u32::MAX);
        for v in (if flipped { 0 } else { previous })..self.sat.num_vars {
            if self.sat.val[v] == 0 {
                continue;
            }
            let current = make_lit(v, self.sat.val[v] > 0);
            if self.model[v] != current {
                self.model[v] = current;
                match self.atoms[v].clone() {
                    SatAtom::Ground(_) => {
                        let id = self.assume(pass, current)?;
                        if !self.frozen_set.contains(&id) {
                            self.admit(pass, id, true)?;
                        }
                    }
                    SatAtom::Comp(comp_id) => {
                        // Positive-only injection (`sac=none`, Vampire `avsq=off`):
                        // activate `C_i(x̄)` when `b_i = TRUE`, inject nothing when `FALSE`.
                        if self.sat.val[v] > 0 {
                            let id = self.assume_comp(pass, current, comp_id)?;
                            if !self.frozen_set.contains(&id) {
                                self.admit(pass, id, false)?;
                            }
                        }
                    }
                }
            }
        }
        if flipped {
            for i in 0..self.watchers.len() {
                self.fire(pass, i)?;
            }
        } else if let Some(i) = self.watchers.len().checked_sub(1) {
            self.fire(pass, i)?;
        }
        Ok(())
    }

    fn assume(&mut self, pass: &mut Pass<'_>, sl: u32) -> Result<ClauseId, End> {
        if let Some(&id) = self.assumptions.get(&sl) {
            return Ok(id);
        }
        if !pass.has_arena_room() {
            return Err(End::Limit);
        }
        self.refresh(&pass.arena);
        let id = pass.arena.alloc(
            vec![self.ground_literal(sl)],
            StepOrigin::AvatarAssume,
            0,
            0,
        );
        self.assertions.push(vec![sl]);
        self.assumptions.insert(sl, id);
        Ok(id)
    }

    fn assume_comp(&mut self, pass: &mut Pass<'_>, sl: u32, comp_id: u32) -> Result<ClauseId, End> {
        if let Some(&id) = self.assumptions.get(&sl) {
            return Ok(id);
        }
        if !pass.has_arena_room() {
            return Err(End::Limit);
        }
        self.refresh(&pass.arena);
        let lits = pass.arena.avatar_comps[comp_id as usize].lits.clone();
        let id = pass
            .arena
            .alloc(lits, StepOrigin::AvatarAssumeComp { comp_id }, 0, 0);
        self.assertions.push(vec![sl]);
        self.assumptions.insert(sl, id);
        Ok(id)
    }

    pub(super) fn fire(&mut self, pass: &mut Pass<'_>, i: usize) -> Result<(), End> {
        let w = &self.watchers[i];
        let parent = w.cid;
        if !self.holds(parent)
            || !w
                .ground_lits
                .iter()
                .all(|&(_, sl)| self.sat.eval_lit(sl) < 0)
        {
            return Ok(());
        }
        let stripped = if let Some(id) = w.stripped_cid {
            id
        } else {
            let mut cuts = Vec::with_capacity(w.ground_lits.len());
            for (index, sl) in w.ground_lits.clone() {
                let unit = self.assume(pass, lit_neg(sl))?;
                let flip = eq_atoms_flipped(
                    &pass.arena.get(parent).lits[index].atom,
                    &pass.arena.get(unit).lits[0].atom,
                );
                cuts.push((index, unit, 0, flip, FoSubst::new()));
            }
            if !pass.has_arena_room() {
                return Err(End::Limit);
            }
            let original = pass.arena.get(parent);
            let rest = self.watchers[i]
                .nonground_idxs
                .iter()
                .map(|&index| original.lits[index].clone())
                .collect();
            let id = pass.arena.alloc(
                rest,
                StepOrigin::UnitCut { parent, cuts },
                original.age,
                original.deriv_dist,
            );
            self.refresh(&pass.arena);
            self.watchers[i].stripped_cid = Some(id);
            id
        };
        if self.holds(stripped) {
            self.admit(pass, stripped, false)?;
        }
        Ok(())
    }
}
