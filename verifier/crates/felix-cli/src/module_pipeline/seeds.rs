use super::*;
/// Bounded utility-weighted pool of pre-merged cumulative `ModuleSeedSnapshot`s
/// (`R18-G7-P1-2`, `R19-G7-P1-1`). Strictly caps live snapshot memory while keeping
/// high-fanout hub modules resident and matching ANY pooled ancestor whose
/// `visible_mask.is_subset_of(target_mask)`!
pub(super) struct BoundedSeedPool {
    cap: usize,
    weight_budget: usize,
    entries: Vec<(usize, usize, Arc<ModuleSeedSnapshot>)>,
}

impl BoundedSeedPool {
    pub(super) fn new(cap: usize, weight_budget: usize) -> Self {
        Self {
            cap,
            weight_budget,
            entries: Vec::with_capacity(cap.saturating_add(1)),
        }
    }

    pub(super) fn insert(
        &mut self,
        module_id: usize,
        direct_consumers: usize,
        weights: &[usize],
        seed: Arc<ModuleSeedSnapshot>,
    ) -> Vec<Arc<ModuleSeedSnapshot>> {
        let new_weight = weights[module_id];
        if direct_consumers == 0 || self.cap == 0 || new_weight > self.weight_budget {
            return vec![seed];
        }
        let new_score = new_weight.saturating_mul(direct_consumers);
        let mut weight: usize = self.entries.iter().map(|(id, _, _)| weights[*id]).sum();
        let mut evicted = Vec::new();
        if self.entries.len() >= self.cap || weight + new_weight > self.weight_budget {
            let mut victims: Vec<_> = self
                .entries
                .iter()
                .enumerate()
                .map(|(pos, (id, remaining, _))| (weights[*id].saturating_mul(*remaining), pos))
                .collect();
            victims.sort_unstable();
            let mut count = 0;
            while self.entries.len() - count >= self.cap || weight + new_weight > self.weight_budget
            {
                let (score, pos) = victims[count];
                if new_score < score && direct_consumers <= 1 {
                    return vec![seed];
                }
                weight -= weights[self.entries[pos].0];
                count += 1;
            }
            let mut positions: Vec<_> = victims[..count].iter().map(|&(_, pos)| pos).collect();
            positions.sort_unstable();
            for pos in positions.into_iter().rev() {
                evicted.push(self.entries.swap_remove(pos).2);
            }
        }
        self.entries.push((module_id, direct_consumers, seed));
        evicted
    }

    pub(super) fn take_best_for(
        &mut self,
        target_mask: &felix_checking::ModuleMask,
        direct_imports: &[usize],
        weights: &[usize],
    ) -> (
        Option<Arc<ModuleSeedSnapshot>>,
        Vec<Arc<ModuleSeedSnapshot>>,
    ) {
        let mut dropped = Vec::new();
        let mut best: Option<(usize, Arc<ModuleSeedSnapshot>)> = None;
        let mut kept = Vec::with_capacity(self.entries.len());
        for (id, mut rem, seed) in self.entries.drain(..) {
            let is_direct = direct_imports.contains(&id);
            if is_direct {
                rem = rem.saturating_sub(1);
            }
            let eligible = is_direct || seed.visible_mask().is_subset_of(target_mask);
            if eligible {
                let w = weights[id];
                let is_better = best.as_ref().is_none_or(|(bw, _)| w > *bw);
                if rem == 0 {
                    if is_better {
                        if let Some((_, old)) = best.replace((w, seed)) {
                            dropped.push(old);
                        }
                    } else {
                        dropped.push(seed);
                    }
                } else {
                    if is_better {
                        if let Some((_, old)) = best.replace((w, Arc::clone(&seed))) {
                            dropped.push(old);
                        }
                    }
                    kept.push((id, rem, seed));
                }
            } else if rem == 0 {
                dropped.push(seed);
            } else {
                kept.push((id, rem, seed));
            }
        }
        self.entries = kept;
        (best.map(|(_, s)| s), dropped)
    }

    pub(super) fn release_for(&mut self, direct_imports: &[usize]) -> Vec<Arc<ModuleSeedSnapshot>> {
        let mut dropped = Vec::new();
        let mut kept = Vec::with_capacity(self.entries.len());
        for (id, mut rem, seed) in self.entries.drain(..) {
            if direct_imports.contains(&id) {
                rem = rem.saturating_sub(1);
                if rem == 0 {
                    dropped.push(seed);
                    continue;
                }
            }
            kept.push((id, rem, seed));
        }
        self.entries = kept;
        dropped
    }
}
