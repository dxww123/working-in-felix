//! Logical clause membership is independent of the proof arena, duplicate
//! fingerprints, and stale entries in the three physical priority queues.
use super::super::calculus::ClauseArena;
use super::super::term::ClauseId;
use super::{ProblemAnalysis, SeenTable, StrategySpec};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Member {
    #[default]
    Absent,
    Passive(usize, u8),
    Active,
}

/// The same proof ID can become passive again after a model change. Its
/// previous tickets in other queues must never select the new occurrence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Ticket {
    pub(super) id: ClauseId,
    serial: usize,
}

type Weighted = Reverse<(usize, usize, Ticket)>;
#[cfg(feature = "guidance")]
type NeuralEntry = (i32, Reverse<(usize, Ticket)>);

pub(crate) struct Residence {
    members: Vec<Member>,
    active: usize,
    passive: usize,
    processing: Option<ClauseId>,
    serial: usize,
    age: VecDeque<Ticket>,
    /// Vampire `sine_to_age` (`s2a`) min-heap ordered by `(cl.age, serial)`; empty when disabled.
    age_heap: BinaryHeap<Reverse<(u32, Ticket)>>,
    weight: BinaryHeap<Weighted>,
    goal: BinaryHeap<Weighted>,
    /// Vampire `positive_literal_split_queue` (`plsq`) heap for Horn / all-negative clauses
    /// (`pos_lits <= pos_lit_split_cutoff`); empty when disabled.
    horn: BinaryHeap<Weighted>,
    /// Vampire `sine_level_split_queue` (`slsq`) heap for conjecture-close clauses
    /// (`deriv_dist <= 1`); empty when disabled or when no conjecture exists.
    sine_close: BinaryHeap<Weighted>,
    /// Vampire `ho_split_queue` (`hsq`) heap for pure first-order clauses (`0` `HoApp` symbols)
    /// on higher-order problems; empty when disabled or on FOF problems.
    fo_only: BinaryHeap<Weighted>,
    /// ENIGMA-style global neural priority queue (max-heap by advisor score; ties broken by
    /// shorter clause length, then older ticket). Allocated lazily only when `Advisor::clauses`
    /// returns valid scores.
    #[cfg(feature = "guidance")]
    neural: BinaryHeap<NeuralEntry>,
    /// Newly enqueued passive clauses waiting to be batch-scored before the next selection.
    #[cfg(feature = "guidance")]
    unscored: Vec<(ClauseId, Ticket, usize, bool)>,
    /// Pass-local score cache indexed by `ClauseId.0` so AVATAR model switches restore
    /// neural priorities in O(1) without redundant advisor calls.
    #[cfg(feature = "guidance")]
    neural_scores: Vec<Option<i32>>,
    /// Incremental passive-clause weight histogram (`weight.min(255)`) for O(1) Vampire LRS pruning.
    weight_hist: [u32; 256],
}

impl Default for Residence {
    fn default() -> Self {
        Self {
            members: Vec::new(),
            active: 0,
            passive: 0,
            processing: None,
            serial: 0,
            age: VecDeque::new(),
            age_heap: BinaryHeap::new(),
            weight: BinaryHeap::new(),
            goal: BinaryHeap::new(),
            horn: BinaryHeap::new(),
            sine_close: BinaryHeap::new(),
            fo_only: BinaryHeap::new(),
            #[cfg(feature = "guidance")]
            neural: BinaryHeap::new(),
            #[cfg(feature = "guidance")]
            unscored: Vec::new(),
            #[cfg(feature = "guidance")]
            neural_scores: Vec::new(),
            weight_hist: [0u32; 256],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Queue {
    Age,
    Weight,
    Goal,
    Horn,
    SineClose,
    FoOnly,
    #[cfg(feature = "guidance")]
    Neural,
}

impl Queue {
    #[inline]
    fn choose_split_non_age(
        use_ho: bool,
        use_slsq: bool,
        use_plsq: bool,
        directed: bool,
        non_age_ord: usize,
    ) -> Self {
        let general = if directed { Self::Goal } else { Self::Weight };
        // Non-starving Vampire ratios: `plsq` runs 1:4 (20% of non-Age steps), and combined
        // multi-split schedules keep `general` (`Goal`/`Weight`) at >= 60% of non-Age steps.
        match (use_ho, use_slsq, use_plsq) {
            (true, true, true) => match non_age_ord % 10 {
                0 | 5 => Self::FoOnly,
                2 => Self::SineClose,
                7 => Self::Horn,
                _ => general,
            },
            (false, true, true) => match non_age_ord % 10 {
                0 | 5 => Self::SineClose,
                2 | 7 => Self::Horn,
                _ => general,
            },
            (true, true, false) => match non_age_ord % 10 {
                0 | 5 => Self::FoOnly,
                2 | 7 => Self::SineClose,
                _ => general,
            },
            (true, false, true) => match non_age_ord % 10 {
                0 | 5 => Self::FoOnly,
                2 | 7 => Self::Horn,
                _ => general,
            },
            (true, false, false) => match non_age_ord % 5 {
                0 | 2 => Self::FoOnly,
                _ => general,
            },
            (false, true, false) => {
                if non_age_ord % 4 == 0 {
                    Self::SineClose
                } else {
                    general
                }
            }
            (false, false, true) => {
                if non_age_ord.is_multiple_of(2) {
                    Self::Horn
                } else {
                    general
                }
            }
            (false, false, false) => general,
        }
    }

    pub(crate) fn choose(
        strategy: &StrategySpec,
        conjecture: bool,
        has_ho_app: bool,
        step: usize,
        #[cfg(feature = "guidance")] has_neural: bool,
    ) -> Self {
        let directed = strategy.goal_directed && conjecture;
        let use_ho = strategy.ho_split_queue && has_ho_app;
        let use_slsq = strategy.sine_level_split_queue && conjecture;
        let use_plsq = strategy.pos_lit_split_queue;
        let any_split = use_ho || use_slsq || use_plsq;
        #[cfg(feature = "guidance")]
        if has_neural {
            if strategy.awr_age > 0 && (!strategy.use_avatar || strategy.awr_weight > 0) {
                let ages = strategy.awr_age as usize;
                let non_age = usize::from(strategy.awr_weight).max(1);
                let phase = step % (ages + non_age);
                if phase < ages {
                    return Self::Age;
                }
                let k = phase - ages;
                let cycle = step / (ages + non_age);
                return if k % 3 != 2 {
                    Self::Neural
                } else if directed && (cycle + (k / 3)).is_multiple_of(2) {
                    Self::Goal
                } else {
                    Self::Weight
                };
            }
            return match step % 6 {
                5 => Self::Age,
                0 | 1 | 3 => Self::Neural,
                2 => Self::Weight,
                _ => {
                    if directed {
                        Self::Goal
                    } else {
                        Self::Weight
                    }
                }
            };
        }
        if strategy.awr_age > 0 && (!strategy.use_avatar || strategy.awr_weight > 0) {
            let ages = strategy.awr_age as usize;
            let non_age = usize::from(strategy.awr_weight).max(1);
            let period = ages + non_age;
            let phase = step % period;
            if phase < ages {
                return Self::Age;
            }
            if any_split {
                let non_age_ord = (step / period) * non_age + (phase - ages);
                return Self::choose_split_non_age(
                    use_ho,
                    use_slsq,
                    use_plsq,
                    directed,
                    non_age_ord,
                );
            }
            return if directed && strategy.nongoal_weight_tenths > 10 {
                // Wide-premise goal-focused strategies use 3:1 Goal:Weight selection.
                if (phase - ages) % 4 != 3 {
                    Self::Goal
                } else {
                    Self::Weight
                }
            } else if directed && phase.is_multiple_of(2) {
                Self::Goal
            } else {
                Self::Weight
            };
        }
        if any_split {
            let period = if directed {
                if strategy.nongoal_weight_tenths > 10 {
                    5
                } else {
                    6
                }
            } else {
                3
            };
            let phase = step % period;
            if phase + 1 == period {
                return Self::Age;
            }
            let non_age_ord = (step / period) * (period - 1) + phase;
            return Self::choose_split_non_age(use_ho, use_slsq, use_plsq, directed, non_age_ord);
        }
        if directed {
            if strategy.nongoal_weight_tenths > 10 {
                match step % 5 {
                    4 => Self::Age,
                    3 => Self::Weight,
                    _ => Self::Goal,
                }
            } else {
                match step % 6 {
                    5 => Self::Age,
                    2 | 4 => Self::Weight,
                    _ => Self::Goal,
                }
            }
        } else if step % 3 == 2 {
            Self::Age
        } else {
            Self::Weight
        }
    }
}

impl Residence {
    pub(crate) fn retained(&self) -> usize {
        self.active + self.passive + usize::from(self.processing.is_some())
    }

    pub(crate) fn passive_count(&self) -> usize {
        self.passive
    }

    /// Stable order for training and inference. Ignore both stale model
    /// tickets and the default choice, even before that ticket is consumed.
    #[cfg(feature = "workload")]
    pub(super) fn alternatives(
        &self,
        default: ClauseId,
        scan: usize,
    ) -> impl Iterator<Item = ClauseId> + '_ {
        self.age
            .iter()
            .take(scan)
            .filter(move |&&t| t.id != default && self.pending(t))
            .map(|t| t.id)
    }

    pub(crate) fn contains(&self, id: ClauseId) -> bool {
        self.processing == Some(id)
            || self
                .members
                .get(id.0 as usize)
                .is_some_and(|m| *m != Member::Absent)
    }

    fn mark(&mut self, id: ClauseId, state: Member) {
        let i = id.0 as usize;
        if i >= self.members.len() {
            self.members.resize(i + 1, Member::Absent);
        }
        self.members[i] = state;
    }

    pub(super) fn enqueue(
        &mut self,
        id: ClauseId,
        priority: bool,
        arena: &ClauseArena,
        analysis: &ProblemAnalysis,
        penalize: bool,
        strategy: &StrategySpec,
    ) -> Option<(Ticket, usize)> {
        let cl = arena.get(id);
        let len = if priority { 1 } else { cl.lits.len() };
        let age_key = if strategy.sine_to_age {
            Some(if priority { 0 } else { cl.age })
        } else {
            None
        };
        let is_horn = strategy.pos_lit_split_queue
            && (priority
                || cl.lits.iter().filter(|l| l.positive).count()
                    <= usize::from(strategy.pos_lit_split_cutoff));
        let is_sine_close = strategy.sine_level_split_queue
            && analysis.has_conjecture
            && (priority || cl.deriv_dist <= 1);
        let is_fo_only = strategy.ho_split_queue
            && analysis.has_ho_app()
            && (priority || !analysis.clause_has_flex_ho_app(&cl.lits));
        let ticket = if priority {
            self.insert_with_hist(
                id,
                true,
                0,
                0,
                0,
                1,
                age_key,
                is_horn.then_some(0),
                is_sine_close.then_some(0),
                is_fo_only.then_some(0),
            )
        } else {
            let fo_w = analysis.fo_like_clause_weight(&cl.lits, cl.weight);
            let mut goal = analysis.goal_weight(&cl.lits, cl.deriv_dist, cl.weight);
            if penalize {
                goal = goal.saturating_add(usize::from(cl.deriv_dist.min(8)) * 4);
            }
            let nongoal_weight_tenths = strategy.nongoal_weight_tenths;
            let sel_w = if nongoal_weight_tenths > 10
                && analysis.has_conjecture
                && cl.deriv_dist > 0
            {
                let scaled = (fo_w.saturating_mul(usize::from(nongoal_weight_tenths)) + 5) / 10;
                if penalize && cl.deriv_dist >= 3 {
                    scaled.saturating_add(usize::from(cl.deriv_dist.min(6) - 2) * 2)
                } else {
                    scaled
                }
            } else {
                fo_w
            };
            let split_w = if analysis.has_conjecture { goal } else { sel_w };
            self.insert_with_hist(
                id,
                false,
                goal,
                sel_w,
                cl.weight,
                cl.lits.len(),
                age_key,
                is_horn.then_some(split_w),
                is_sine_close.then_some(split_w),
                is_fo_only.then_some(split_w),
            )
        }?;
        Some((ticket, len))
    }

    #[cfg_attr(not(test), allow(dead_code))]
    fn insert(
        &mut self,
        id: ClauseId,
        front: bool,
        goal: usize,
        weight: usize,
        len: usize,
    ) -> Option<Ticket> {
        self.insert_with_hist(id, front, goal, weight, weight, len, None, None, None, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn insert_with_hist(
        &mut self,
        id: ClauseId,
        front: bool,
        goal: usize,
        weight: usize,
        hist_weight: usize,
        len: usize,
        age_key: Option<u32>,
        horn_weight: Option<usize>,
        sine_close_weight: Option<usize>,
        fo_only_weight: Option<usize>,
    ) -> Option<Ticket> {
        if self.contains(id) {
            return None;
        }
        let ticket = Ticket {
            id,
            serial: self.serial,
        };
        self.serial += 1;
        let wb = hist_weight.min(255) as u8;
        self.mark(id, Member::Passive(ticket.serial, wb));
        self.weight_hist[wb as usize] = self.weight_hist[wb as usize].saturating_add(1);
        self.passive += 1;
        self.goal.push(Reverse((goal, len, ticket)));
        self.weight.push(Reverse((weight, len, ticket)));
        if let Some(a) = age_key {
            self.age_heap.push(Reverse((a, ticket)));
        }
        if let Some(hw) = horn_weight {
            self.horn.push(Reverse((hw, len, ticket)));
        }
        if let Some(sw) = sine_close_weight {
            self.sine_close.push(Reverse((sw, len, ticket)));
        }
        if let Some(fw) = fo_only_weight {
            self.fo_only.push(Reverse((fw, len, ticket)));
        }
        if front {
            self.age.push_front(ticket);
        } else {
            self.age.push_back(ticket);
        }
        #[cfg(feature = "workload")]
        {
            #[cfg(feature = "guidance")]
            let qmax = self
                .age
                .len()
                .max(self.weight.len())
                .max(self.goal.len())
                .max(self.neural.len());
            #[cfg(not(feature = "guidance"))]
            let qmax = self.age.len().max(self.weight.len()).max(self.goal.len());
            crate::workload::queue_size(qmax);
        }
        Some(ticket)
    }

    pub(super) fn pending(&self, t: Ticket) -> bool {
        self.members
            .get(t.id.0 as usize)
            .is_some_and(|m| matches!(*m, Member::Passive(s, _) if s == t.serial))
    }

    #[cfg(feature = "guidance")]
    #[inline]
    pub(crate) fn has_neural(&self) -> bool {
        !self.neural.is_empty()
    }

    #[cfg(feature = "guidance")]
    #[inline]
    pub(super) fn has_unscored(&self) -> bool {
        !self.unscored.is_empty()
    }

    #[cfg(feature = "guidance")]
    #[inline]
    pub(super) fn cached_neural_score(&self, id: ClauseId) -> Option<i32> {
        self.neural_scores.get(id.0 as usize).copied().flatten()
    }

    #[cfg(feature = "guidance")]
    pub(super) fn cache_and_push_neural(&mut self, id: ClauseId, ticket: Ticket, len: usize, score: i32) {
        let idx = id.0 as usize;
        if idx >= self.neural_scores.len() {
            self.neural_scores.resize(idx + 1, None);
        }
        self.neural_scores[idx] = Some(score);
        if self.pending(ticket) {
            self.neural.push((score, Reverse((len, ticket))));
        }
    }

    #[cfg(feature = "guidance")]
    pub(super) fn push_neural(&mut self, ticket: Ticket, len: usize, score: i32) {
        if self.pending(ticket) {
            self.neural.push((score, Reverse((len, ticket))));
        }
    }

    #[cfg(feature = "guidance")]
    pub(super) fn buffer_unscored(&mut self, id: ClauseId, ticket: Ticket, len: usize, priority: bool) {
        self.unscored.push((id, ticket, len, priority));
    }

    #[cfg(feature = "guidance")]
    pub(super) fn take_unscored(&mut self) -> Vec<(ClauseId, Ticket, usize, bool)> {
        std::mem::take(&mut self.unscored)
    }

    fn reserve_given(&mut self, id: ClauseId) -> ClauseId {
        debug_assert!(self.processing.is_none());
        let Member::Passive(_, wb) = self.members[id.0 as usize] else {
            unreachable!("reserved given clause must be passive");
        };
        self.weight_hist[wb as usize] = self.weight_hist[wb as usize].saturating_sub(1);
        self.mark(id, Member::Absent);
        self.passive -= 1;
        self.processing = Some(id);
        id
    }

    /// Vampire-style Limited Resource Strategy (LRS) weight threshold: find the smallest
    /// clause weight `w` such that the passive set already contains more than `budget_slots`
    /// clauses of weight `<= w`. Clauses heavier than `w` are unlikely to ever be selected
    /// before work exhaustion and can be discarded before simplification.
    pub(crate) fn lrs_weight_limit(&self, est_remaining_selections: usize) -> usize {
        let target = est_remaining_selections
            .saturating_mul(3)
            .saturating_div(2)
            .saturating_add(64);
        if self.passive <= target {
            return usize::MAX;
        }
        let mut cum = 0usize;
        for (w, &cnt) in self.weight_hist.iter().enumerate() {
            // Never ratchet at the clamped overflow bucket 255 (clauses of weight 255..2048).
            if w == 255 {
                return usize::MAX;
            }
            cum = cum.saturating_add(cnt as usize);
            if cum > target {
                return w;
            }
        }
        usize::MAX
    }

    /// Every insertion enters Age, Weight, and Goal (and optionally Neural when scored).
    /// Lazy invalidation ensures obsolete tickets are skipped safely across all queues.
    pub(crate) fn select(&mut self, queue: Queue) -> Option<ClauseId> {
        debug_assert!(self.processing.is_none());
        while self.passive > 0 {
            let ticket = match queue {
                Queue::Age => {
                    if !self.age_heap.is_empty() {
                        self.age_heap.pop().map(|Reverse((_, t))| t)
                    } else {
                        self.age.pop_front()
                    }
                }
                Queue::Weight => self.weight.pop().map(|Reverse((_, _, t))| t),
                Queue::Goal => self.goal.pop().map(|Reverse((_, _, t))| t),
                Queue::Horn => self
                    .horn
                    .pop()
                    .or_else(|| self.goal.pop())
                    .or_else(|| self.weight.pop())
                    .map(|Reverse((_, _, t))| t),
                Queue::SineClose => self
                    .sine_close
                    .pop()
                    .or_else(|| self.goal.pop())
                    .or_else(|| self.weight.pop())
                    .map(|Reverse((_, _, t))| t),
                Queue::FoOnly => self
                    .fo_only
                    .pop()
                    .or_else(|| self.goal.pop())
                    .or_else(|| self.weight.pop())
                    .map(|Reverse((_, _, t))| t),
                #[cfg(feature = "guidance")]
                Queue::Neural => match self.neural.pop() {
                    Some((_, Reverse((_, t)))) => Some(t),
                    // Fall back cleanly to Weight if unscored clauses remain after neural drains.
                    None => self.weight.pop().map(|Reverse((_, _, t))| t),
                },
            }
            .expect("every passive clause has a ticket in each queue");
            if self.pending(ticket) {
                return Some(self.reserve_given(ticket.id));
            }
        }
        None
    }

    pub(crate) fn discard_given(&mut self) {
        let previous = self.processing.take();
        debug_assert!(previous.is_some());
    }

    pub(crate) fn take_given(&mut self) -> Option<ClauseId> {
        self.processing.take()
    }

    pub(crate) fn restore_given(&mut self, id: ClauseId) {
        debug_assert!(self.processing.is_none());
        self.processing = Some(id);
    }

    /// The simplified clause can have a fresh ID. Background axioms may
    /// also enter directly without a preceding selection.
    pub(crate) fn activate(&mut self, id: ClauseId) {
        self.processing = None;
        debug_assert!(!self.contains(id));
        self.mark(id, Member::Active);
        self.active += 1;
    }

    pub(crate) fn deactivate(&mut self, id: ClauseId) {
        debug_assert_eq!(self.members[id.0 as usize], Member::Active);
        self.mark(id, Member::Absent);
        self.active -= 1;
    }

    /// A changed model revalidates all passive signatures, in increasing
    /// proof ID order. Only successfully reinserted clauses occupy slots.
    pub(crate) fn drain_passive(&mut self) -> Vec<ClauseId> {
        let mut ids = Vec::with_capacity(self.passive);
        while let Some(t) = self.age.pop_front() {
            if self.pending(t) {
                self.mark(t.id, Member::Absent);
                ids.push(t.id);
            }
        }
        debug_assert_eq!(ids.len(), self.passive);
        self.passive = 0;
        self.weight_hist.fill(0);
        self.age_heap.clear();
        self.goal.clear();
        self.weight.clear();
        self.horn.clear();
        self.sine_close.clear();
        self.fo_only.clear();
        #[cfg(feature = "guidance")]
        {
            self.neural.clear();
            self.unscored.clear();
        }
        ids.sort_unstable();
        ids
    }

    /// Elect the heaviest quarter, or at least 32 entries in a queue
    /// containing at least 64. Other queues discard obsolete tickets lazily.
    pub(crate) fn evict(&mut self, seen: &mut SeenTable, arena: &ClauseArena) -> bool {
        self.evict_with(|_| true, |id| seen.remove(id, arena))
    }

    /// Evict the heaviest quarter of evictable passive clauses (`can_evict(id)`).
    /// Shared by ordinary saturation and AVATAR (which preserves `AvatarAssume` units).
    pub(crate) fn evict_with(
        &mut self,
        mut can_evict: impl FnMut(ClauseId) -> bool,
        mut on_evict: impl FnMut(ClauseId),
    ) -> bool {
        if self.passive < 64 {
            return false;
        }
        let mut live: Vec<_> = std::mem::take(&mut self.weight)
            .into_iter()
            .map(|Reverse(item)| item)
            .filter(|&(_, _, t)| self.pending(t))
            .collect();
        debug_assert_eq!(live.len(), self.passive);
        live.sort_unstable();
        let target = (live.len() / 4).max(32);
        let mut evicted = 0usize;
        let mut kept = Vec::with_capacity(live.len());
        for item in live.into_iter().rev() {
            let t = item.2;
            if evicted < target && can_evict(t.id) {
                on_evict(t.id);
                if let Member::Passive(_, wb) = self.members[t.id.0 as usize] {
                    self.weight_hist[wb as usize] = self.weight_hist[wb as usize].saturating_sub(1);
                }
                self.mark(t.id, Member::Absent);
                self.passive -= 1;
                evicted += 1;
            } else {
                kept.push(Reverse(item));
            }
        }
        self.weight.extend(kept);
        #[cfg(feature = "guidance")]
        if evicted > 0 {
            if !self.unscored.is_empty() {
                let members = &self.members;
                self.unscored.retain(|&(_, t, _, _)| {
                    members
                        .get(t.id.0 as usize)
                        .is_some_and(|m| matches!(*m, Member::Passive(s, _) if s == t.serial))
                });
            }
            if self.neural.len() > self.passive.saturating_mul(4).max(256) {
                let members = &self.members;
                self.neural.retain(|&(_, Reverse((_, t)))| {
                    members
                        .get(t.id.0 as usize)
                        .is_some_and(|m| matches!(*m, Member::Passive(s, _) if s == t.serial))
                });
            }
        }
        evicted > 0
    }
}

#[cfg(test)]
mod tests;
