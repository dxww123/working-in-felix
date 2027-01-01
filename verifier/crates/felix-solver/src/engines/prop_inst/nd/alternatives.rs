//! Bounded elimination, backward chaining and non-invertible introductions.
use super::*;

enum Link {
    Forward,
    Reverse,
    Implication,
}

fn antecedent<'a, G: Eq>(
    fact: &'a CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
) -> Option<(Link, &'a CanonicalTerm<G>)> {
    use CanonicalTerm as T;
    match fact {
        T::Eq(CoreType::Prop, a, b) if a != b && a.as_ref() == goal => Some((Link::Reverse, b)),
        T::Eq(CoreType::Prop, a, b) if a != b && b.as_ref() == goal => Some((Link::Forward, a)),
        T::Imp(a, b)
            if a != b
                && b.as_ref() == goal
                && matches!(
                    a.as_ref(),
                    T::Forall(..) | T::Exists(..) | T::And(..) | T::Or(..) | T::Imp(..) | T::Eq(..)
                ) =>
        {
            Some((Link::Implication, a))
        }
        _ => None,
    }
}

impl<G: Clone + Ord> Search<'_, '_, '_, G> {
    pub(super) fn eliminate_exists(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
        pool: &mut FactPool<G>,
    ) -> Option<BuiltProof<G>> {
        if limits.depth >= MAX_ND_DEPTH || opened_exists.len() >= 4 {
            return None;
        }
        let (ex_id, ty, body, ex_term) = pool.facts.iter().enumerate().find_map(|(id, f)| {
            let CanonicalTerm::Exists(ty, body) = &f.term else {
                return None;
            };
            if matches!(f.origin, FactOrigin::Premise(_)) || opened_exists.contains(&f.term) {
                return None;
            }
            // Skip an existential that already has a witness among the local binders.
            let witnessed = (0..sub_ctx.types().len()).any(|i| {
                let inst = felix_core::instantiate_canonical(&CanonicalTerm::Bound(i), body);
                pool.find(&inst).is_some()
            });
            (!witnessed).then_some((id, ty, body, &f.term))
        })?;
        let ext = sub_ctx.extend_binder(ty.clone());
        let body_sc = ext.scoped_term(body).ok()?;
        let shifted_goal = ext
            .scoped_term(&felix_core::shift_canonical(1, 0, goal.term()))
            .ok()?;
        let child = ext.extend_hypothesis(body_sc.clone());
        let next_opened: Vec<_> = opened_exists
            .iter()
            .chain(std::iter::once(ex_term))
            .map(|t| felix_core::shift_canonical(1, 0, t))
            .collect();
        let inner = self.prove(&child, &shifted_goal, &next_opened, limits.child())?;
        let ex = pool.materialize(ex_id, sub_ctx, self.rec);
        let implication = self.rec.prove_imp_intro(body_sc, inner);
        self.rec
            .prove_exists_elim_in(sub_ctx, ex.ok()?, goal.clone(), implication.ok()?)
            .ok()
    }

    pub(super) fn split_disjunction(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
        pool: &mut FactPool<G>,
    ) -> Option<BuiltProof<G>> {
        if limits.splits == 0 || limits.depth >= MAX_ND_DEPTH || self.budget.remaining_work() < 128
        {
            return None;
        }
        let (id, a, b) = pool.facts.iter().enumerate().find_map(|(id, f)| {
            let CanonicalTerm::Or(a, b) = &f.term else {
                return None;
            };
            (pool.find(a).is_none()
                && pool.find(b).is_none()
                && !matches!(f.origin, FactOrigin::Premise(_)))
            .then_some((id, a, b))
        })?;
        let a_sc = sub_ctx.scoped_term(a).ok()?;
        let b_sc = sub_ctx.scoped_term(b).ok()?;
        let child = Limits {
            splits: limits.splits - 1,
            ..limits.child()
        };
        let left = self.prove(
            &sub_ctx.extend_hypothesis(a_sc.clone()),
            goal,
            opened_exists,
            child,
        )?;
        let right = self.prove(
            &sub_ctx.extend_hypothesis(b_sc.clone()),
            goal,
            opened_exists,
            child,
        )?;
        let disj = pool.materialize(id, sub_ctx, self.rec).ok()?;
        let imp_l = self.rec.prove_imp_intro(a_sc, left).ok()?;
        let imp_r = self.rec.prove_imp_intro(b_sc, right).ok()?;
        self.rec.prove_or_elim_in(sub_ctx, disj, imp_l, imp_r).ok()
    }

    pub(super) fn unfold(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
        pool: &mut FactPool<G>,
    ) -> Option<BuiltProof<G>> {
        if limits.backward == 0
            || *goal.term() == CanonicalTerm::Falsum
            || limits.depth >= MAX_ND_DEPTH
        {
            return None;
        }
        let candidates: Vec<_> = pool
            .facts
            .iter()
            .enumerate()
            .filter_map(|(id, f)| {
                let (direction, term) = antecedent(&f.term, goal.term())?;
                Some((id, direction, term.clone()))
            })
            .take(4)
            .collect();
        let child = Limits {
            backward: limits.backward - 1,
            ..limits.child()
        };
        for (id, direction, term) in candidates {
            self.searching()?;
            let Ok(subgoal) = sub_ctx.scoped_term(&term) else {
                continue;
            };
            if let Some(pf) = self.attempt_in(pool, |s, p| {
                let proof = s.prove(sub_ctx, &subgoal, opened_exists, child)?;
                let link = p.materialize(id, sub_ctx, s.rec).ok()?;
                match direction {
                    Link::Forward => s.rec.prove_eq_mp(link, proof),
                    Link::Reverse => s
                        .rec
                        .prove_symm_in(sub_ctx, link)
                        .and_then(|sym| s.rec.prove_eq_mp(sym, proof)),
                    Link::Implication => s.rec.prove_imp_elim(link, proof),
                }
                .ok()
            }) {
                return Some(pf);
            }
        }
        None
    }

    pub(super) fn choose_side(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
    ) -> Option<BuiltProof<G>> {
        let CanonicalTerm::Or(a, b) = goal.term() else {
            return None;
        };
        let a = sub_ctx.scoped_term(a).ok()?;
        let b = sub_ctx.scoped_term(b).ok()?;
        let child = limits.choice();
        self.attempt(|s| {
            let pf = s.prove(sub_ctx, &a, opened_exists, child)?;
            s.rec.prove_or_left_in(sub_ctx, pf, b.clone()).ok()
        })
        .or_else(|| {
            self.attempt(|s| {
                let pf = s.prove(sub_ctx, &b, opened_exists, child)?;
                s.rec.prove_or_right_in(sub_ctx, a, pf).ok()
            })
        })
    }

    pub(super) fn choose_witness(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
        pool: &FactPool<G>,
    ) -> Option<BuiltProof<G>> {
        let CanonicalTerm::Exists(CoreType::Set, body) = goal.term() else {
            return None;
        };
        let body_sc = sub_ctx
            .extend_binder(CoreType::Set)
            .scoped_term(body)
            .ok()?;
        let max = if limits.depth >= 4 { 4 } else { 8 };
        let candidates = witnesses(sub_ctx, pool, body, max);
        candidates.into_iter().find_map(|witness| {
            self.attempt(|s| {
                let w_sc = sub_ctx.scoped_term(&witness).ok()?;
                if *w_sc.core_type() != CoreType::Set {
                    return None;
                }
                let inst = felix_core::instantiate_canonical(&witness, body);
                let inst_sc = sub_ctx.scoped_term(&inst).ok()?;
                let pf = s.prove(sub_ctx, &inst_sc, opened_exists, limits.choice())?;
                s.rec
                    .prove_exists_intro_in(sub_ctx, w_sc, body_sc.clone(), pf)
                    .ok()
            })
        })
    }

    pub(super) fn contradiction(
        &mut self,
        sub_ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        opened_exists: &[CanonicalTerm<G>],
        limits: Limits,
    ) -> Option<BuiltProof<G>> {
        if !limits.classical
            || *goal.term() == CanonicalTerm::Falsum
            || limits.depth >= MAX_ND_DEPTH
        {
            return None;
        }
        let neg = sub_ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(goal.term().clone())))
            .ok()?;
        let ext = sub_ctx.extend_hypothesis(neg);
        let falsum = ext.scoped_term(&CanonicalTerm::Falsum).ok()?;
        let proof = self.prove(
            &ext,
            &falsum,
            opened_exists,
            Limits {
                classical: false,
                ..limits.child()
            },
        )?;
        self.rec
            .prove_by_contradiction_in(sub_ctx, goal, proof)
            .ok()
    }
}

impl Limits {
    fn choice(self) -> Self {
        Self {
            splits: self.splits.saturating_sub(1),
            classical: false,
            ..self.child()
        }
    }
}

/// Prefer witnesses matched directly against a pool fact. Fill remaining
/// positions from the bounded ground-term collection, in stable order.
fn witnesses<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    pool: &FactPool<G>,
    body: &CanonicalTerm<G>,
    max: usize,
) -> Vec<CanonicalTerm<G>> {
    let mut candidates = Vec::new();
    for f in &pool.facts {
        let mut slots = [None];
        if match_pattern(body, &f.term, 1, 0, &mut slots) {
            if let Some(w) = slots[0].take() {
                if !candidates.contains(&w) {
                    candidates.push(w);
                    if candidates.len() == max {
                        return candidates;
                    }
                }
            }
        }
    }
    let mut buckets = BTreeMap::new();
    let mut total = 0;
    let roots: Vec<_> = pool.facts.iter().take(24).map(|f| &f.term).collect();
    collect_ground_terms(ctx, &roots, &mut buckets, &mut total);
    if let Some(sets) = buckets.get(&CoreType::Set) {
        for w in sets.iter().take(max) {
            if !candidates.contains(w) {
                candidates.push(w.clone());
                if candidates.len() == max {
                    break;
                }
            }
        }
    }
    candidates
}
