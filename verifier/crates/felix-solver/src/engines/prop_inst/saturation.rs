//! Incremental propositional closure. Keep forward conclusions before
//! those obtained by triggering earlier implications and disjunctions.
//! The first inserted proof of a term determines its reconstruction.
use super::*;
type Pending<G> = Vec<(CanonicalTerm<G>, FactOrigin<G>)>;
#[derive(Default)]
pub(super) struct SatState {
    processed: usize,
    imp_ids: Vec<usize>,
    iff_ids: Vec<usize>,
    or_ids: Vec<usize>,
    neg_and_ids: Vec<usize>,
}

impl SatState {
    pub(super) fn saturate<G: Clone + Ord>(
        &mut self,
        pool: &mut FactPool<G>,
        budget: &mut BudgetTracker,
    ) -> bool {
        let mut pending = Vec::new();
        while self.processed < pool.facts.len() {
            if !budget.consume_work(1) {
                return false;
            }
            let id = self.processed;
            self.processed += 1;
            if matches!(pool.facts[id].term, CanonicalTerm::Falsum) {
                return true;
            }
            self.forward(pool, id, &mut pending);
            self.reverse(pool, id, &mut pending);
            for (t, orig) in pending.drain(..) {
                pool.insert(t, orig);
            }
        }
        true
    }
    fn forward<G: Clone + Ord>(
        &mut self,
        pool: &FactPool<G>,
        cur_id: usize,
        pending: &mut Pending<G>,
    ) {
        let term_ref = &pool.facts[cur_id].term;
        match term_ref {
            CanonicalTerm::And(l, r) => {
                pending.push((l.as_ref().clone(), FactOrigin::AndLeft(cur_id)));
                pending.push((r.as_ref().clone(), FactOrigin::AndRight(cur_id)));
            }
            CanonicalTerm::Not(inner) => self.negation(inner, pool, cur_id, pending),
            CanonicalTerm::Imp(a, b) => {
                self.imp_ids.push(cur_id);
                if *b.as_ref() == CanonicalTerm::Falsum {
                    // Classical encodings via `=> $false` (common in TH0):
                    // `(X => False) => False` -> `X`
                    // `(A => (B => False)) => False` -> `A` and `B`
                    if let CanonicalTerm::Imp(inner_a, inner_b) = a.as_ref() {
                        if *inner_b.as_ref() == CanonicalTerm::Falsum {
                            pending
                                .push((inner_a.as_ref().clone(), FactOrigin::ImpFalsumDne(cur_id)));
                        } else if let CanonicalTerm::Imp(b2, f2) = inner_b.as_ref() {
                            if *f2.as_ref() == CanonicalTerm::Falsum {
                                pending.push((
                                    inner_a.as_ref().clone(),
                                    FactOrigin::ImpFalsumAndLeft(cur_id),
                                ));
                                pending.push((
                                    b2.as_ref().clone(),
                                    FactOrigin::ImpFalsumAndRight(cur_id),
                                ));
                            }
                        }
                    }
                }
                if let Some(a_id) = pool.find(a.as_ref()) {
                    pending.push((b.as_ref().clone(), FactOrigin::ImpElim(cur_id, a_id)));
                }
                let neg_b = CanonicalTerm::Not(b.clone());
                if let Some(nb_id) = pool.find(&neg_b) {
                    pending.push((
                        CanonicalTerm::Not(a.clone()),
                        FactOrigin::ModusTollens(cur_id, nb_id),
                    ));
                }
            }
            CanonicalTerm::Eq(CoreType::Prop, a, b) => {
                self.iff_ids.push(cur_id);
                if let Some(a_id) = pool.find(a.as_ref()) {
                    pending.push((b.as_ref().clone(), FactOrigin::IffMp(cur_id, a_id)));
                }
                if let Some(b_id) = pool.find(b.as_ref()) {
                    pending.push((a.as_ref().clone(), FactOrigin::IffMpr(cur_id, b_id)));
                }
                let neg_a = CanonicalTerm::Not(a.clone());
                if let Some(na_id) = pool.find(&neg_a) {
                    pending.push((
                        CanonicalTerm::Not(b.clone()),
                        FactOrigin::IffNegMp(cur_id, na_id),
                    ));
                }
                let neg_b = CanonicalTerm::Not(b.clone());
                if let Some(nb_id) = pool.find(&neg_b) {
                    pending.push((
                        CanonicalTerm::Not(a.clone()),
                        FactOrigin::IffNegMpr(cur_id, nb_id),
                    ));
                }
            }
            CanonicalTerm::Or(a, b) => {
                self.or_ids.push(cur_id);
                let neg_a = CanonicalTerm::Not(a.clone());
                if let Some(na_id) = pool.find(&neg_a) {
                    pending.push((
                        b.as_ref().clone(),
                        FactOrigin::DisjSyllLeft {
                            disj: cur_id,
                            neg_left: na_id,
                        },
                    ));
                }
                let neg_b = CanonicalTerm::Not(b.clone());
                if let Some(nb_id) = pool.find(&neg_b) {
                    pending.push((
                        a.as_ref().clone(),
                        FactOrigin::DisjSyllRight {
                            disj: cur_id,
                            neg_right: nb_id,
                        },
                    ));
                }
            }
            _ => {}
        }
    }
    fn negation<G: Clone + Ord>(
        &mut self,
        inner: &CanonicalTerm<G>,
        pool: &FactPool<G>,
        cur_id: usize,
        pending: &mut Pending<G>,
    ) {
        match inner {
            CanonicalTerm::Not(x) => {
                pending.push((x.as_ref().clone(), FactOrigin::Dne(cur_id)));
            }
            CanonicalTerm::Or(a, b) => {
                pending.push((CanonicalTerm::Not(a.clone()), FactOrigin::NotOrLeft(cur_id)));
                pending.push((
                    CanonicalTerm::Not(b.clone()),
                    FactOrigin::NotOrRight(cur_id),
                ));
            }
            CanonicalTerm::Imp(a, b) => {
                pending.push((a.as_ref().clone(), FactOrigin::NotImpLeft(cur_id)));
                pending.push((
                    CanonicalTerm::Not(b.clone()),
                    FactOrigin::NotImpRight(cur_id),
                ));
            }
            CanonicalTerm::And(a, b) => {
                self.neg_and_ids.push(cur_id);
                if let Some(a_id) = pool.find(a.as_ref()) {
                    pending.push((
                        CanonicalTerm::Not(b.clone()),
                        FactOrigin::NotAndRight {
                            neg_and: cur_id,
                            left: a_id,
                        },
                    ));
                }
                if let Some(b_id) = pool.find(b.as_ref()) {
                    pending.push((
                        CanonicalTerm::Not(a.clone()),
                        FactOrigin::NotAndLeft {
                            neg_and: cur_id,
                            right: b_id,
                        },
                    ));
                }
            }
            _ => {}
        }
    }
    fn reverse<G: Clone + Ord>(&self, pool: &FactPool<G>, cur_id: usize, pending: &mut Pending<G>) {
        let cur_term = &pool.facts[cur_id].term;
        let cur_neg_inner = match cur_term {
            CanonicalTerm::Not(inner) => Some(inner.as_ref()),
            _ => None,
        };
        for &prev_id in self.imp_ids.iter() {
            if prev_id >= cur_id {
                break;
            }
            if let CanonicalTerm::Imp(a, b) = &pool.facts[prev_id].term {
                if a.as_ref() == cur_term {
                    pending.push((b.as_ref().clone(), FactOrigin::ImpElim(prev_id, cur_id)));
                } else if cur_neg_inner == Some(b.as_ref()) {
                    pending.push((
                        CanonicalTerm::Not(a.clone()),
                        FactOrigin::ModusTollens(prev_id, cur_id),
                    ));
                }
            }
        }
        for &prev_id in self.iff_ids.iter() {
            if prev_id >= cur_id {
                break;
            }
            if let CanonicalTerm::Eq(CoreType::Prop, a, b) = &pool.facts[prev_id].term {
                if a.as_ref() == cur_term {
                    pending.push((b.as_ref().clone(), FactOrigin::IffMp(prev_id, cur_id)));
                } else if b.as_ref() == cur_term {
                    pending.push((a.as_ref().clone(), FactOrigin::IffMpr(prev_id, cur_id)));
                } else if cur_neg_inner == Some(a.as_ref()) {
                    pending.push((
                        CanonicalTerm::Not(b.clone()),
                        FactOrigin::IffNegMp(prev_id, cur_id),
                    ));
                } else if cur_neg_inner == Some(b.as_ref()) {
                    pending.push((
                        CanonicalTerm::Not(a.clone()),
                        FactOrigin::IffNegMpr(prev_id, cur_id),
                    ));
                }
            }
        }
        if let Some(inner) = cur_neg_inner {
            for &prev_id in self.or_ids.iter() {
                if prev_id >= cur_id {
                    break;
                }
                if let CanonicalTerm::Or(a, b) = &pool.facts[prev_id].term {
                    if inner == a.as_ref() {
                        pending.push((
                            b.as_ref().clone(),
                            FactOrigin::DisjSyllLeft {
                                disj: prev_id,
                                neg_left: cur_id,
                            },
                        ));
                    } else if inner == b.as_ref() {
                        pending.push((
                            a.as_ref().clone(),
                            FactOrigin::DisjSyllRight {
                                disj: prev_id,
                                neg_right: cur_id,
                            },
                        ));
                    }
                }
            }
        }
        for &prev_id in self.neg_and_ids.iter() {
            if prev_id >= cur_id {
                break;
            }
            if let CanonicalTerm::Not(inner) = &pool.facts[prev_id].term {
                if let CanonicalTerm::And(a, b) = inner.as_ref() {
                    if a.as_ref() == cur_term {
                        pending.push((
                            CanonicalTerm::Not(b.clone()),
                            FactOrigin::NotAndRight {
                                neg_and: prev_id,
                                left: cur_id,
                            },
                        ));
                    } else if b.as_ref() == cur_term {
                        pending.push((
                            CanonicalTerm::Not(a.clone()),
                            FactOrigin::NotAndLeft {
                                neg_and: prev_id,
                                right: cur_id,
                            },
                        ));
                    }
                }
            }
        }
    }
}
