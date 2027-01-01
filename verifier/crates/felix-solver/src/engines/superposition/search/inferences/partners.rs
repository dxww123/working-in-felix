//! Active slots are append-only. Candidate buffers are deliberately
//! independent of liveness; each inference checks the caller's live mask.
//! A set-of-support seed is indexed without any axiom/axiom inference.
//!
//! Uses arena-allocated bounded-prefix Discrimination Trees (`DTree`) for predicate
//! resolution, superposition (`FromGiven`/`IntoGiven`), and backward demodulation
//! so deep wrapper encodings (`s(...)`, `aa(...)`, `pp(...)`, `happ(...)`) never
//! suffer flat root-symbol bucket collisions.
use super::super::dtree::{flatten_term_bounded, Cell, DTree};
use super::*;

#[derive(Default)]
pub(in crate::engines::superposition) struct InferenceIndex {
    pub(in crate::engines::superposition) pred_pos_dtree: DTree<usize>,
    pub(in crate::engines::superposition) pred_neg_dtree: DTree<usize>,
    /// Flat live slot lists for O(1)/O(K) fast-path when a query predicate has all-`Var` args
    /// (e.g. FOOL `PropTrue(Xph)` or `cwcel(X, Y)` — avoids 100k-node full-trie DFS walks!).
    pred_pos_all: HashMap<SymId, Vec<usize>>,
    pred_neg_all: HashMap<SymId, Vec<usize>>,
    /// DTree-indexed selected positive/negative equalities (indexed by more specific side)
    /// replacing flat all-pairs `pos_eq_idx × neg_eq_idx` scans during binary resolution!
    pub(in crate::engines::superposition) pos_eq_res_dtree: DTree<usize>,
    pub(in crate::engines::superposition) neg_eq_res_dtree: DTree<usize>,
    /// Flat live slot lists for O(1)/O(K) fast-path when a query equality has a bare `Var` side
    /// (avoids walking the entire 32-cell DTree on `[Cell::Var]` queries like `X = Y`!).
    all_pos_eq: Vec<usize>,
    all_neg_eq: Vec<usize>,
    /// Selected non-variable subterms of active clauses (for superposition `FromGiven`).
    pub(in crate::engines::superposition) subterm_dtree: DTree<usize>,
    /// All non-variable subterms of all literals of active clauses (for backward demodulation).
    pub(in crate::engines::superposition) demod_subterm_dtree: DTree<usize>,
    /// Maximal non-variable sides of selected positive equalities (for superposition `IntoGiven`).
    pub(in crate::engines::superposition) pos_eq_dtree: DTree<usize>,
    pub(super) partners: Vec<usize>,
    pub(super) raw_partners: usize,
    pub(super) candidates: Vec<usize>,
    pub(super) raw_candidates: usize,
    pub(super) normalized: Cost,
    scratch: Vec<Cell>,
}

/// Zero-allocation (inline 32-entry stack) iterative visitor over all non-variable subterms.
#[inline]
fn visit_nonvar_subterms<'a>(root: &'a FoTerm, f: &mut impl FnMut(&'a FoTerm)) {
    let mut inline: [Option<&'a FoTerm>; 32] = [None; 32];
    let mut len = 1usize;
    inline[0] = Some(root);
    let mut spill: Vec<&'a FoTerm> = Vec::new();
    while let Some(cur) = spill.pop().or_else(|| {
        if len > 0 {
            len -= 1;
            inline[len].take()
        } else {
            None
        }
    }) {
        if let FoTerm::App(_, args) = cur {
            f(cur);
            for a in args {
                if matches!(a, FoTerm::App(..)) {
                    if len < 32 {
                        inline[len] = Some(a);
                        len += 1;
                    } else {
                        spill.push(a);
                    }
                }
            }
        }
    }
}

fn index_lit_subterms_dual(
    lit: &FoLit,
    is_selected: bool,
    subterm_dtree: &mut DTree<usize>,
    demod_dtree: &mut DTree<usize>,
    slot: usize,
    scratch: &mut Vec<Cell>,
) {
    let mut insert_one = |sub: &FoTerm| {
        flatten_term_bounded(sub, scratch);
        demod_dtree.insert_flat(scratch, slot);
        if is_selected {
            subterm_dtree.insert_flat(scratch, slot);
        }
    };
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                visit_nonvar_subterms(a, &mut insert_one);
            }
        }
        FoAtom::Eq(l, r) => {
            visit_nonvar_subterms(l, &mut insert_one);
            visit_nonvar_subterms(r, &mut insert_one);
        }
    }
}

impl InferenceIndex {
    pub(in crate::engines::superposition) fn compact(&mut self, alive: &[bool]) {
        self.pos_eq_res_dtree.compact(|&slot| alive[slot]);
        self.neg_eq_res_dtree.compact(|&slot| alive[slot]);
        self.all_pos_eq.retain(|&slot| alive[slot]);
        self.all_neg_eq.retain(|&slot| alive[slot]);
        self.pred_pos_dtree.compact(|&slot| alive[slot]);
        self.pred_neg_dtree.compact(|&slot| alive[slot]);
        self.pred_pos_all.retain(|_, v| {
            v.retain(|&slot| alive[slot]);
            !v.is_empty()
        });
        self.pred_neg_all.retain(|_, v| {
            v.retain(|&slot| alive[slot]);
            !v.is_empty()
        });
        self.subterm_dtree.compact(|&slot| alive[slot]);
        self.demod_subterm_dtree.compact(|&slot| alive[slot]);
        self.pos_eq_dtree.compact(|&slot| alive[slot]);
    }

    pub(in crate::engines::superposition) fn count_partners(&self, lit: &FoLit) -> usize {
        match &lit.atom {
            FoAtom::Pred(sym, args) => {
                if !args.is_empty() && args.iter().all(|a| matches!(a, FoTerm::Var(_))) {
                    let map = if lit.positive {
                        &self.pred_neg_all
                    } else {
                        &self.pred_pos_all
                    };
                    return map.get(sym).map_or(0, Vec::len).min(256);
                }
                let dt = if lit.positive {
                    &self.pred_neg_dtree
                } else {
                    &self.pred_pos_dtree
                };
                dt.count_unifiable_pred(*sym, args, 256)
            }
            FoAtom::Eq(l, r) => {
                if matches!(l, FoTerm::Var(_)) || matches!(r, FoTerm::Var(_)) {
                    let all = if lit.positive {
                        &self.all_neg_eq
                    } else {
                        &self.all_pos_eq
                    };
                    return all.len().min(256);
                }
                let dt = if lit.positive {
                    &self.neg_eq_res_dtree
                } else {
                    &self.pos_eq_res_dtree
                };
                let c1 = dt.count_unifiable_term(l, 256);
                if c1 >= 256 || r == l {
                    c1
                } else {
                    (c1 + dt.count_unifiable_term(r, 256 - c1)).min(256)
                }
            }
        }
    }

    pub(in crate::engines::superposition) fn retrieve_demod_instances(
        &mut self,
        pattern: &FoTerm,
        out: &mut Vec<usize>,
    ) {
        out.clear();
        self.demod_subterm_dtree
            .retrieve_instances_term(pattern, &mut self.scratch, out);
        out.sort_unstable();
        out.dedup();
    }

    #[inline]
    pub(in crate::engines::superposition) fn all_neg_eq(&self) -> &[usize] {
        &self.all_neg_eq
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn index_seed(
        &mut self,
        slot: usize,
        lits: &[FoLit],
        selected: &[usize],
        ordering: OrderingKind,
        prec: &SymPrecedence,
        has_eq: bool,
        eq_proxy: EqProxyMode,
    ) {
        self.index(slot, lits, selected, ordering, prec, has_eq, eq_proxy, false);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn index(
        &mut self,
        slot: usize,
        lits: &[FoLit],
        selected: &[usize],
        ordering: OrderingKind,
        prec: &SymPrecedence,
        has_eq: bool,
        eq_proxy: EqProxyMode,
        lookup: bool,
    ) {
        self.partners.clear();
        for &i in selected {
            let lit = &lits[i];
            match &lit.atom {
                FoAtom::Pred(sym, args) => {
                    if lookup {
                        if !args.is_empty() && args.iter().all(|a| matches!(a, FoTerm::Var(_))) {
                            let map = if lit.positive {
                                &self.pred_neg_all
                            } else {
                                &self.pred_pos_all
                            };
                            if let Some(slots) = map.get(sym) {
                                self.partners.extend_from_slice(slots);
                            }
                        } else {
                            let opp = if lit.positive {
                                &self.pred_neg_dtree
                            } else {
                                &self.pred_pos_dtree
                            };
                            opp.retrieve_unifiable_pred(
                                *sym,
                                args,
                                &mut self.scratch,
                                &mut self.partners,
                            );
                        }
                    }
                    if !args.is_empty() {
                        let all_map = if lit.positive {
                            &mut self.pred_pos_all
                        } else {
                            &mut self.pred_neg_all
                        };
                        let entry = all_map.entry(*sym).or_default();
                        if entry.last() != Some(&slot) {
                            entry.push(slot);
                        }
                    }
                    let same = if lit.positive {
                        &mut self.pred_pos_dtree
                    } else {
                        &mut self.pred_neg_dtree
                    };
                    same.insert_pred(*sym, args, slot, &mut self.scratch);
                }
                FoAtom::Eq(l, r) if lit.positive => {
                    if lookup {
                        if matches!(l, FoTerm::Var(_)) || matches!(r, FoTerm::Var(_)) {
                            self.partners.extend_from_slice(&self.all_neg_eq);
                        } else {
                            self.neg_eq_res_dtree.retrieve_unifiable_term(
                                l,
                                &mut self.scratch,
                                &mut self.partners,
                            );
                            if r != l {
                                self.neg_eq_res_dtree.retrieve_unifiable_term(
                                    r,
                                    &mut self.scratch,
                                    &mut self.partners,
                                );
                            }
                        }
                    }
                    if self.all_pos_eq.last() != Some(&slot) {
                        self.all_pos_eq.push(slot);
                    }
                    let eq_key = eq_index_key(l, r);
                    self.pos_eq_res_dtree
                        .insert_term(eq_key, slot, &mut self.scratch);
                    if eq_proxy == EqProxyMode::Rst {
                        if l.head_sym().is_some() {
                            self.pos_eq_dtree.insert_term(l, slot, &mut self.scratch);
                        }
                        if r != l && r.head_sym().is_some() {
                            self.pos_eq_dtree.insert_term(r, slot, &mut self.scratch);
                        }
                    } else if eq_proxy == EqProxyMode::Off {
                        let orientation = orient_eq(ordering, l, r, prec);
                        if orientation != Some(false) && l.head_sym().is_some() {
                            self.pos_eq_dtree.insert_term(l, slot, &mut self.scratch);
                        }
                        if orientation != Some(true) && r.head_sym().is_some() {
                            self.pos_eq_dtree.insert_term(r, slot, &mut self.scratch);
                        }
                    }
                }
                FoAtom::Eq(l, r) => {
                    if lookup {
                        if matches!(l, FoTerm::Var(_)) || matches!(r, FoTerm::Var(_)) {
                            self.partners.extend_from_slice(&self.all_pos_eq);
                        } else {
                            self.pos_eq_res_dtree.retrieve_unifiable_term(
                                l,
                                &mut self.scratch,
                                &mut self.partners,
                            );
                            if r != l {
                                self.pos_eq_res_dtree.retrieve_unifiable_term(
                                    r,
                                    &mut self.scratch,
                                    &mut self.partners,
                                );
                            }
                        }
                    }
                    if self.all_neg_eq.last() != Some(&slot) {
                        self.all_neg_eq.push(slot);
                    }
                    let eq_key = eq_index_key(l, r);
                    self.neg_eq_res_dtree
                        .insert_term(eq_key, slot, &mut self.scratch);
                }
            }
        }
        // Skip subterm DTree indexing completely on pure non-equality problems (zero wasted work!).
        if has_eq {
            for (i, lit) in lits.iter().enumerate() {
                let is_sel = eq_proxy == EqProxyMode::Off && selected.contains(&i);
                index_lit_subterms_dual(
                    lit,
                    is_sel,
                    &mut self.subterm_dtree,
                    &mut self.demod_subterm_dtree,
                    slot,
                    &mut self.scratch,
                );
                if eq_proxy == EqProxyMode::Rst && !lit.positive && selected.contains(&i) {
                    if let FoAtom::Eq(l, r) = &lit.atom {
                        if l.head_sym().is_some() {
                            self.subterm_dtree.insert_term(l, slot, &mut self.scratch);
                        }
                        if r != l && r.head_sym().is_some() {
                            self.subterm_dtree.insert_term(r, slot, &mut self.scratch);
                        }
                    }
                }
            }
        }
        if lookup {
            // Include self-resolution exactly once, even for repeated heads.
            self.partners.push(slot);
            self.raw_partners = self.partners.len();
            self.partners.sort_unstable();
            self.partners.dedup();
        } else {
            self.raw_partners = 0;
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_slots(
        &mut self,
        direction: Direction,
        lits: &[FoLit],
        selected: &[usize],
        ordering: OrderingKind,
        prec: &SymPrecedence,
        has_eq: bool,
        eq_proxy: EqProxyMode,
    ) {
        self.candidates.clear();
        self.raw_candidates = 0;
        if !has_eq || eq_proxy == EqProxyMode::R {
            return;
        }
        match direction {
            Direction::FromGiven => {
                if self.subterm_dtree.is_empty() {
                    return;
                }
                for &i in selected {
                    let lit = &lits[i];
                    if !lit.positive {
                        continue;
                    }
                    if let FoAtom::Eq(l, r) = &lit.atom {
                        if eq_proxy == EqProxyMode::Rst {
                            if l.head_sym().is_some() {
                                self.subterm_dtree.retrieve_unifiable_term(
                                    l,
                                    &mut self.scratch,
                                    &mut self.candidates,
                                );
                            }
                            if r != l && r.head_sym().is_some() {
                                self.subterm_dtree.retrieve_unifiable_term(
                                    r,
                                    &mut self.scratch,
                                    &mut self.candidates,
                                );
                            }
                        } else {
                            let orientation = orient_eq(ordering, l, r, prec);
                            if orientation != Some(false) && l.head_sym().is_some() {
                                self.subterm_dtree.retrieve_unifiable_term(
                                    l,
                                    &mut self.scratch,
                                    &mut self.candidates,
                                );
                            }
                            if orientation != Some(true) && r.head_sym().is_some() {
                                self.subterm_dtree.retrieve_unifiable_term(
                                    r,
                                    &mut self.scratch,
                                    &mut self.candidates,
                                );
                            }
                        }
                    }
                }
            }
            Direction::IntoGiven => {
                if self.pos_eq_dtree.is_empty() {
                    return;
                }
                let pos_eq_dtree = &self.pos_eq_dtree;
                let scratch = &mut self.scratch;
                let candidates = &mut self.candidates;
                for &i in selected {
                    if eq_proxy == EqProxyMode::Rst {
                        if !lits[i].positive {
                            if let FoAtom::Eq(l, r) = &lits[i].atom {
                                if l.head_sym().is_some() {
                                    pos_eq_dtree.retrieve_unifiable_term(l, scratch, candidates);
                                }
                                if r != l && r.head_sym().is_some() {
                                    pos_eq_dtree.retrieve_unifiable_term(r, scratch, candidates);
                                }
                            }
                        }
                        continue;
                    }
                    match &lits[i].atom {
                        FoAtom::Pred(_, args) => {
                            for a in args {
                                visit_nonvar_subterms(a, &mut |sub| {
                                    pos_eq_dtree.retrieve_unifiable_term(sub, scratch, candidates);
                                });
                            }
                        }
                        FoAtom::Eq(l, r) => {
                            visit_nonvar_subterms(l, &mut |sub| {
                                pos_eq_dtree.retrieve_unifiable_term(sub, scratch, candidates);
                            });
                            visit_nonvar_subterms(r, &mut |sub| {
                                pos_eq_dtree.retrieve_unifiable_term(sub, scratch, candidates);
                            });
                        }
                    }
                }
            }
        }
        self.raw_candidates = self.candidates.len();
        self.candidates.sort_unstable();
        self.candidates.dedup();
    }
}
