//! Bachmair–Ganzinger Ordered Chaining for transitive & mixed order relations
//! (`<=`, `<`, `⊆`, `r1_tarski`, etc.) inside superposition saturation.
//!
//! Recognizes pure (`¬R(X, Y) ∨ ¬R(Y, Z) ∨ R(X, Z)`) and mixed order transitivity
//! axioms (`¬S(X, Y) ∨ ¬R(Y, Z) ∨ S(X, Z)` / `¬R(X, Y) ∨ ¬S(Y, Z) ∨ S(X, Z)`),
//! indexes selected `±R(s, t)` literals in bounded-prefix discrimination trees, and
//! emits every Positive, Left-Negative, and Right-Negative chaining inference as two
//! ordinary `StepOrigin::Resolution` steps through the input transitivity clause
//! (0-TCB, zero new proof rules, automatically AVATAR-safe).

use std::collections::HashSet;

use super::super::super::calculus::{compact_vars_in_place, ClauseArena, FoClause, StepOrigin};
use super::super::super::ordering::{compare_terms, OrderingKind, SymPrecedence, TermCmp};
use super::super::super::term::{
    term_sort, ClauseId, FoAtom, FoLit, FoTerm, FoolSyms, HoMeta, SymId, VarId, VAR_ID_MASK,
};
use super::super::super::unify::unify;
use super::super::dtree::{Cell, DTree};
use super::{ActiveEntry, Stop, MAX_DERIVED_PER_GIVEN};

const MAX_TRANS_AXIOMS: usize = 16;
const MAX_CHAIN_DERIVED_PER_GIVEN: usize = 24;
const MAX_CHAIN_COMBINED_LITS: usize = 10;
const MAX_CHAIN_PARTNERS_PER_QUERY: usize = 64;

#[derive(Clone, Debug)]
pub(in crate::engines::superposition) struct TransAxiom {
    pub cid: ClauseId,
    /// Index of `¬R1(X, Y)` in `cid`.
    pub neg1_idx: usize,
    /// Index of `¬R2(Y, Z)` in `cid`.
    pub neg2_idx: usize,
    /// Index of `+R3(X, Z)` in `cid`.
    pub pos_idx: usize,
    pub r1: SymId,
    pub r2: SymId,
    pub r3: SymId,
    pub sort: u16,
}

/// Detect pure (`R;R ⊆ R`) or mixed strict/non-strict (`S;R ⊆ S` / `R;S ⊆ S`)
/// binary transitivity clauses `¬R1(X, Y) ∨ ¬R2(Y, Z) ∨ R3(X, Z)` among age-0 inputs.
pub(in crate::engines::superposition) fn detect_trans_axiom(
    cid: ClauseId,
    cl: &FoClause,
    sym_sorts: &[u16],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
) -> Option<TransAxiom> {
    if cl.age != 0 || cl.lits.len() != 3 {
        return None;
    }
    let mut pos: Option<(usize, SymId, VarId, VarId)> = None;
    let mut negs: [(usize, SymId, VarId, VarId); 2] =
        [(0, SymId(0), VarId(0), VarId(0)); 2];
    let mut neg_cnt = 0usize;
    for (idx, lit) in cl.lits.iter().enumerate() {
        let FoAtom::Pred(sym, args) = &lit.atom else {
            return None;
        };
        if args.len() != 2
            || ho.ho_app_by_sym.contains_key(sym)
            || fool.is_some_and(|fs| *sym == fs.prop_true)
        {
            return None;
        }
        let (FoTerm::Var(a), FoTerm::Var(b)) = (&args[0], &args[1]) else {
            return None;
        };
        if a == b {
            return None;
        }
        if !sym_sorts.is_empty() && a.sort() != b.sort() {
            return None;
        }
        if lit.positive {
            if pos.is_some() {
                return None;
            }
            pos = Some((idx, *sym, *a, *b));
        } else {
            if neg_cnt >= 2 {
                return None;
            }
            negs[neg_cnt] = (idx, *sym, *a, *b);
            neg_cnt += 1;
        }
    }
    if neg_cnt != 2 {
        return None;
    }
    let (pos_idx, r3, x, z) = pos?;
    let (na, ra, a0, a1) = negs[0];
    let (nb, rb, b0, b1) = negs[1];
    let (neg1_idx, r1, neg2_idx, r2, y) = if a0 == x && b1 == z && a1 == b0 && a1 != x && a1 != z {
        (na, ra, nb, rb, a1)
    } else if b0 == x && a1 == z && b1 == a0 && b1 != x && b1 != z {
        (nb, rb, na, ra, b1)
    } else {
        return None;
    };
    if !sym_sorts.is_empty() && (x.sort() != y.sort() || y.sort() != z.sort()) {
        return None;
    }
    // Accept pure transitivity (`R;R ⊆ R`) and mixed order transitivity (`S;R ⊆ S` or `R;S ⊆ S`),
    // avoiding quarantining arbitrary 3-relation composition axioms `¬f ∨ ¬g ∨ h`.
    let is_order_trans = (r1 == r2 && r2 == r3) || (r1 != r2 && (r3 == r1 || r3 == r2));
    if !is_order_trans {
        return None;
    }
    Some(TransAxiom {
        cid,
        neg1_idx,
        neg2_idx,
        pos_idx,
        r1,
        r2,
        r3,
        sort: x.sort(),
    })
}

/// Emit a single binary resolution step `(c1[lit1], c2[lit2])` using the exact
/// `binary_resolve_inferences` literal ordering & variable-compaction convention so
/// `reconstruct_clausal` replays it 0-TCB via `StepOrigin::Resolution`.
fn emit_binary_res_step(
    c1_id: ClauseId,
    lit1: usize,
    c2_id: ClauseId,
    lit2: usize,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    age: u32,
) -> Option<ClauseId> {
    let (new_lits, origin, dist) = {
        let c1 = arena.get(c1_id);
        let c2 = arena.get(c2_id);
        let offset = c1.max_var();
        if offset.saturating_add(c2.max_var()) > VAR_ID_MASK {
            return None;
        }
        let l1 = c1.lits.get(lit1)?;
        let l2_raw = c2.lits.get(lit2)?;
        if l1.positive == l2_raw.positive {
            return None;
        }
        let (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) = (&l1.atom, &l2_raw.atom) else {
            return None;
        };
        if p1 != p2 || a1.len() != a2.len() {
            return None;
        }
        let l2_r = l2_raw.rename(offset);
        let FoAtom::Pred(_, a2_r) = &l2_r.atom else {
            return None;
        };
        let mut mgu = super::super::super::term::FoSubst::new();
        for (t1, t2) in a1.iter().zip(a2_r.iter()) {
            let t1_s = mgu.apply_term(t1);
            let t2_s = mgu.apply_term(t2);
            let step = unify(&t1_s, &t2_s, sym_sorts)?;
            for (_, v) in &mut mgu.bindings {
                *v = step.apply_term(v);
            }
            for (k, v) in step.bindings {
                mgu.bind(k, v);
            }
        }
        let mut new_lits = Vec::with_capacity(c1.lits.len() + c2.lits.len() - 2);
        for (k, l) in c1.lits.iter().enumerate() {
            if k != lit1 {
                new_lits.push(mgu.apply_lit(l));
            }
        }
        for (k, l) in c2.lits.iter().enumerate() {
            if k != lit2 {
                new_lits.push(mgu.apply_lit(&l.rename(offset)));
            }
        }
        compact_vars_in_place(&mut new_lits, &mut mgu);
        let dist = c1.deriv_dist.min(c2.deriv_dist);
        (
            new_lits,
            StepOrigin::Resolution {
                c1: c1_id,
                lit1,
                c2: c2_id,
                lit2,
                c2_offset: offset,
                eq_flipped: false,
                mgu,
            },
            dist,
        )
    };
    Some(arena.alloc(new_lits, origin, age, dist))
}

#[derive(Default)]
pub(in crate::engines::superposition) struct ChainingIndex {
    axioms: Vec<TransAxiom>,
    rels: HashSet<SymId>,
    /// Selected `+R(s, t)` indexed by `(R, t)` (right endpoint).
    pos_right: DTree<(usize, usize)>,
    /// Selected `+R(s, t)` indexed by `(R, s)` (left endpoint).
    pos_left: DTree<(usize, usize)>,
    /// Selected `¬R(s, u)` indexed by `(R, s)` (left endpoint).
    neg_left: DTree<(usize, usize)>,
    /// Selected `¬R(s, u)` indexed by `(R, u)` (right endpoint).
    neg_right: DTree<(usize, usize)>,
    scratch: Vec<Cell>,
    hits: Vec<(usize, usize)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::engines::superposition) enum RegisterAxiom {
    Registered,
    Duplicate,
    Full,
}

impl ChainingIndex {
    #[inline]
    pub(in crate::engines::superposition) fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }

    pub(in crate::engines::superposition) fn register_axiom(
        &mut self,
        ax: TransAxiom,
    ) -> RegisterAxiom {
        if self
            .axioms
            .iter()
            .any(|a| a.r1 == ax.r1 && a.r2 == ax.r2 && a.r3 == ax.r3 && a.sort == ax.sort)
        {
            return RegisterAxiom::Duplicate;
        }
        if self.axioms.len() >= MAX_TRANS_AXIOMS {
            return RegisterAxiom::Full;
        }
        self.rels.insert(ax.r1);
        self.rels.insert(ax.r2);
        self.rels.insert(ax.r3);
        self.axioms.push(ax);
        RegisterAxiom::Registered
    }

    pub(in crate::engines::superposition) fn compact(&mut self, alive: &[bool]) {
        if self.axioms.is_empty() {
            return;
        }
        self.pos_right.compact(|&(slot, _)| alive[slot]);
        self.pos_left.compact(|&(slot, _)| alive[slot]);
        self.neg_left.compact(|&(slot, _)| alive[slot]);
        self.neg_right.compact(|&(slot, _)| alive[slot]);
    }

    pub(in crate::engines::superposition) fn index_clause(
        &mut self,
        slot: usize,
        lits: &[FoLit],
        selected: &[usize],
    ) {
        if self.axioms.is_empty() {
            return;
        }
        for &li in selected {
            let lit = &lits[li];
            let FoAtom::Pred(sym, args) = &lit.atom else {
                continue;
            };
            if args.len() != 2 || !self.rels.contains(sym) {
                continue;
            }
            if lit.positive {
                self.pos_left
                    .insert_pred(*sym, std::slice::from_ref(&args[0]), (slot, li), &mut self.scratch);
                self.pos_right
                    .insert_pred(*sym, std::slice::from_ref(&args[1]), (slot, li), &mut self.scratch);
            } else {
                self.neg_left
                    .insert_pred(*sym, std::slice::from_ref(&args[0]), (slot, li), &mut self.scratch);
                self.neg_right
                    .insert_pred(*sym, std::slice::from_ref(&args[1]), (slot, li), &mut self.scratch);
            }
        }
    }

    fn take_recent_partners(
        &mut self,
        charge: &mut impl FnMut(usize) -> bool,
        buf: &mut [(usize, usize); MAX_CHAIN_PARTNERS_PER_QUERY],
    ) -> Result<usize, Stop> {
        let raw_work = self.hits.len() / 256;
        if raw_work > 0 && !charge(raw_work) {
            return Err(Stop::Work);
        }
        self.hits.sort_unstable();
        self.hits.dedup();
        let mut n = 0usize;
        for &pair in self.hits.iter().rev().take(MAX_CHAIN_PARTNERS_PER_QUERY) {
            buf[n] = pair;
            n += 1;
        }
        Ok(n)
    }

    /// Perform Bachmair–Ganzinger Positive, Left-Negative, and Right-Negative Ordered
    /// Chaining between the newly activated `given_slot` and all active clauses.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn derive_for_given(
        &mut self,
        given_id: ClauseId,
        given_slot: usize,
        active: &[ActiveEntry],
        alive: &[bool],
        ordering: OrderingKind,
        prec: &SymPrecedence,
        sym_sorts: &[u16],
        age: u32,
        max_arena: usize,
        arena: &mut ClauseArena,
        valid: &impl Fn(ClauseId) -> bool,
        charge: &mut impl FnMut(usize) -> bool,
        out: &mut Vec<ClauseId>,
    ) -> Result<(), Stop> {
        if self.axioms.is_empty() {
            return Ok(());
        }
        let given_lits = &arena.get(given_id).lits;
        let given_sel = &active[given_slot].selected;
        // Fast O(|sel|) skip if `given` has no selected literal over any tracked relation.
        let mut sel_rel_lits: Vec<(usize, bool, SymId, FoTerm, FoTerm)> = Vec::new();
        for &li in given_sel {
            let lit = &given_lits[li];
            if let FoAtom::Pred(sym, args) = &lit.atom {
                if args.len() == 2 && self.rels.contains(sym) {
                    sel_rel_lits.push((li, lit.positive, *sym, args[0].clone(), args[1].clone()));
                }
            }
        }
        if sel_rel_lits.is_empty() {
            return Ok(());
        }
        // Always index `given` BEFORE checking `out.len() >= MAX_DERIVED_PER_GIVEN` so a
        // newly activated clause never enters `active` missing from `ChainingIndex`.
        self.index_clause(given_slot, given_lits, given_sel);
        if out.len() >= MAX_DERIVED_PER_GIVEN {
            return Ok(());
        }

        let mut added = 0usize;
        let mut checks = 0usize;
        let mut partners = [(0usize, 0usize); MAX_CHAIN_PARTNERS_PER_QUERY];

        for (gi, g_pos, g_sym, g_lhs, g_rhs) in sel_rel_lits {
            if added >= MAX_CHAIN_DERIVED_PER_GIVEN || out.len() >= MAX_DERIVED_PER_GIVEN {
                break;
            }
            let g_sort = if sym_sorts.is_empty() {
                0
            } else {
                term_sort(&g_lhs, sym_sorts)
            };
            let n_axioms = self.axioms.len();
            for ax_i in 0..n_axioms {
                if added >= MAX_CHAIN_DERIVED_PER_GIVEN || out.len() >= MAX_DERIVED_PER_GIVEN {
                    break;
                }
                let ax = self.axioms[ax_i].clone();
                if !sym_sorts.is_empty() && ax.sort != g_sort {
                    continue;
                }

                if g_pos {
                    // 1. Positive Chaining (given as LEFT premise `+R1(s, t)`): find `+R2(t', u)`.
                    if g_sym == ax.r1 {
                        self.hits.clear();
                        self.pos_left.retrieve_unifiable_pred(
                            ax.r2,
                            std::slice::from_ref(&g_rhs),
                            &mut self.scratch,
                            &mut self.hits,
                        );
                        let n_p = self.take_recent_partners(charge, &mut partners)?;
                        for &(pslot, plit) in &partners[..n_p] {
                            if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                                || out.len() >= MAX_DERIVED_PER_GIVEN
                            {
                                break;
                            }
                            if !alive.get(pslot).copied().unwrap_or(false) {
                                continue;
                            }
                            let pcid = active[pslot].cid;
                            if !valid(pcid) {
                                continue;
                            }
                            checks += 1;
                            if checks.is_multiple_of(4) && !charge(1) {
                                return Err(Stop::Work);
                            }
                            if try_positive_chain(
                                &ax,
                                given_id,
                                gi,
                                pcid,
                                plit,
                                ordering,
                                prec,
                                sym_sorts,
                                age,
                                max_arena,
                                arena,
                                charge,
                                out,
                            )? {
                                added += 1;
                            }
                        }
                    }

                    // 2. Positive Chaining (given as RIGHT premise `+R2(t', u)`): find `+R1(s, t)`.
                    if g_sym == ax.r2 {
                        self.hits.clear();
                        self.pos_right.retrieve_unifiable_pred(
                            ax.r1,
                            std::slice::from_ref(&g_lhs),
                            &mut self.scratch,
                            &mut self.hits,
                        );
                        let n_p = self.take_recent_partners(charge, &mut partners)?;
                        for &(pslot, plit) in &partners[..n_p] {
                            if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                                || out.len() >= MAX_DERIVED_PER_GIVEN
                            {
                                break;
                            }
                            if pslot == given_slot || !alive.get(pslot).copied().unwrap_or(false) {
                                continue;
                            }
                            let pcid = active[pslot].cid;
                            if !valid(pcid) {
                                continue;
                            }
                            checks += 1;
                            if checks.is_multiple_of(4) && !charge(1) {
                                return Err(Stop::Work);
                            }
                            if try_positive_chain(
                                &ax,
                                pcid,
                                plit,
                                given_id,
                                gi,
                                ordering,
                                prec,
                                sym_sorts,
                                age,
                                max_arena,
                                arena,
                                charge,
                                out,
                            )? {
                                added += 1;
                            }
                        }
                    }

                    // 3. Left-Negative Chaining (given as `+R1(s', t)`): find `¬R3(s, u)`.
                    if g_sym == ax.r1 {
                        self.hits.clear();
                        self.neg_left.retrieve_unifiable_pred(
                            ax.r3,
                            std::slice::from_ref(&g_lhs),
                            &mut self.scratch,
                            &mut self.hits,
                        );
                        let n_p = self.take_recent_partners(charge, &mut partners)?;
                        for &(nslot, nlit) in &partners[..n_p] {
                            if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                                || out.len() >= MAX_DERIVED_PER_GIVEN
                            {
                                break;
                            }
                            if nslot == given_slot || !alive.get(nslot).copied().unwrap_or(false) {
                                continue;
                            }
                            let ncid = active[nslot].cid;
                            if !valid(ncid) {
                                continue;
                            }
                            checks += 1;
                            if checks.is_multiple_of(4) && !charge(1) {
                                return Err(Stop::Work);
                            }
                            if try_left_negative_chain(
                                &ax,
                                ncid,
                                nlit,
                                given_id,
                                gi,
                                ordering,
                                prec,
                                sym_sorts,
                                age,
                                max_arena,
                                arena,
                                charge,
                                out,
                            )? {
                                added += 1;
                            }
                        }
                    }

                    // 4. Right-Negative Chaining (given as `+R2(t, u')`): find `¬R3(s, u)`.
                    if g_sym == ax.r2 {
                        self.hits.clear();
                        self.neg_right.retrieve_unifiable_pred(
                            ax.r3,
                            std::slice::from_ref(&g_rhs),
                            &mut self.scratch,
                            &mut self.hits,
                        );
                        let n_p = self.take_recent_partners(charge, &mut partners)?;
                        for &(nslot, nlit) in &partners[..n_p] {
                            if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                                || out.len() >= MAX_DERIVED_PER_GIVEN
                            {
                                break;
                            }
                            if nslot == given_slot || !alive.get(nslot).copied().unwrap_or(false) {
                                continue;
                            }
                            let ncid = active[nslot].cid;
                            if !valid(ncid) {
                                continue;
                            }
                            checks += 1;
                            if checks.is_multiple_of(4) && !charge(1) {
                                return Err(Stop::Work);
                            }
                            if try_right_negative_chain(
                                &ax,
                                ncid,
                                nlit,
                                given_id,
                                gi,
                                ordering,
                                prec,
                                sym_sorts,
                                age,
                                max_arena,
                                arena,
                                charge,
                                out,
                            )? {
                                added += 1;
                            }
                        }
                    }
                } else if g_sym == ax.r3 {
                    // 5. Left-Negative Chaining (given as `¬R3(s, u)`): find `+R1(s', t)`.
                    self.hits.clear();
                    self.pos_left.retrieve_unifiable_pred(
                        ax.r1,
                        std::slice::from_ref(&g_lhs),
                        &mut self.scratch,
                        &mut self.hits,
                    );
                    let n_p = self.take_recent_partners(charge, &mut partners)?;
                    for &(pslot, plit) in &partners[..n_p] {
                        if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                            || out.len() >= MAX_DERIVED_PER_GIVEN
                        {
                            break;
                        }
                        if !alive.get(pslot).copied().unwrap_or(false) {
                            continue;
                        }
                        let pcid = active[pslot].cid;
                        if !valid(pcid) {
                            continue;
                        }
                        checks += 1;
                        if checks.is_multiple_of(4) && !charge(1) {
                            return Err(Stop::Work);
                        }
                        if try_left_negative_chain(
                            &ax,
                            given_id,
                            gi,
                            pcid,
                            plit,
                            ordering,
                            prec,
                            sym_sorts,
                            age,
                            max_arena,
                            arena,
                            charge,
                            out,
                        )? {
                            added += 1;
                        }
                    }

                    // 6. Right-Negative Chaining (given as `¬R3(s, u)`): find `+R2(t, u')`.
                    self.hits.clear();
                    self.pos_right.retrieve_unifiable_pred(
                        ax.r2,
                        std::slice::from_ref(&g_rhs),
                        &mut self.scratch,
                        &mut self.hits,
                    );
                    let n_p = self.take_recent_partners(charge, &mut partners)?;
                    for &(pslot, plit) in &partners[..n_p] {
                        if added >= MAX_CHAIN_DERIVED_PER_GIVEN
                            || out.len() >= MAX_DERIVED_PER_GIVEN
                        {
                            break;
                        }
                        if !alive.get(pslot).copied().unwrap_or(false) {
                            continue;
                        }
                        let pcid = active[pslot].cid;
                        if !valid(pcid) {
                            continue;
                        }
                        checks += 1;
                        if checks.is_multiple_of(4) && !charge(1) {
                            return Err(Stop::Work);
                        }
                        if try_right_negative_chain(
                            &ax,
                            given_id,
                            gi,
                            pcid,
                            plit,
                            ordering,
                            prec,
                            sym_sorts,
                            age,
                            max_arena,
                            arena,
                            charge,
                            out,
                        )? {
                            added += 1;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Positive Ordered Chaining: `R1(s, t) ∨ C` + `R2(t', u) ∨ D` => `(R3(s, u) ∨ C ∨ D)σ`
/// when `sσ ⊁ tσ` and `uσ ⊁ tσ` (at least one of `t, t'` non-variable).
#[allow(clippy::too_many_arguments)]
fn try_positive_chain(
    ax: &TransAxiom,
    c1_id: ClauseId,
    lit1: usize,
    c2_id: ClauseId,
    lit2: usize,
    ordering: OrderingKind,
    prec: &SymPrecedence,
    sym_sorts: &[u16],
    age: u32,
    max_arena: usize,
    arena: &mut ClauseArena,
    charge: &mut impl FnMut(usize) -> bool,
    out: &mut Vec<ClauseId>,
) -> Result<bool, Stop> {
    let c1_len = {
        let c1 = arena.get(c1_id);
        let c2 = arena.get(c2_id);
        if c1.lits.len() + c2.lits.len() > MAX_CHAIN_COMBINED_LITS {
            return Ok(false);
        }
        let (Some(l1), Some(l2)) = (c1.lits.get(lit1), c2.lits.get(lit2)) else {
            return Ok(false);
        };
        if !l1.positive || !l2.positive {
            return Ok(false);
        }
        let (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) = (&l1.atom, &l2.atom) else {
            return Ok(false);
        };
        if *p1 != ax.r1 || *p2 != ax.r2 || a1.len() != 2 || a2.len() != 2 {
            return Ok(false);
        }
        let (s, t) = (&a1[0], &a1[1]);
        let (tp_raw, u_raw) = (&a2[0], &a2[1]);
        if matches!(t, FoTerm::Var(_)) && matches!(tp_raw, FoTerm::Var(_)) {
            return Ok(false);
        }
        let off = c1.max_var();
        if off.saturating_add(c2.max_var()).saturating_add(3) > VAR_ID_MASK {
            return Ok(false);
        }
        let tp = tp_raw.rename(off);
        let Some(sigma) = unify(t, &tp, sym_sorts) else {
            return Ok(false);
        };
        let s_sig = sigma.apply_term(s);
        let t_sig = sigma.apply_term(t);
        let u_sig = sigma.apply_term(&u_raw.rename(off));
        if (ax.r1 == ax.r3 && t_sig == u_sig) || (ax.r2 == ax.r3 && s_sig == t_sig) {
            return Ok(false);
        }
        if compare_terms(ordering, &s_sig, &t_sig, prec) == TermCmp::Greater
            || compare_terms(ordering, &u_sig, &t_sig, prec) == TermCmp::Greater
        {
            return Ok(false);
        }
        c1.lits.len()
    };
    if arena.len().saturating_add(2) > max_arena {
        return Err(Stop::Arena);
    }
    if !charge(1) {
        return Err(Stop::Work);
    }
    let mark = arena.len();
    let Some(mid) = emit_binary_res_step(c1_id, lit1, ax.cid, ax.neg1_idx, sym_sorts, arena, age)
    else {
        return Ok(false);
    };
    let mid_neg2_idx = (c1_len - 1)
        + if ax.neg2_idx < ax.neg1_idx {
            ax.neg2_idx
        } else {
            ax.neg2_idx - 1
        };
    debug_assert!(matches!(
        arena.get(mid).lits.get(mid_neg2_idx),
        Some(FoLit { positive: false, atom: FoAtom::Pred(r, _) }) if *r == ax.r2
    ));
    let Some(fin) = emit_binary_res_step(mid, mid_neg2_idx, c2_id, lit2, sym_sorts, arena, age)
    else {
        arena.truncate(mark);
        return Ok(false);
    };
    out.push(fin);
    Ok(true)
}

/// Left-Negative Ordered Chaining: `¬R3(s, u) ∨ C` + `+R1(s', t) ∨ D` => `(¬R2(t, u) ∨ C ∨ D)σ`
/// when `tσ ⊁ sσ` (and `tσ != sσ` when `R2 == R3`, at least one of `s, s'` non-variable).
#[allow(clippy::too_many_arguments)]
fn try_left_negative_chain(
    ax: &TransAxiom,
    c_neg: ClauseId,
    lit_neg: usize,
    c_pos: ClauseId,
    lit_pos: usize,
    ordering: OrderingKind,
    prec: &SymPrecedence,
    sym_sorts: &[u16],
    age: u32,
    max_arena: usize,
    arena: &mut ClauseArena,
    charge: &mut impl FnMut(usize) -> bool,
    out: &mut Vec<ClauseId>,
) -> Result<bool, Stop> {
    let neg_len = {
        let cn = arena.get(c_neg);
        let cp = arena.get(c_pos);
        if cn.lits.len() + cp.lits.len() > MAX_CHAIN_COMBINED_LITS {
            return Ok(false);
        }
        let (Some(ln), Some(lp)) = (cn.lits.get(lit_neg), cp.lits.get(lit_pos)) else {
            return Ok(false);
        };
        if ln.positive || !lp.positive {
            return Ok(false);
        }
        let (FoAtom::Pred(pn, an), FoAtom::Pred(pp, ap)) = (&ln.atom, &lp.atom) else {
            return Ok(false);
        };
        if *pn != ax.r3 || *pp != ax.r1 || an.len() != 2 || ap.len() != 2 {
            return Ok(false);
        }
        let s = &an[0];
        let (sp_raw, t_raw) = (&ap[0], &ap[1]);
        if matches!(s, FoTerm::Var(_)) && matches!(sp_raw, FoTerm::Var(_)) {
            return Ok(false);
        }
        let off = cn.max_var();
        if off.saturating_add(cp.max_var()).saturating_add(3) > VAR_ID_MASK {
            return Ok(false);
        }
        let sp = sp_raw.rename(off);
        let Some(sigma) = unify(s, &sp, sym_sorts) else {
            return Ok(false);
        };
        let s_sig = sigma.apply_term(s);
        let t_sig = sigma.apply_term(&t_raw.rename(off));
        if (ax.r2 == ax.r3 && s_sig == t_sig)
            || compare_terms(ordering, &t_sig, &s_sig, prec) == TermCmp::Greater
        {
            return Ok(false);
        }
        cn.lits.len()
    };
    if arena.len().saturating_add(2) > max_arena {
        return Err(Stop::Arena);
    }
    if !charge(1) {
        return Err(Stop::Work);
    }
    let mark = arena.len();
    let Some(mid) = emit_binary_res_step(c_neg, lit_neg, ax.cid, ax.pos_idx, sym_sorts, arena, age)
    else {
        return Ok(false);
    };
    let mid_neg1_idx = (neg_len - 1)
        + if ax.neg1_idx < ax.pos_idx {
            ax.neg1_idx
        } else {
            ax.neg1_idx - 1
        };
    debug_assert!(matches!(
        arena.get(mid).lits.get(mid_neg1_idx),
        Some(FoLit { positive: false, atom: FoAtom::Pred(r, _) }) if *r == ax.r1
    ));
    let Some(fin) = emit_binary_res_step(mid, mid_neg1_idx, c_pos, lit_pos, sym_sorts, arena, age)
    else {
        arena.truncate(mark);
        return Ok(false);
    };
    out.push(fin);
    Ok(true)
}

/// Right-Negative Ordered Chaining: `¬R3(s, u) ∨ C` + `+R2(t, u') ∨ D` => `(¬R1(s, t) ∨ C ∨ D)σ`
/// when `tσ ⊁ uσ` (and `tσ != uσ` when `R1 == R3`, at least one of `u, u'` non-variable).
#[allow(clippy::too_many_arguments)]
fn try_right_negative_chain(
    ax: &TransAxiom,
    c_neg: ClauseId,
    lit_neg: usize,
    c_pos: ClauseId,
    lit_pos: usize,
    ordering: OrderingKind,
    prec: &SymPrecedence,
    sym_sorts: &[u16],
    age: u32,
    max_arena: usize,
    arena: &mut ClauseArena,
    charge: &mut impl FnMut(usize) -> bool,
    out: &mut Vec<ClauseId>,
) -> Result<bool, Stop> {
    let neg_len = {
        let cn = arena.get(c_neg);
        let cp = arena.get(c_pos);
        if cn.lits.len() + cp.lits.len() > MAX_CHAIN_COMBINED_LITS {
            return Ok(false);
        }
        let (Some(ln), Some(lp)) = (cn.lits.get(lit_neg), cp.lits.get(lit_pos)) else {
            return Ok(false);
        };
        if ln.positive || !lp.positive {
            return Ok(false);
        }
        let (FoAtom::Pred(pn, an), FoAtom::Pred(pp, ap)) = (&ln.atom, &lp.atom) else {
            return Ok(false);
        };
        if *pn != ax.r3 || *pp != ax.r2 || an.len() != 2 || ap.len() != 2 {
            return Ok(false);
        }
        let u = &an[1];
        let (t_raw, up_raw) = (&ap[0], &ap[1]);
        if matches!(u, FoTerm::Var(_)) && matches!(up_raw, FoTerm::Var(_)) {
            return Ok(false);
        }
        let off = cn.max_var();
        if off.saturating_add(cp.max_var()).saturating_add(3) > VAR_ID_MASK {
            return Ok(false);
        }
        let up = up_raw.rename(off);
        let Some(sigma) = unify(u, &up, sym_sorts) else {
            return Ok(false);
        };
        let u_sig = sigma.apply_term(u);
        let t_sig = sigma.apply_term(&t_raw.rename(off));
        if (ax.r1 == ax.r3 && t_sig == u_sig)
            || compare_terms(ordering, &t_sig, &u_sig, prec) == TermCmp::Greater
        {
            return Ok(false);
        }
        cn.lits.len()
    };
    if arena.len().saturating_add(2) > max_arena {
        return Err(Stop::Arena);
    }
    if !charge(1) {
        return Err(Stop::Work);
    }
    let mark = arena.len();
    let Some(mid) = emit_binary_res_step(c_neg, lit_neg, ax.cid, ax.pos_idx, sym_sorts, arena, age)
    else {
        return Ok(false);
    };
    let mid_neg2_idx = (neg_len - 1)
        + if ax.neg2_idx < ax.pos_idx {
            ax.neg2_idx
        } else {
            ax.neg2_idx - 1
        };
    debug_assert!(matches!(
        arena.get(mid).lits.get(mid_neg2_idx),
        Some(FoLit { positive: false, atom: FoAtom::Pred(r, _) }) if *r == ax.r2
    ));
    let Some(fin) = emit_binary_res_step(mid, mid_neg2_idx, c_pos, lit_pos, sym_sorts, arena, age)
    else {
        arena.truncate(mark);
        return Ok(false);
    };
    out.push(fin);
    Ok(true)
}
