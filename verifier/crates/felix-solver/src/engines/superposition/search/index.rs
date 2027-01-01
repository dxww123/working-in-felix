//! Clause signatures, live-clause deduplication and lookup of inference partners.

use super::super::calculus::ClauseArena;
use super::super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymId};
use std::collections::HashMap;

/// Canonical deduplication signature for a clause (sorted canonical literals).
pub(super) fn clause_signature(lits: &[FoLit]) -> Vec<FoLit> {
    let mut sig: Vec<FoLit> = lits.iter().map(FoLit::canonical_key).collect();
    sig.sort();
    sig
}

#[inline]
fn hash_lit_canon(lit: &FoLit) -> u64 {
    let ah = match &lit.atom {
        FoAtom::Pred(p, args) => {
            (p.0 as u64)
                .wrapping_add(17)
                .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                ^ args.cached_hash()
        }
        FoAtom::Eq(l, r) => {
            let hl = l.fast_hash();
            let hr = r.fast_hash();
            // Symmetric in `(l, r)` so `l = r` and `r = l` hash identically!
            hl.wrapping_add(hr) ^ (hl ^ hr).rotate_left(23) ^ 0xD6E8_FEB8_6659_FD93
        }
    };
    if lit.positive {
        ah ^ 0xA076_1D64_78BD_642F
    } else {
        ah ^ 0xE703_7ED1_A0B4_28DB
    }
}

#[inline]
pub(in crate::engines::superposition) fn clause_hash_fast(lits: &[FoLit]) -> u64 {
    let mut sum = 0u64;
    let mut xor = 0u64;
    for l in lits {
        let h = hash_lit_canon(l);
        sum = sum.wrapping_add(h);
        xor ^= h.rotate_left(17);
    }
    sum ^ xor.rotate_left(7) ^ ((lits.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
}

#[inline]
fn lit_equiv_mod_eq(a: &FoLit, b: &FoLit) -> bool {
    if a.positive != b.positive {
        return false;
    }
    match (&a.atom, &b.atom) {
        (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) => p1 == p2 && a1 == a2,
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
            (l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)
        }
        _ => false,
    }
}

pub(in crate::engines::superposition) fn clause_lits_equiv(a: &[FoLit], b: &[FoLit]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    match n {
        0 => true,
        1 => lit_equiv_mod_eq(&a[0], &b[0]),
        2 => {
            (lit_equiv_mod_eq(&a[0], &b[0]) && lit_equiv_mod_eq(&a[1], &b[1]))
                || (lit_equiv_mod_eq(&a[0], &b[1]) && lit_equiv_mod_eq(&a[1], &b[0]))
        }
        3..=24 => {
            let mut used = [false; 24];
            for la in a {
                let mut matched = false;
                for (j, lb) in b.iter().enumerate() {
                    if !used[j] && lit_equiv_mod_eq(la, lb) {
                        used[j] = true;
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    return false;
                }
            }
            true
        }
        _ => clause_signature(a) == clause_signature(b),
    }
}

/// Zero-clone deduplication table keyed by order-independent 64-bit literal hash,
/// comparing directly against `&arena.get(cid).lits` with zero `Vec<FoLit>` clones!
#[derive(Default)]
pub(in crate::engines::superposition) struct SeenTable {
    buckets: HashMap<u64, Bucket>,
}

// Distinct live clauses almost always have distinct hashes. Only allocate
// a list once an actual collision survives the full equivalence check.
enum Bucket {
    One(ClauseId),
    Many(Vec<ClauseId>),
}

impl Bucket {
    fn ids(&self) -> &[ClauseId] {
        match self {
            Self::One(id) => std::slice::from_ref(id),
            Self::Many(ids) => ids,
        }
    }
}

impl SeenTable {
    pub(in crate::engines::superposition) fn insert(
        &mut self,
        cid: ClauseId,
        arena: &ClauseArena,
    ) -> bool {
        let lits = &arena.get(cid).lits;
        let h = clause_hash_fast(lits);
        let bucket = match self.buckets.entry(h) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(Bucket::One(cid));
                return true;
            }
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
        };
        for &old_cid in bucket.ids() {
            if clause_lits_equiv(&arena.get(old_cid).lits, lits) {
                return false;
            }
        }
        match bucket {
            Bucket::One(id) => *bucket = Bucket::Many(vec![*id, cid]),
            Bucket::Many(ids) => ids.push(cid),
        }
        true
    }

    pub(in crate::engines::superposition) fn remove(&mut self, cid: ClauseId, arena: &ClauseArena) {
        let lits = &arena.get(cid).lits;
        let h = clause_hash_fast(lits);
        let Some(bucket) = self.buckets.get_mut(&h) else {
            return;
        };
        let Some(pos) = bucket
            .ids()
            .iter()
            .position(|&old| old == cid || clause_lits_equiv(&arena.get(old).lits, lits))
        else {
            return;
        };
        match bucket {
            Bucket::One(_) => {
                self.buckets.remove(&h);
            }
            Bucket::Many(ids) => {
                ids.swap_remove(pos);
                if ids.len() == 1 {
                    *bucket = Bucket::One(ids[0]);
                }
            }
        }
    }
}

#[inline]
pub(in crate::engines::superposition) fn lit_head_tag(lit: &FoLit) -> (bool, Option<SymId>) {
    match &lit.atom {
        FoAtom::Pred(p, _) => (lit.positive, Some(*p)),
        FoAtom::Eq(_, _) => (lit.positive, None),
    }
}

pub(super) fn collect_term_syms(term: &FoTerm, out: &mut Vec<SymId>) {
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if let FoTerm::App(f, args) = t {
            out.push(*f);
            for a in args {
                stack.push(a);
            }
        }
    }
}

pub(super) fn collect_clause_syms(lits: &[FoLit], out: &mut Vec<SymId>) {
    for l in lits {
        match &l.atom {
            FoAtom::Pred(p, args) => {
                out.push(*p);
                for a in args {
                    collect_term_syms(a, out);
                }
            }
            FoAtom::Eq(l, r) => {
                collect_term_syms(l, out);
                collect_term_syms(r, out);
            }
        }
    }
}

/// Active clause entry with cached selection, max_var, and subsumption bloom mask.
/// Liveness is stored in a parallel dense `Vec<bool>` (`alive`) for zero-conflict sharing.
pub(in crate::engines::superposition) struct ActiveEntry {
    pub(in crate::engines::superposition) cid: ClauseId,
    pub(in crate::engines::superposition) selected: Vec<usize>,
    pub(in crate::engines::superposition) max_var: u32,
    pub(in crate::engines::superposition) pos_cnt: u16,
    pub(in crate::engines::superposition) neg_cnt: u16,
    pub(in crate::engines::superposition) sym_mask: u64,
    pub(in crate::engines::superposition) lit_len: u16,
    pub(in crate::engines::superposition) max_lit_weight: u16,
}

#[inline]
pub(in crate::engines::superposition) fn mark_popped(
    popped: &mut Vec<bool>,
    cid: ClauseId,
) -> bool {
    let idx = cid.0 as usize;
    if idx >= popped.len() {
        popped.resize(idx + 1, false);
    }
    if popped[idx] {
        false
    } else {
        popped[idx] = true;
        true
    }
}
