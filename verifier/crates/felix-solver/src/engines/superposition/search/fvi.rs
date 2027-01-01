//! Stephan Schulz's Feature Vector Indexing (FVI / FVT) for fast multiset forward/backward
//! subsumption and multi-literal forward subsumption resolution (adapted from
//! `mrs-index::fvi`).
//!
//! If clause `A` multiset-subsumes clause `B` (injective literal match `Aσ ⊆ B`), then:
//! - `A.num_lits <= B.num_lits`
//! - `A.pos_lits <= B.pos_lits` and `A.neg_lits <= B.neg_lits`
//! - For every 64-way hashed symbol bucket `i`, `A.sym_counts[i] <= B.sym_counts[i]`.
//!
//! Improvements over naive sequential FVT:
//! - Stack-backed zero-allocation `count_term` (zero `Vec` allocations per argument).
//! - Adaptive `dim: u8` branching on `Internal` nodes (collapses unary chains).
//! - Liveness-aware queries (`is_live`) and `min_lits` lower-bound skipping in FSR so dead
//!   or short clauses never starve the candidate limit.

use super::super::term::{FoAtom, FoLit, FoTerm, SymId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engines::superposition) struct FeatureVector {
    pub num_lits: u16,
    pub pos_lits: u16,
    pub neg_lits: u16,
    pub sym_counts: [u16; 64],
}

impl Default for FeatureVector {
    fn default() -> Self {
        Self {
            num_lits: 0,
            pos_lits: 0,
            neg_lits: 0,
            sym_counts: [0; 64],
        }
    }
}

impl FeatureVector {
    pub(in crate::engines::superposition) fn from_lits(lits: &[FoLit]) -> Self {
        let mut fv = Self {
            num_lits: lits.len().min(u16::MAX as usize) as u16,
            ..Default::default()
        };
        for lit in lits {
            if lit.positive {
                fv.pos_lits = fv.pos_lits.saturating_add(1);
            } else {
                fv.neg_lits = fv.neg_lits.saturating_add(1);
            }
            match &lit.atom {
                FoAtom::Pred(sym, args) => {
                    fv.inc(*sym);
                    for a in args {
                        fv.count_term(a);
                    }
                }
                FoAtom::Eq(l, r) => {
                    fv.count_term(l);
                    fv.count_term(r);
                }
            }
        }
        fv
    }

    #[inline(always)]
    fn inc(&mut self, sym: SymId) {
        let b = (sym.0 as usize) & 63;
        self.sym_counts[b] = self.sym_counts[b].saturating_add(1);
    }

    #[inline]
    fn count_term(&mut self, root: &FoTerm) {
        // Keep shallow traversals on the inline stack.
        let mut inline: [Option<&FoTerm>; 32] = [None; 32];
        let mut len = 1usize;
        inline[0] = Some(root);
        let mut spill: Vec<&FoTerm> = Vec::new();
        while let Some(cur) = spill.pop().or_else(|| {
            if len > 0 {
                len -= 1;
                inline[len].take()
            } else {
                None
            }
        }) {
            if let FoTerm::App(sym, args) = cur {
                self.inc(*sym);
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

    #[inline(always)]
    fn sym_counts_le(&self, other: &Self) -> bool {
        let mut any_gt = 0u8;
        for i in 0..64 {
            any_gt |= u8::from(self.sym_counts[i] > other.sym_counts[i]);
        }
        any_gt == 0
    }

    /// Necessary condition for `self` to multiset-subsume `other`.
    #[inline]
    pub(in crate::engines::superposition) fn can_subsume(&self, other: &Self) -> bool {
        self.num_lits <= other.num_lits
            && self.pos_lits <= other.pos_lits
            && self.neg_lits <= other.neg_lits
            && self.sym_counts_le(other)
    }

    /// Necessary condition for `self` to subsumption-resolve `other` (one literal flipped).
    #[inline]
    pub(in crate::engines::superposition) fn can_subsumption_resolve(&self, other: &Self) -> bool {
        self.num_lits <= other.num_lits
            && self.pos_lits <= other.pos_lits.saturating_add(1)
            && self.neg_lits <= other.neg_lits.saturating_add(1)
            && self.sym_counts_le(other)
    }

    #[inline(always)]
    fn feature(&self, dim: u8) -> u16 {
        match dim {
            0 => self.num_lits,
            1 => self.pos_lits,
            2 => self.neg_lits,
            d if d < 67 => self.sym_counts[(d - 3) as usize],
            _ => 0,
        }
    }
}

const LEAF_CAPACITY: usize = 8;
const MAX_DIM: u8 = 67;

#[derive(Clone, Debug)]
enum FvtNode<T> {
    Leaf {
        items: Vec<(T, FeatureVector)>,
    },
    Internal {
        dim: u8,
        children: Vec<(u16, FvtNode<T>)>,
    },
}

impl<T> Default for FvtNode<T> {
    fn default() -> Self {
        Self::Leaf { items: Vec::new() }
    }
}

impl<T> FvtNode<T> {
    fn is_empty(&self) -> bool {
        match self {
            Self::Leaf { items } => items.is_empty(),
            Self::Internal { children, .. } => children.is_empty(),
        }
    }
}

#[derive(Clone, Debug)]
pub(in crate::engines::superposition) struct FeatureVectorTree<T> {
    /// Sorted by `num_lits` (`dim = 0`) so literal-count bounds are always pruned at the root
    /// without ever being skipped when early clauses all have length 2.
    by_len: Vec<(u16, FvtNode<T>)>,
    len: usize,
    ge3_count: usize,
}

impl<T: Copy + PartialEq> Default for FeatureVectorTree<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy + PartialEq> FeatureVectorTree<T> {
    pub(in crate::engines::superposition) fn new() -> Self {
        Self {
            by_len: Vec::new(),
            len: 0,
            ge3_count: 0,
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(in crate::engines::superposition) fn has_len_ge3(&self) -> bool {
        self.ge3_count > 0
    }

    pub(in crate::engines::superposition) fn insert(&mut self, val: T, fv: FeatureVector) {
        let nl = fv.num_lits;
        if nl >= 3 {
            self.ge3_count += 1;
        }
        match self.by_len.binary_search_by_key(&nl, |&(k, _)| k) {
            Ok(idx) => Self::insert_rec(&mut self.by_len[idx].1, 1, val, fv),
            Err(idx) => {
                let mut leaf = FvtNode::default();
                Self::insert_rec(&mut leaf, 1, val, fv);
                self.by_len.insert(idx, (nl, leaf));
            }
        }
        self.len += 1;
    }

    /// Pick the earliest dimension `>= start_dim` that actually separates `items` into >= 2 buckets.
    fn pick_split_dim(items: &[(T, FeatureVector)], start_dim: u8) -> Option<u8> {
        let first_fv = &items[0].1;
        for d in start_dim..MAX_DIM {
            let v0 = first_fv.feature(d);
            if items[1..].iter().any(|(_, fv)| fv.feature(d) != v0) {
                return Some(d);
            }
        }
        None
    }

    fn insert_rec(node: &mut FvtNode<T>, start_dim: u8, val: T, fv: FeatureVector) {
        match node {
            FvtNode::Leaf { items } => {
                if items.len() < LEAF_CAPACITY || start_dim >= MAX_DIM {
                    items.push((val, fv));
                    return;
                }
                let dim = if items.len() > LEAF_CAPACITY {
                    // Existing items already match `items[0].1` on `start_dim..MAX_DIM`:
                    // check only whether the new `fv` differs in O(66) instead of O(k * 66).
                    let first_fv = &items[0].1;
                    let found = (start_dim..MAX_DIM)
                        .find(|&d| fv.feature(d) != first_fv.feature(d));
                    items.push((val, fv));
                    let Some(dim) = found else {
                        return;
                    };
                    dim
                } else {
                    items.push((val, fv));
                    let Some(dim) = Self::pick_split_dim(items, start_dim) else {
                        return;
                    };
                    dim
                };
                let old = std::mem::take(items);
                let mut children: Vec<(u16, FvtNode<T>)> = Vec::new();
                for (iv, ifv) in old {
                    let k = ifv.feature(dim);
                    match children.binary_search_by_key(&k, |&(ck, _)| ck) {
                        Ok(idx) => Self::insert_rec(&mut children[idx].1, dim + 1, iv, ifv),
                        Err(idx) => {
                            let mut leaf = FvtNode::default();
                            Self::insert_rec(&mut leaf, dim + 1, iv, ifv);
                            children.insert(idx, (k, leaf));
                        }
                    }
                }
                *node = FvtNode::Internal { dim, children };
            }
            FvtNode::Internal { dim, children } => {
                let d = *dim;
                let k = fv.feature(d);
                match children.binary_search_by_key(&k, |&(ck, _)| ck) {
                    Ok(idx) => Self::insert_rec(&mut children[idx].1, d + 1, val, fv),
                    Err(idx) => {
                        let mut leaf = FvtNode::default();
                        Self::insert_rec(&mut leaf, d + 1, val, fv);
                        children.insert(idx, (k, leaf));
                    }
                }
            }
        }
    }

    /// Retrieve live candidate stored clauses that may forward-subsume `target_fv`,
    /// stopping once `limit` matches or `max_visits` tree/leaf inspections are reached.
    pub(in crate::engines::superposition) fn find_subsumers(
        &self,
        target_fv: &FeatureVector,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if self.len == 0 || limit == 0 || *visited >= max_visits {
            return;
        }
        let max_len = target_fv.num_lits;
        for (nl, tree) in &self.by_len {
            if *nl > max_len || out.len() >= limit || *visited >= max_visits {
                break;
            }
            Self::find_subsumers_rec(tree, target_fv, limit, max_visits, visited, &is_live, out);
        }
    }

    fn find_subsumers_rec(
        node: &FvtNode<T>,
        target_fv: &FeatureVector,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: &impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if out.len() >= limit || *visited >= max_visits {
            return;
        }
        match node {
            FvtNode::Leaf { items } => {
                for &(val, ref fv) in items {
                    *visited += 1;
                    if is_live(val) && fv.can_subsume(target_fv) {
                        out.push(val);
                        if out.len() >= limit {
                            return;
                        }
                    }
                    if *visited >= max_visits {
                        return;
                    }
                }
            }
            FvtNode::Internal { dim, children } => {
                *visited += 1;
                let max_val = target_fv.feature(*dim);
                for (k, child) in children {
                    if *k > max_val {
                        break;
                    }
                    Self::find_subsumers_rec(
                        child, target_fv, limit, max_visits, visited, is_live, out,
                    );
                    if out.len() >= limit || *visited >= max_visits {
                        return;
                    }
                }
            }
        }
    }

    /// Retrieve live candidate stored clauses that may be backward-subsumed by `subsumer_fv`,
    /// stopping once `limit` matches or `max_visits` tree/leaf inspections are reached.
    pub(in crate::engines::superposition) fn find_subsumed(
        &self,
        subsumer_fv: &FeatureVector,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if self.len == 0 || limit == 0 || *visited >= max_visits {
            return;
        }
        let start = self
            .by_len
            .partition_point(|&(nl, _)| nl < subsumer_fv.num_lits);
        for (_, tree) in &self.by_len[start..] {
            if out.len() >= limit || *visited >= max_visits {
                break;
            }
            Self::find_subsumed_rec(tree, subsumer_fv, limit, max_visits, visited, &is_live, out);
        }
    }

    fn find_subsumed_rec(
        node: &FvtNode<T>,
        subsumer_fv: &FeatureVector,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: &impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if out.len() >= limit || *visited >= max_visits {
            return;
        }
        match node {
            FvtNode::Leaf { items } => {
                for &(val, ref fv) in items {
                    *visited += 1;
                    if is_live(val) && subsumer_fv.can_subsume(fv) {
                        out.push(val);
                        if out.len() >= limit {
                            return;
                        }
                    }
                    if *visited >= max_visits {
                        return;
                    }
                }
            }
            FvtNode::Internal { dim, children } => {
                *visited += 1;
                let min_val = subsumer_fv.feature(*dim);
                let start = children.partition_point(|&(k, _)| k < min_val);
                for (_, child) in &children[start..] {
                    Self::find_subsumed_rec(
                        child,
                        subsumer_fv,
                        limit,
                        max_visits,
                        visited,
                        is_live,
                        out,
                    );
                    if out.len() >= limit || *visited >= max_visits {
                        return;
                    }
                }
            }
        }
    }

    /// Retrieve live candidate stored clauses with `min_lits <= num_lits <= max_lits` that may
    /// subsumption-resolve `target_fv`, bounded by `max_visits` tree/leaf inspections.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn find_subsumption_resolvers(
        &self,
        target_fv: &FeatureVector,
        min_lits: u16,
        max_lits: u16,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if self.len == 0
            || limit == 0
            || *visited >= max_visits
            || (min_lits >= 3 && self.ge3_count == 0)
        {
            return;
        }
        let hi = max_lits.min(target_fv.num_lits);
        if min_lits > hi {
            return;
        }
        let start = self.by_len.partition_point(|&(nl, _)| nl < min_lits);
        for (nl, tree) in &self.by_len[start..] {
            if *nl > hi || out.len() >= limit || *visited >= max_visits {
                break;
            }
            Self::find_sr_rec(tree, target_fv, limit, max_visits, visited, &is_live, out);
        }
    }

    fn find_sr_rec(
        node: &FvtNode<T>,
        target_fv: &FeatureVector,
        limit: usize,
        max_visits: usize,
        visited: &mut usize,
        is_live: &impl Fn(T) -> bool,
        out: &mut Vec<T>,
    ) {
        if out.len() >= limit || *visited >= max_visits {
            return;
        }
        match node {
            FvtNode::Leaf { items } => {
                for &(val, ref fv) in items {
                    *visited += 1;
                    if is_live(val) && fv.can_subsumption_resolve(target_fv) {
                        out.push(val);
                        if out.len() >= limit {
                            return;
                        }
                    }
                    if *visited >= max_visits {
                        return;
                    }
                }
            }
            FvtNode::Internal { dim, children } => {
                *visited += 1;
                let d = *dim;
                let max_val = match d {
                    1 => target_fv.pos_lits.saturating_add(1),
                    2 => target_fv.neg_lits.saturating_add(1),
                    _ => target_fv.feature(d),
                };
                for (k, child) in children {
                    if *k > max_val {
                        break;
                    }
                    Self::find_sr_rec(
                        child, target_fv, limit, max_visits, visited, is_live, out,
                    );
                    if out.len() >= limit || *visited >= max_visits {
                        return;
                    }
                }
            }
        }
    }

    /// Remove dead entries and collapse empty internal subtrees and length buckets.
    pub(in crate::engines::superposition) fn compact(&mut self, keep: impl Fn(&T) -> bool) {
        let mut kept = 0usize;
        let mut ge3 = 0usize;
        self.by_len.retain_mut(|(nl, tree)| {
            let c = Self::compact_rec(tree, &keep);
            kept += c;
            if *nl >= 3 {
                ge3 += c;
            }
            c > 0
        });
        self.len = kept;
        self.ge3_count = ge3;
    }

    fn compact_rec(node: &mut FvtNode<T>, keep: &impl Fn(&T) -> bool) -> usize {
        match node {
            FvtNode::Leaf { items } => {
                items.retain(|(v, _)| keep(v));
                items.len()
            }
            FvtNode::Internal { children, .. } => {
                let mut kept = 0usize;
                children.retain_mut(|(_, child)| {
                    let c = Self::compact_rec(child, keep);
                    kept += c;
                    !child.is_empty()
                });
                kept
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::term::VarId;

    fn pred(pos: bool, p: u32, args: Vec<FoTerm>) -> FoLit {
        FoLit {
            positive: pos,
            atom: FoAtom::pred(SymId(p), args),
        }
    }

    #[test]
    fn fvt_skips_short_and_dead_clauses_for_sr_and_subsumption() {
        let c2 = vec![
            pred(true, 1, vec![FoTerm::Var(VarId(0))]),
            pred(false, 2, vec![FoTerm::constant(SymId(3))]),
        ];
        let c3 = vec![
            pred(true, 1, vec![FoTerm::constant(SymId(4))]),
            pred(false, 2, vec![FoTerm::constant(SymId(3))]),
            pred(true, 5, vec![]),
        ];
        let target = vec![
            pred(false, 1, vec![FoTerm::constant(SymId(4))]),
            pred(false, 2, vec![FoTerm::constant(SymId(3))]),
            pred(true, 5, vec![]),
        ];

        let fv2 = FeatureVector::from_lits(&c2);
        let fv3 = FeatureVector::from_lits(&c3);
        let fvt_q = FeatureVector::from_lits(&target);

        let mut fvt = FeatureVectorTree::new();
        // Insert 60 2-lit clauses BEFORE the 3-lit clause: min_lits=3 must STILL find slot 100!
        for i in 0..60usize {
            fvt.insert(i, fv2);
        }
        fvt.insert(100, fv3);

        let mut out = Vec::new();
        let mut visited = 0usize;
        fvt.find_subsumption_resolvers(&fvt_q, 3, 8, 16, 1024, &mut visited, |_| true, &mut out);
        assert_eq!(out, [100]);

        // Dead entries must not consume the limit.
        out.clear();
        visited = 0;
        fvt.find_subsumers(&fv3, 2, 1024, &mut visited, |slot| slot >= 58, &mut out);
        assert_eq!(out, [58, 59]);

        // Visit budget caps traversal cleanly even when all entries are live.
        out.clear();
        visited = 0;
        fvt.find_subsumers(&fv3, 64, 10, &mut visited, |_| true, &mut out);
        assert!(visited >= 10 && out.len() <= 10, "visited={visited}, out={}", out.len());
    }
}
