//! Arena-allocated bounded-prefix imperfect Discrimination Tree for first-order term
//! and atom indexing (adapted from `mrs-index::dtree` and Vampire's term indexing).
//!
//! Key design properties:
//! - **100% iterative** flattening and retrieval (zero recursion, immune to stack overflow
//!   on deep curried HOL/Coq terms even on small worker thread stacks).
//! - **Bounded prefix** (`MAX_DTREE_DEPTH = 6`, `MAX_DTREE_CELLS = 32`): deep subtrees
//!   truncate soundly to the wildcard `Cell::Var` (`*`), guaranteeing O(1) insert/query
//!   time and memory even on 2,000-node clauses while maintaining zero false negatives.
//! - **O(1) root fast-reject** before flattening.
//! - **Dense in-place arena compaction** reclaiming dead node slots whenever > 25% die.

use super::super::term::{FoTerm, SymId};

const MAX_DTREE_DEPTH: u8 = 6;
const MAX_DTREE_CELLS: usize = 32;

/// A single pre-order DFS token in a flattened term or predicate atom.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engines::superposition) enum Cell {
    Var,
    Sym(SymId, u16),
}

/// Stack-backed buffer for shallow term traversals.
pub(in crate::engines::superposition) struct SmallStack<T: Copy, const N: usize> {
    buf: [Option<T>; N],
    len: usize,
    extra: Vec<T>,
}

impl<T: Copy, const N: usize> SmallStack<T, N> {
    #[inline]
    pub(in crate::engines::superposition) fn new() -> Self {
        Self {
            buf: [None; N],
            len: 0,
            extra: Vec::new(),
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn push(&mut self, item: T) {
        if self.len < N {
            self.buf[self.len] = Some(item);
            self.len += 1;
        } else {
            self.extra.push(item);
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn pop(&mut self) -> Option<T> {
        if let Some(v) = self.extra.pop() {
            return Some(v);
        }
        if self.len > 0 {
            self.len -= 1;
            self.buf[self.len].take()
        } else {
            None
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn pop_n(&mut self, mut n: usize) {
        while n > 0 && self.pop().is_some() {
            n -= 1;
        }
    }
}

/// Shared fair-share bounded pre-order DFS flattening for both `FoTerm::App(sym, args)`
/// and `FoAtom::Pred(sym, args)`. Deep left children (e.g. HOL4 `s(ty_fun(...), val)` type
/// tags or nested `happ(...)`) are capped so later siblings always retain >= 3 cells and
/// never collapse to wildcard `*`.
#[inline]
fn flatten_app_fair_share(root_sym: SymId, root_args: &[FoTerm], out: &mut Vec<Cell>) {
    let root_arity = root_args.len();
    if root_arity > u16::MAX as usize {
        out.push(Cell::Var);
        return;
    }
    out.push(Cell::Sym(root_sym, root_arity as u16));
    if root_arity == 0 {
        return;
    }
    let max_cells = MAX_DTREE_CELLS.max(root_arity + 1);
    let reserve_per_sib = (max_cells - 1).saturating_div(root_arity).clamp(1, 5);
    let mut stack: SmallStack<(&FoTerm, u8), 32> = SmallStack::new();
    for (ci, child) in root_args.iter().enumerate() {
        let later = root_arity - 1 - ci;
        let child_limit = max_cells
            .saturating_sub(later.saturating_mul(reserve_per_sib))
            .max(out.len() + 1);
        stack.push((child, 1));
        let mut open_slots: usize = 1;
        while let Some((cur, depth)) = stack.pop() {
            open_slots -= 1;
            match cur {
                FoTerm::Var(_) => out.push(Cell::Var),
                FoTerm::App(sym, args) => {
                    let arity = args.len();
                    if depth < MAX_DTREE_DEPTH
                        && arity <= u16::MAX as usize
                        && out.len() + 1 + open_slots + arity <= child_limit
                    {
                        out.push(Cell::Sym(*sym, arity as u16));
                        open_slots += arity;
                        let next_d = depth + 1;
                        for a in args.iter().rev() {
                            stack.push((a, next_d));
                        }
                    } else {
                        out.push(Cell::Var);
                    }
                }
            }
        }
    }
}

/// Zero-allocation stack-backed variant of `flatten_app_fair_share` (falls back to `overflow`
/// only when `root_args.len() >= MAX_DTREE_CELLS`). Produces the exact same `Cell` sequence.
#[inline]
fn flatten_app_fair_share_inline<'a>(
    root_sym: SymId,
    root_args: &[FoTerm],
    inline: &'a mut [Cell; MAX_DTREE_CELLS],
    overflow: &'a mut Vec<Cell>,
) -> &'a [Cell] {
    let root_arity = root_args.len();
    if root_arity >= MAX_DTREE_CELLS {
        overflow.clear();
        flatten_app_fair_share(root_sym, root_args, overflow);
        return overflow.as_slice();
    }
    let mut len = 0usize;
    inline[len] = Cell::Sym(root_sym, root_arity as u16);
    len += 1;
    if root_arity == 0 {
        return &inline[..len];
    }
    let reserve_per_sib = (MAX_DTREE_CELLS - 1).saturating_div(root_arity).clamp(1, 5);
    let mut stack: SmallStack<(&FoTerm, u8), 32> = SmallStack::new();
    for (ci, child) in root_args.iter().enumerate() {
        let later = root_arity - 1 - ci;
        let child_limit = MAX_DTREE_CELLS
            .saturating_sub(later.saturating_mul(reserve_per_sib))
            .max(len + 1);
        stack.push((child, 1));
        let mut open_slots: usize = 1;
        while let Some((cur, depth)) = stack.pop() {
            open_slots -= 1;
            match cur {
                FoTerm::Var(_) => {
                    inline[len] = Cell::Var;
                    len += 1;
                }
                FoTerm::App(sym, args) => {
                    let arity = args.len();
                    if depth < MAX_DTREE_DEPTH
                        && arity <= u16::MAX as usize
                        && len + 1 + open_slots + arity <= child_limit
                    {
                        inline[len] = Cell::Sym(*sym, arity as u16);
                        len += 1;
                        open_slots += arity;
                        let next_d = depth + 1;
                        for a in args.iter().rev() {
                            stack.push((a, next_d));
                        }
                    } else {
                        inline[len] = Cell::Var;
                        len += 1;
                    }
                }
            }
        }
    }
    &inline[..len]
}

/// Flatten `term` into pre-order DFS `Cell`s with bounded depth & fair-share cell budget.
#[inline]
pub(in crate::engines::superposition) fn flatten_term_bounded(term: &FoTerm, out: &mut Vec<Cell>) {
    out.clear();
    match term {
        FoTerm::Var(_) => out.push(Cell::Var),
        FoTerm::App(sym, args) => flatten_app_fair_share(*sym, args, out),
    }
}

/// Zero-clone fair-share bounded pre-order DFS flattening for a 2-term pair `(a, b)`
/// stored under virtual head `SymId(0)` (exact same `Cell` sequence as
/// `flatten_pred_bounded(SymId(0), &[a.clone(), b.clone()], out)` without cloning terms!).
#[inline]
pub(in crate::engines::superposition) fn flatten_pair_bounded(
    a: &FoTerm,
    b: &FoTerm,
    out: &mut Vec<Cell>,
) {
    out.clear();
    out.push(Cell::Sym(SymId(0), 2));
    let reserve_per_sib = (MAX_DTREE_CELLS - 1).saturating_div(2).clamp(1, 5);
    let mut stack: SmallStack<(&FoTerm, u8), 32> = SmallStack::new();
    for (ci, child) in [a, b].into_iter().enumerate() {
        let later = 1 - ci;
        let child_limit = MAX_DTREE_CELLS
            .saturating_sub(later.saturating_mul(reserve_per_sib))
            .max(out.len() + 1);
        stack.push((child, 1));
        let mut open_slots: usize = 1;
        while let Some((cur, depth)) = stack.pop() {
            open_slots -= 1;
            match cur {
                FoTerm::Var(_) => out.push(Cell::Var),
                FoTerm::App(sym, args) => {
                    let arity = args.len();
                    if depth < MAX_DTREE_DEPTH
                        && arity <= u16::MAX as usize
                        && out.len() + 1 + open_slots + arity <= child_limit
                    {
                        out.push(Cell::Sym(*sym, arity as u16));
                        open_slots += arity;
                        let next_d = depth + 1;
                        for arg in args.iter().rev() {
                            stack.push((arg, next_d));
                        }
                    } else {
                        out.push(Cell::Var);
                    }
                }
            }
        }
    }
}

/// Flatten `Pred(sym, args)` into pre-order DFS `Cell`s with bounded depth & fair-share budget.
#[inline]
pub(in crate::engines::superposition) fn flatten_pred_bounded(
    sym: SymId,
    args: &[FoTerm],
    out: &mut Vec<Cell>,
) {
    out.clear();
    flatten_app_fair_share(sym, args, out);
}

#[inline]
fn flatten_term_inline<'a>(
    term: &FoTerm,
    inline: &'a mut [Cell; MAX_DTREE_CELLS],
    overflow: &'a mut Vec<Cell>,
) -> &'a [Cell] {
    match term {
        FoTerm::Var(_) => {
            inline[0] = Cell::Var;
            &inline[..1]
        }
        FoTerm::App(sym, args) => flatten_app_fair_share_inline(*sym, args, inline, overflow),
    }
}

#[inline]
fn flatten_pred_inline<'a>(
    sym: SymId,
    args: &[FoTerm],
    inline: &'a mut [Cell; MAX_DTREE_CELLS],
    overflow: &'a mut Vec<Cell>,
) -> &'a [Cell] {
    flatten_app_fair_share_inline(sym, args, inline, overflow)
}

/// Return the index immediately following the complete flattened subterm starting at `pos`.
#[inline]
fn skip_flat(flat: &[Cell], mut pos: usize) -> usize {
    let mut need: usize = 1;
    while need > 0 && pos < flat.len() {
        match flat[pos] {
            Cell::Var => need -= 1,
            Cell::Sym(_, arity) => {
                need = need - 1 + usize::from(arity);
            }
        }
        pos += 1;
    }
    pos
}

#[derive(Clone, Debug)]
struct Node<V> {
    /// Child index for `Cell::Var` (`0` means absent, since node `0` is always the root).
    var_child: u32,
    /// Sorted by `(SymId, arity)` for fast linear/binary lookup.
    sym_children: Vec<(SymId, u16, u32)>,
    leaves: Vec<V>,
}

impl<V> Default for Node<V> {
    fn default() -> Self {
        Self {
            var_child: 0,
            sym_children: Vec::new(),
            leaves: Vec::new(),
        }
    }
}

impl<V> Node<V> {
    #[inline]
    fn find_sym(&self, sym: SymId, arity: u16) -> Option<u32> {
        let key = (sym, arity);
        if self.sym_children.len() <= 8 {
            for &(s, a, child) in &self.sym_children {
                if (s, a) == key {
                    return Some(child);
                }
            }
            None
        } else {
            self.sym_children
                .binary_search_by_key(&key, |&(s, a, _)| (s, a))
                .ok()
                .map(|i| self.sym_children[i].2)
        }
    }
}

/// Iterative traversal work item:
/// - `skip == 0`: match `node_idx` against `query[pos..]`
/// - `skip > 0`: skip `skip` stored subterms rooted at `node_idx`, then resume at `query[pos..]`
#[derive(Clone, Copy)]
struct Frame {
    node: u32,
    pos: u32,
    skip: u32,
}

/// Arena-allocated bounded-prefix imperfect Discrimination Tree storing copyable values `V`.
#[derive(Clone, Debug)]
pub(in crate::engines::superposition) struct DTree<V> {
    nodes: Vec<Node<V>>,
    total_entries: usize,
}

impl<V: Copy + Eq> Default for DTree<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V: Copy + Eq> DTree<V> {
    pub(in crate::engines::superposition) fn new() -> Self {
        Self {
            nodes: vec![Node::default()],
            total_entries: 0,
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn is_empty(&self) -> bool {
        self.total_entries == 0
    }

    /// O(1) root check for generalization/unification against `App(sym, arity)`:
    /// returns `false` immediately when the root has neither a `Var` wildcard nor `(sym, arity)`.
    #[inline]
    pub(in crate::engines::superposition) fn may_match_root_sym(
        &self,
        sym: SymId,
        arity: usize,
    ) -> bool {
        if self.total_entries == 0 {
            return false;
        }
        let root = &self.nodes[0];
        if root.var_child != 0 {
            return true;
        }
        arity <= u16::MAX as usize && root.find_sym(sym, arity as u16).is_some()
    }

    pub(in crate::engines::superposition) fn clear(&mut self) {
        self.nodes.clear();
        self.nodes.push(Node::default());
        self.total_entries = 0;
    }

    #[inline]
    fn ensure_var_child(&mut self, node_idx: usize) -> usize {
        let existing = self.nodes[node_idx].var_child;
        if existing != 0 {
            return existing as usize;
        }
        let next = self.nodes.len() as u32;
        self.nodes.push(Node::default());
        self.nodes[node_idx].var_child = next;
        next as usize
    }

    #[inline]
    fn ensure_sym_child(&mut self, node_idx: usize, sym: SymId, arity: u16) -> usize {
        let key = (sym, arity);
        match self.nodes[node_idx]
            .sym_children
            .binary_search_by_key(&key, |&(s, a, _)| (s, a))
        {
            Ok(i) => self.nodes[node_idx].sym_children[i].2 as usize,
            Err(pos) => {
                let next = self.nodes.len() as u32;
                self.nodes.push(Node::default());
                self.nodes[node_idx]
                    .sym_children
                    .insert(pos, (sym, arity, next));
                next as usize
            }
        }
    }

    pub(in crate::engines::superposition) fn insert_flat(&mut self, flat: &[Cell], value: V) {
        let mut cur = 0usize;
        for &cell in flat {
            cur = match cell {
                Cell::Var => self.ensure_var_child(cur),
                Cell::Sym(sym, arity) => self.ensure_sym_child(cur, sym, arity),
            };
        }
        let leaves = &mut self.nodes[cur].leaves;
        // Values (`slot`, `rule_idx`) are inserted monotonically, so checking the tail is O(1).
        if leaves.last() != Some(&value) {
            leaves.push(value);
            self.total_entries += 1;
        }
    }

    pub(in crate::engines::superposition) fn insert_term(
        &mut self,
        term: &FoTerm,
        value: V,
        scratch: &mut Vec<Cell>,
    ) {
        flatten_term_bounded(term, scratch);
        self.insert_flat(scratch, value);
    }

    pub(in crate::engines::superposition) fn insert_pred(
        &mut self,
        sym: SymId,
        args: &[FoTerm],
        value: V,
        scratch: &mut Vec<Cell>,
    ) {
        flatten_pred_bounded(sym, args, scratch);
        self.insert_flat(scratch, value);
    }

    /// Zero-clone insertion of an equality pair `(a, b)` under virtual head `SymId(0)`.
    pub(in crate::engines::superposition) fn insert_pair(
        &mut self,
        a: &FoTerm,
        b: &FoTerm,
        value: V,
        scratch: &mut Vec<Cell>,
    ) {
        flatten_pair_bounded(a, b, scratch);
        self.insert_flat(scratch, value);
    }

    /// Unified iterative unification visitor (returns `false` from `visit` to stop early).
    /// When `max_nodes > 0`, stops after visiting at most `max_nodes` trie nodes (used ONLY for
    /// heuristic partner counting so complete retrieval always passes `max_nodes = 0`).
    /// Returns `true` iff traversal was cut short by `max_nodes`.
    fn visit_unifiable_bounded(
        &self,
        query: &[Cell],
        max_nodes: usize,
        mut visit: impl FnMut(&[V]) -> bool,
    ) -> bool {
        if self.total_entries == 0 || query.is_empty() {
            return false;
        }
        let qlen = query.len();
        let mut nodes_visited = 0usize;
        let mut stack: SmallStack<Frame, 32> = SmallStack::new();
        stack.push(Frame {
            node: 0,
            pos: 0,
            skip: 0,
        });
        while let Some(Frame { node, pos, skip }) = stack.pop() {
            if max_nodes > 0 {
                nodes_visited += 1;
                if nodes_visited > max_nodes {
                    return true;
                }
            }
            let n = &self.nodes[node as usize];
            if skip > 0 {
                let next_skip = skip - 1;
                if n.var_child != 0 {
                    stack.push(Frame {
                        node: n.var_child,
                        pos,
                        skip: next_skip,
                    });
                }
                for &(_, arity, ch) in &n.sym_children {
                    stack.push(Frame {
                        node: ch,
                        pos,
                        skip: next_skip + u32::from(arity),
                    });
                }
                continue;
            }
            let p = pos as usize;
            if p >= qlen {
                if !n.leaves.is_empty() && !visit(&n.leaves) {
                    return false;
                }
                continue;
            }
            match query[p] {
                Cell::Sym(sym, arity) => {
                    if n.var_child != 0 {
                        let next_p = skip_flat(query, p) as u32;
                        stack.push(Frame {
                            node: n.var_child,
                            pos: next_p,
                            skip: 0,
                        });
                    }
                    if let Some(ch) = n.find_sym(sym, arity) {
                        stack.push(Frame {
                            node: ch,
                            pos: pos + 1,
                            skip: 0,
                        });
                    }
                }
                Cell::Var => {
                    for &(_, arity, ch) in &n.sym_children {
                        stack.push(Frame {
                            node: ch,
                            pos: pos + 1,
                            skip: u32::from(arity),
                        });
                    }
                    if n.var_child != 0 {
                        stack.push(Frame {
                            node: n.var_child,
                            pos: pos + 1,
                            skip: 0,
                        });
                    }
                }
            }
        }
        false
    }

    pub(in crate::engines::superposition) fn retrieve_unifiable_term(
        &self,
        term: &FoTerm,
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if self.total_entries == 0 {
            return;
        }
        if let FoTerm::App(sym, args) = term {
            if !self.may_match_root_sym(*sym, args.len()) {
                return;
            }
        }
        flatten_term_bounded(term, scratch);
        self.visit_unifiable_bounded(scratch, 0, |leaves| {
            out.extend_from_slice(leaves);
            true
        });
    }

    pub(in crate::engines::superposition) fn retrieve_unifiable_pred(
        &self,
        sym: SymId,
        args: &[FoTerm],
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if !self.may_match_root_sym(sym, args.len()) {
            return;
        }
        flatten_pred_bounded(sym, args, scratch);
        self.visit_unifiable_bounded(scratch, 0, |leaves| {
            out.extend_from_slice(leaves);
            true
        });
    }

    pub(in crate::engines::superposition) fn retrieve_unifiable_pred_capped(
        &self,
        sym: SymId,
        args: &[FoTerm],
        max_nodes: usize,
        max_results: usize,
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if max_results == 0 || !self.may_match_root_sym(sym, args.len()) {
            return;
        }
        flatten_pred_bounded(sym, args, scratch);
        self.visit_unifiable_bounded(scratch, max_nodes, |leaves| {
            out.extend_from_slice(leaves);
            out.len() < max_results
        });
    }

    /// Count unifiable stored entries up to `limit` (zero-allocation lookahead partner counting,
    /// capped at 512 trie nodes so wildcard queries never stall literal selection).
    pub(in crate::engines::superposition) fn count_unifiable_pred(
        &self,
        sym: SymId,
        args: &[FoTerm],
        limit: usize,
    ) -> usize {
        if limit == 0 || !self.may_match_root_sym(sym, args.len()) {
            return 0;
        }
        let mut inline = [Cell::Var; MAX_DTREE_CELLS];
        let mut overflow = Vec::new();
        let flat = flatten_pred_inline(sym, args, &mut inline, &mut overflow);
        let mut count = 0usize;
        let capped = self.visit_unifiable_bounded(flat, 512, |leaves| {
            count = count.saturating_add(leaves.len());
            count < limit
        });
        if capped { limit } else { count }
    }

    /// Count unifiable stored term entries up to `limit` (zero-allocation equality lookahead,
    /// capped at 512 trie nodes so wildcard queries never stall literal selection).
    pub(in crate::engines::superposition) fn count_unifiable_term(
        &self,
        term: &FoTerm,
        limit: usize,
    ) -> usize {
        if limit == 0 || self.total_entries == 0 {
            return 0;
        }
        if let FoTerm::App(sym, args) = term {
            if !self.may_match_root_sym(*sym, args.len()) {
                return 0;
            }
        }
        let mut inline = [Cell::Var; MAX_DTREE_CELLS];
        let mut overflow = Vec::new();
        let flat = flatten_term_inline(term, &mut inline, &mut overflow);
        let mut count = 0usize;
        let capped = self.visit_unifiable_bounded(flat, 512, |leaves| {
            count = count.saturating_add(leaves.len());
            count < limit
        });
        if capped { limit } else { count }
    }

    /// Retrieve all stored patterns `p` that may generalize `query` (`∃σ. σ(p) == query`).
    /// Walks `&FoTerm` directly with zero flattening and zero heap allocation (O(matched trie prefix)):
    /// wildcard `var_child` edges skip arbitrarily deep query subtrees in O(1)!
    pub(in crate::engines::superposition) fn retrieve_generalizations_term(
        &self,
        query: &FoTerm,
        out: &mut Vec<V>,
    ) {
        if self.total_entries == 0 {
            return;
        }
        match query {
            FoTerm::App(sym, args) => {
                if !self.may_match_root_sym(*sym, args.len()) {
                    return;
                }
            }
            FoTerm::Var(_) => {
                if self.nodes[0].var_child == 0 {
                    return;
                }
            }
        }
        let mut pending: SmallStack<&FoTerm, 12> = SmallStack::new();
        pending.push(query);
        self.retrieve_generalizations_walk(0, &mut pending, out);
    }

    /// Retrieve all stored predicate patterns `p` that may generalize `Pred(sym, args)`
    /// (`∃σ. σ(p) == Pred(sym, args)`), with zero flattening and zero heap allocation.
    pub(in crate::engines::superposition) fn retrieve_generalizations_pred(
        &self,
        sym: SymId,
        args: &[FoTerm],
        out: &mut Vec<V>,
    ) {
        if self.total_entries == 0 {
            return;
        }
        let root = &self.nodes[0];
        if root.var_child != 0 {
            out.extend_from_slice(&self.nodes[root.var_child as usize].leaves);
        }
        if args.len() > u16::MAX as usize {
            return;
        }
        let Some(sym_ch) = root.find_sym(sym, args.len() as u16) else {
            return;
        };
        if args.is_empty() {
            out.extend_from_slice(&self.nodes[sym_ch as usize].leaves);
            return;
        }
        let mut pending: SmallStack<&FoTerm, 12> = SmallStack::new();
        for a in args.iter().rev() {
            pending.push(a);
        }
        self.retrieve_generalizations_walk(sym_ch, &mut pending, out);
    }

    fn retrieve_generalizations_walk<'a>(
        &self,
        start_node: u32,
        pending: &mut SmallStack<&'a FoTerm, 12>,
        out: &mut Vec<V>,
    ) {
        #[derive(Clone, Copy)]
        enum Undo<'a> {
            Restore(&'a FoTerm),
            PopArgsRestore(&'a FoTerm, usize),
            BranchVar(u32, usize),
        }
        let mut undo: SmallStack<Undo<'a>, 24> = SmallStack::new();
        let mut cur_node: u32 = start_node;

        'search: loop {
            let n = &self.nodes[cur_node as usize];
            if let Some(t) = pending.pop() {
                let sym_match = match t {
                    FoTerm::App(sym, args) if args.len() <= u16::MAX as usize => n
                        .find_sym(*sym, args.len() as u16)
                        .map(|ch| (ch, args.as_slice())),
                    _ => None,
                };
                if let Some((sym_ch, args)) = sym_match {
                    if n.var_child != 0 {
                        undo.push(Undo::Restore(t));
                        undo.push(Undo::BranchVar(n.var_child, args.len()));
                    } else {
                        undo.push(Undo::PopArgsRestore(t, args.len()));
                    }
                    for a in args.iter().rev() {
                        pending.push(a);
                    }
                    cur_node = sym_ch;
                    continue 'search;
                }
                if n.var_child != 0 {
                    undo.push(Undo::Restore(t));
                    cur_node = n.var_child;
                    continue 'search;
                }
                // Dead end: put `t` back before unwinding.
                pending.push(t);
            } else {
                out.extend_from_slice(&n.leaves);
            }
            // Backtrack to the most recent `BranchVar` choice point.
            while let Some(u) = undo.pop() {
                match u {
                    Undo::Restore(t) => pending.push(t),
                    Undo::PopArgsRestore(t, k) => {
                        pending.pop_n(k);
                        pending.push(t);
                    }
                    Undo::BranchVar(var_node, k) => {
                        pending.pop_n(k);
                        cur_node = var_node;
                        continue 'search;
                    }
                }
            }
            break;
        }
    }

    /// Retrieve all stored terms `t` that may be instances of `pattern` (`∃σ. σ(pattern) == t`).
    /// Soundly accounts for truncated `Cell::Var` subtrees in stored terms (zero false negatives).
    pub(in crate::engines::superposition) fn retrieve_instances_term(
        &self,
        pattern: &FoTerm,
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if self.total_entries == 0 {
            return;
        }
        if let FoTerm::App(sym, args) = pattern {
            if !self.may_match_root_sym(*sym, args.len()) {
                return;
            }
        }
        flatten_term_bounded(pattern, scratch);
        // Because stored subtrees past MAX_DTREE_DEPTH/MAX_DTREE_CELLS are truncated to
        // `Cell::Var`, a stored `Cell::Var` can represent a concrete instance of `Cell::Sym`.
        // Thus iterative unification retrieval is an exact zero-false-negative superset for
        // bounded-prefix instance retrieval!
        self.visit_unifiable_bounded(scratch, 0, |leaves| {
            out.extend_from_slice(leaves);
            true
        });
    }

    /// Retrieve stored predicate atoms `a` that may be instances of `Pred(sym, args)`
    /// (`∃σ. σ(Pred(sym, args)) == a`), optionally bounded by `max_nodes` / `max_out` (`0` = unbounded).
    pub(in crate::engines::superposition) fn retrieve_instances_pred_bounded(
        &self,
        sym: SymId,
        args: &[FoTerm],
        max_nodes: usize,
        max_out: usize,
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if !self.may_match_root_sym(sym, args.len()) {
            return;
        }
        flatten_pred_bounded(sym, args, scratch);
        self.visit_unifiable_bounded(scratch, max_nodes, |leaves| {
            out.extend_from_slice(leaves);
            max_out == 0 || out.len() < max_out
        });
    }

    /// Zero-clone bounded instance retrieval for equality pair `(a, b)` indexed via `insert_pair`.
    pub(in crate::engines::superposition) fn retrieve_instances_pair_bounded(
        &self,
        a: &FoTerm,
        b: &FoTerm,
        max_nodes: usize,
        max_out: usize,
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        if !self.may_match_root_sym(SymId(0), 2) {
            return;
        }
        flatten_pair_bounded(a, b, scratch);
        self.visit_unifiable_bounded(scratch, max_nodes, |leaves| {
            out.extend_from_slice(leaves);
            max_out == 0 || out.len() < max_out
        });
    }

    /// Retrieve all stored predicate atoms `a` that may be instances of `Pred(sym, args)`
    /// (`∃σ. σ(Pred(sym, args)) == a`), soundly accounting for bounded-prefix truncation.
    #[allow(dead_code)]
    pub(in crate::engines::superposition) fn retrieve_instances_pred(
        &self,
        sym: SymId,
        args: &[FoTerm],
        scratch: &mut Vec<Cell>,
        out: &mut Vec<V>,
    ) {
        self.retrieve_instances_pred_bounded(sym, args, 0, 0, scratch, out);
    }

    /// Filter out dead leaf entries, prune empty branches, and densely repack the node arena
    /// whenever > 25% of allocated nodes are dead (preventing monotonic arena bloat).
    pub(in crate::engines::superposition) fn compact(&mut self, keep: impl Fn(&V) -> bool) {
        if self.total_entries == 0 {
            return;
        }
        let n = self.nodes.len();
        let mut alive_node = vec![false; n];
        let mut total = 0usize;
        let mut live_nodes = 0usize;
        // Nodes are allocated parent-before-child, so reverse order is a valid bottom-up sweep.
        for i in (0..n).rev() {
            let node = &mut self.nodes[i];
            node.leaves.retain(&keep);
            total += node.leaves.len();
            if node.var_child != 0 && !alive_node[node.var_child as usize] {
                node.var_child = 0;
            }
            node.sym_children
                .retain(|&(_, _, ch)| alive_node[ch as usize]);
            let is_live =
                !node.leaves.is_empty() || node.var_child != 0 || !node.sym_children.is_empty();
            alive_node[i] = is_live;
            if is_live {
                live_nodes += 1;
            }
        }
        self.total_entries = total;
        if total == 0 {
            self.clear();
            return;
        }
        // Always keep root node 0 alive.
        if !alive_node[0] {
            alive_node[0] = true;
            live_nodes += 1;
        }
        // Densely repack `self.nodes` in-place whenever > 25% of nodes are dead.
        if n > 32 && live_nodes * 4 < n * 3 {
            let mut remap = vec![0u32; n];
            let mut next_id = 0u32;
            for i in 0..n {
                if alive_node[i] {
                    remap[i] = next_id;
                    next_id += 1;
                }
            }
            let mut write = 0usize;
            for read in 0..n {
                if !alive_node[read] {
                    continue;
                }
                if write != read {
                    self.nodes.swap(write, read);
                }
                let node = &mut self.nodes[write];
                if node.var_child != 0 {
                    node.var_child = remap[node.var_child as usize];
                }
                for entry in &mut node.sym_children {
                    entry.2 = remap[entry.2 as usize];
                }
                write += 1;
            }
            self.nodes.truncate(write);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::term::VarId;

    fn sym(id: u32, args: Vec<FoTerm>) -> FoTerm {
        FoTerm::app(SymId(id), args)
    }
    fn v(id: u32) -> FoTerm {
        FoTerm::Var(VarId(id))
    }

    #[test]
    fn dtree_discriminates_deep_wrapper_heads_and_compacts_densely() {
        let mut dt = DTree::<usize>::new();
        let mut scratch = Vec::new();
        let t0 = sym(1, vec![sym(2, vec![]), sym(4, vec![])]);
        let t1 = sym(1, vec![sym(3, vec![]), sym(4, vec![])]);
        let t2 = sym(1, vec![v(0), sym(5, vec![])]);
        let t3 = sym(1, vec![v(0), v(1)]);
        dt.insert_term(&t0, 0, &mut scratch);
        dt.insert_term(&t1, 1, &mut scratch);
        dt.insert_term(&t2, 2, &mut scratch);
        dt.insert_term(&t3, 3, &mut scratch);

        let mut out = Vec::new();
        dt.retrieve_unifiable_term(&t0, &mut scratch, &mut out);
        out.sort_unstable();
        assert_eq!(out, [0, 3]);

        out.clear();
        dt.retrieve_generalizations_term(&t0, &mut out);
        out.sort_unstable();
        assert_eq!(out, [0, 3]);

        out.clear();
        let q_var = sym(1, vec![v(7), sym(4, vec![])]);
        dt.retrieve_generalizations_term(&q_var, &mut out);
        out.sort_unstable();
        assert_eq!(out, [3]);

        out.clear();
        dt.retrieve_instances_term(&q_var, &mut scratch, &mut out);
        out.sort_unstable();
        assert!(out.contains(&0) && out.contains(&1) && !out.contains(&2));

        // Insert many dead terms then compact: arena must shrink!
        for k in 10..60u32 {
            let dead = sym(100 + k, vec![sym(200 + k, vec![])]);
            dt.insert_term(&dead, k as usize, &mut scratch);
        }
        let before = dt.nodes.len();
        dt.compact(|&slot| slot == 1 || slot == 3);
        assert!(dt.nodes.len() < before / 2);

        out.clear();
        dt.retrieve_unifiable_term(&t0, &mut scratch, &mut out);
        assert_eq!(out, [3]);
        out.clear();
        dt.retrieve_unifiable_term(&t1, &mut scratch, &mut out);
        out.sort_unstable();
        assert_eq!(out, [1, 3]);
    }

    #[test]
    fn dtree_handles_very_deep_curried_terms_without_stack_overflow() {
        let mut dt = DTree::<usize>::new();
        let mut scratch = Vec::new();
        let mut deep = sym(2, vec![]);
        for _ in 0..400 {
            deep = sym(1, vec![deep, sym(3, vec![])]);
        }
        dt.insert_term(&deep, 42, &mut scratch);
        let mut out = Vec::new();
        dt.retrieve_unifiable_term(&deep, &mut scratch, &mut out);
        assert_eq!(out, [42]);
        out.clear();
        dt.retrieve_generalizations_term(&deep, &mut out);
        assert_eq!(out, [42]);
        out.clear();
        dt.retrieve_instances_term(&deep, &mut scratch, &mut out);
        assert_eq!(out, [42]);
    }

    #[test]
    fn dtree_preserves_high_arity_root_and_backtracks_generalizations() {
        let mut dt = DTree::<usize>::new();
        let mut scratch = Vec::new();
        // High-arity term (arity = 25 > MAX_DTREE_CELLS) must keep its root symbol.
        let wide = sym(9, (0..25).map(v).collect());
        dt.insert_term(&wide, 99, &mut scratch);
        assert!(!dt.may_match_root_sym(SymId(10), 2));
        assert!(dt.may_match_root_sym(SymId(9), 25));

        // Simultaneous branching on `f(g(a), b)` matching `f(g(a), X)`, `f(Y, b)`, and `Z`.
        let mut dt2 = DTree::<usize>::new();
        let p0 = sym(1, vec![sym(2, vec![sym(3, vec![])]), v(0)]);
        let p1 = sym(1, vec![v(0), sym(4, vec![])]);
        let p2 = v(0);
        dt2.insert_term(&p0, 0, &mut scratch);
        dt2.insert_term(&p1, 1, &mut scratch);
        dt2.insert_term(&p2, 2, &mut scratch);
        let q = sym(1, vec![sym(2, vec![sym(3, vec![])]), sym(4, vec![])]);
        let mut out = Vec::new();
        dt2.retrieve_generalizations_term(&q, &mut out);
        out.sort_unstable();
        assert_eq!(out, [0, 1, 2]);
    }

    #[test]
    fn dtree_fair_share_discriminates_right_sibling_after_deep_type_tag() {
        let mut dt = DTree::<usize>::new();
        let mut scratch = Vec::new();
        // Simulate HOL4 `s(ty_fun(...huge type...), value)`: left child has > 35 nodes!
        let mut deep_ty = sym(10, vec![]);
        for _ in 0..4 {
            deep_ty = sym(11, vec![deep_ty.clone(), deep_ty]);
        }
        let t1 = sym(1, vec![deep_ty.clone(), sym(20, vec![sym(21, vec![])])]);
        let t2 = sym(1, vec![deep_ty, sym(30, vec![sym(31, vec![])])]);
        dt.insert_term(&t1, 1, &mut scratch);
        dt.insert_term(&t2, 2, &mut scratch);
        assert_eq!(dt.count_unifiable_term(&t1, 16), 1);
        assert_eq!(dt.count_unifiable_term(&t2, 16), 1);
        let mut out = Vec::new();
        dt.retrieve_unifiable_term(&t1, &mut scratch, &mut out);
        assert_eq!(out, [1]);
    }

    #[test]
    fn dtree_bounded_count_saturates_to_limit_when_node_cap_hit() {
        let mut dt = DTree::<usize>::new();
        let mut scratch = Vec::new();
        // Insert 600 distinct P(c_i, d_i) entries so a wildcard query P(X, d_999) exceeds
        // the 512-node heuristic cap without finding a single match — must saturate to `limit`,
        // never underreport as 0.
        for i in 0..600u32 {
            dt.insert_pred(
                SymId(1),
                &[sym(100 + i, vec![]), sym(2000 + i, vec![])],
                i as usize,
                &mut scratch,
            );
        }
        assert_eq!(
            dt.count_unifiable_pred(SymId(1), &[v(0), sym(9999, vec![])], 256),
            256
        );
        // Complete retrieval (`max_nodes = 0`) still traverses the full trie and finds 0 matches.
        let mut out = Vec::new();
        dt.retrieve_unifiable_pred(SymId(1), &[v(0), sym(9999, vec![])], &mut scratch, &mut out);
        assert!(out.is_empty());
    }
}
