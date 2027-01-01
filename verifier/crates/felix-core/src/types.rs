//! Core types, intrinsic tags, stable wire codes, persistent lexical contexts,
//! and core checking error types.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// The complete monomorphic type grammar of the checked core.
#[derive(Clone, Eq)]
pub enum CoreType {
    Prop,
    Set,
    Arrow(Arc<CoreType>, Arc<CoreType>),
}

#[inline]
pub(crate) fn mix_structural_u64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
pub(crate) fn combine_structural_u64(seed: u64, value: u64) -> u64 {
    mix_structural_u64(seed ^ value.wrapping_add(0x9e37_79b9_7f4a_7c15))
}

const TAG_PROP: u64 = 0x5052_4f50_0000_0000;
const TAG_SET: u64 = 0x5345_5400_0000_0001;
const TAG_ARROW: u64 = 0x4152_524f_0000_0002;

impl CoreType {
    /// Iterative, DAG-memoized structural hash consistent with `PartialEq`,
    /// reusing a caller-provided pointer cache and optional charge hook so
    /// repeated hashing of shared `CoreType` DAGs is O(V) total across a pass.
    pub(crate) fn structural_hash_with_memo<E>(
        &self,
        memo: &mut HashMap<usize, u64>,
        charge: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<u64, E> {
        match self {
            CoreType::Prop => return Ok(mix_structural_u64(TAG_PROP)),
            CoreType::Set => return Ok(mix_structural_u64(TAG_SET)),
            CoreType::Arrow(_, _) => {}
        }
        let root_ptr = self as *const CoreType as usize;
        if let Some(&h) = memo.get(&root_ptr) {
            return Ok(h);
        }
        let mut stack: Vec<(&CoreType, bool)> = vec![(self, false)];
        while let Some((node, finish)) = stack.pop() {
            let ptr = node as *const CoreType as usize;
            if memo.contains_key(&ptr) {
                continue;
            }
            match node {
                CoreType::Prop => {
                    memo.insert(ptr, mix_structural_u64(TAG_PROP));
                }
                CoreType::Set => {
                    memo.insert(ptr, mix_structural_u64(TAG_SET));
                }
                CoreType::Arrow(a, b) => {
                    if !finish {
                        charge()?;
                        stack.push((node, true));
                        stack.push((b.as_ref(), false));
                        stack.push((a.as_ref(), false));
                    } else {
                        let ha = memo[&(a.as_ref() as *const CoreType as usize)];
                        let hb = memo[&(b.as_ref() as *const CoreType as usize)];
                        let h = combine_structural_u64(
                            combine_structural_u64(mix_structural_u64(TAG_ARROW), ha),
                            hb,
                        );
                        memo.insert(ptr, h);
                    }
                }
            }
        }
        Ok(memo[&root_ptr])
    }

    /// Zero-allocation structural hash fast path for small types (bit-identical to
    /// `structural_hash_with_memo`). Returns `None` if the type exceeds 24 steps.
    pub(crate) fn try_structural_hash_inline(&self) -> Option<u64> {
        match self {
            CoreType::Prop => return Some(mix_structural_u64(TAG_PROP)),
            CoreType::Set => return Some(mix_structural_u64(TAG_SET)),
            CoreType::Arrow(_, _) => {}
        }
        const CAP: usize = 32;
        let mut stack: [(&CoreType, bool); CAP] = [(self, false); CAP];
        let mut sp = 1usize;
        let mut vals: [u64; CAP] = [0; CAP];
        let mut vp = 0usize;
        let mut steps = 0usize;
        while sp > 0 {
            sp -= 1;
            let (node, finish) = stack[sp];
            steps += 1;
            if steps > CAP {
                return None;
            }
            match node {
                CoreType::Prop => {
                    if vp >= CAP {
                        return None;
                    }
                    vals[vp] = mix_structural_u64(TAG_PROP);
                    vp += 1;
                }
                CoreType::Set => {
                    if vp >= CAP {
                        return None;
                    }
                    vals[vp] = mix_structural_u64(TAG_SET);
                    vp += 1;
                }
                CoreType::Arrow(a, b) => {
                    if !finish {
                        if sp + 3 > CAP {
                            return None;
                        }
                        stack[sp] = (node, true);
                        stack[sp + 1] = (b.as_ref(), false);
                        stack[sp + 2] = (a.as_ref(), false);
                        sp += 3;
                    } else {
                        let hb = vals[vp - 1];
                        let ha = vals[vp - 2];
                        vals[vp - 2] = combine_structural_u64(
                            combine_structural_u64(mix_structural_u64(TAG_ARROW), ha),
                            hb,
                        );
                        vp -= 1;
                    }
                }
            }
        }
        Some(vals[0])
    }

    /// Iterative, DAG-memoized structural hash consistent with `PartialEq`.
    pub(crate) fn structural_hash(&self) -> u64 {
        if let Some(h) = self.try_structural_hash_inline() {
            return h;
        }
        let mut memo: HashMap<usize, u64> = HashMap::new();
        self.structural_hash_with_memo(&mut memo, &mut || Ok::<(), std::convert::Infallible>(()))
            .expect("infallible hash")
    }

    /// Iterative, DAG-memoized metered structural equality check on `CoreType`.
    /// Uses a zero-allocation inline buffer for shallow types (<= 16 distinct pairs)
    /// and spills to `HashSet`/`Vec` for larger DAGs with identical charge counts.
    pub fn counted_eq_with<E>(
        &self,
        other: &Self,
        charge: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<bool, E> {
        if std::ptr::eq(self, other) {
            return Ok(true);
        }
        charge()?;
        let (first_a1, first_b1, first_a2, first_b2) = match (self, other) {
            (CoreType::Prop, CoreType::Prop) | (CoreType::Set, CoreType::Set) => return Ok(true),
            (CoreType::Arrow(a1, b1), CoreType::Arrow(a2, b2)) => {
                (a1.as_ref(), b1.as_ref(), a2.as_ref(), b2.as_ref())
            }
            _ => return Ok(false),
        };
        const INLINE_CAP: usize = 16;
        let mut inline_seen: [(usize, usize); INLINE_CAP] = [(0, 0); INLINE_CAP];
        inline_seen[0] = (
            self as *const CoreType as usize,
            other as *const CoreType as usize,
        );
        let mut seen_len = 1usize;
        let mut heap_seen: Option<HashSet<(usize, usize)>> = None;

        let mut inline_stack: [(&CoreType, &CoreType); INLINE_CAP] = [(self, other); INLINE_CAP];
        inline_stack[0] = (first_b1, first_b2);
        inline_stack[1] = (first_a1, first_a2);
        let mut stack_len = 2usize;
        let mut heap_stack: Option<Vec<(&CoreType, &CoreType)>> = None;

        loop {
            let next = if let Some(hs) = heap_stack.as_mut() {
                hs.pop()
            } else if stack_len > 0 {
                stack_len -= 1;
                Some(inline_stack[stack_len])
            } else {
                None
            };
            let Some((l, r)) = next else {
                return Ok(true);
            };
            if std::ptr::eq(l, r) {
                continue;
            }
            let key = (l as *const CoreType as usize, r as *const CoreType as usize);
            if let Some(hs) = heap_seen.as_mut() {
                if !hs.insert(key) {
                    continue;
                }
            } else {
                if inline_seen[..seen_len].contains(&key) {
                    continue;
                }
                if seen_len < INLINE_CAP {
                    inline_seen[seen_len] = key;
                    seen_len += 1;
                } else {
                    let mut hs = HashSet::with_capacity(INLINE_CAP * 2);
                    for &prev in &inline_seen[..seen_len] {
                        hs.insert(prev);
                    }
                    hs.insert(key);
                    heap_seen = Some(hs);
                }
            }
            charge()?;
            match (l, r) {
                (CoreType::Prop, CoreType::Prop) | (CoreType::Set, CoreType::Set) => {}
                (CoreType::Arrow(a1, b1), CoreType::Arrow(a2, b2)) => {
                    let p_b = (b1.as_ref(), b2.as_ref());
                    let p_a = (a1.as_ref(), a2.as_ref());
                    if let Some(hs) = heap_stack.as_mut() {
                        hs.push(p_b);
                        hs.push(p_a);
                    } else if stack_len + 2 <= INLINE_CAP {
                        inline_stack[stack_len] = p_b;
                        inline_stack[stack_len + 1] = p_a;
                        stack_len += 2;
                    } else {
                        let mut hs = Vec::with_capacity(INLINE_CAP * 2);
                        hs.extend_from_slice(&inline_stack[..stack_len]);
                        hs.push(p_b);
                        hs.push(p_a);
                        heap_stack = Some(hs);
                    }
                }
                _ => return Ok(false),
            }
        }
    }

    /// Charge one unit per distinct `CoreType` node reachable in `self` (`O(V)` on shared DAGs).
    pub fn charge_dag_nodes<E>(&self, charge: &mut impl FnMut() -> Result<(), E>) -> Result<(), E> {
        if matches!(self, CoreType::Prop | CoreType::Set) {
            return charge();
        }
        let mut seen: HashSet<usize> = HashSet::new();
        let mut stack: Vec<&CoreType> = vec![self];
        while let Some(node) = stack.pop() {
            let ptr = node as *const CoreType as usize;
            if !seen.insert(ptr) {
                continue;
            }
            charge()?;
            if let CoreType::Arrow(a, b) = node {
                stack.push(b.as_ref());
                stack.push(a.as_ref());
            }
        }
        Ok(())
    }

    #[inline]
    pub fn arrow(domain: CoreType, codomain: CoreType) -> Self {
        CoreType::Arrow(Arc::new(domain), Arc::new(codomain))
    }

    #[inline]
    pub fn tag(&self) -> u8 {
        match self {
            CoreType::Prop => 0,
            CoreType::Set => 1,
            CoreType::Arrow(_, _) => 2,
        }
    }

    /// Recognize a first-order symbol type, returning its set-argument arity
    /// and its set- or proposition-valued result type.
    pub fn first_order_symbol_shape(&self) -> Option<(usize, CoreType)> {
        let mut arity = 0usize;
        let mut cur = self;
        loop {
            match cur {
                CoreType::Arrow(dom, cod) if **dom == CoreType::Set => {
                    arity += 1;
                    cur = cod;
                }
                CoreType::Set => return Some((arity, CoreType::Set)),
                CoreType::Prop => return Some((arity, CoreType::Prop)),
                _ => return None,
            }
        }
    }

    /// The monomorphic logical-selection operator type at one concrete type:
    /// `(T -> Prop) -> T`.
    pub fn logical_selection_type(self) -> CoreType {
        CoreType::arrow(CoreType::arrow(self.clone(), CoreType::Prop), self)
    }
}

/// Shared node budget for bounded iterative `fmt::Debug` formatting across all TCB types.
pub const MAX_DEBUG_NODES: usize = 4096;

impl CoreType {
    /// Iterative, budget-sharing debug formatter (`R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        enum Piece<'a> {
            Type(&'a CoreType),
            Lit(&'static str),
        }
        let mut stack = vec![Piece::Type(self)];
        while let Some(piece) = stack.pop() {
            match piece {
                Piece::Lit(s) => f.write_str(s)?,
                Piece::Type(ty) => {
                    if *remaining == 0 {
                        f.write_str("<...>")?;
                        continue;
                    }
                    *remaining -= 1;
                    match ty {
                        CoreType::Prop => f.write_str("TyProp")?,
                        CoreType::Set => f.write_str("TySet")?,
                        CoreType::Arrow(a, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Type(b));
                            stack.push(Piece::Lit(" -> "));
                            stack.push(Piece::Type(a));
                            stack.push(Piece::Lit("("));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl fmt::Debug for CoreType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

impl PartialEq for CoreType {
    fn eq(&self, other: &Self) -> bool {
        self.counted_eq_with(other, &mut || Ok::<(), std::convert::Infallible>(()))
            .expect("infallible CoreType eq")
    }
}

impl Hash for CoreType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.structural_hash());
    }
}

impl Ord for CoreType {
    fn cmp(&self, other: &Self) -> Ordering {
        if std::ptr::eq(self, other) {
            return Ordering::Equal;
        }
        match (self, other) {
            (CoreType::Arrow(_, _), CoreType::Arrow(_, _)) => {}
            _ => return self.tag().cmp(&other.tag()),
        }
        const INLINE_CAP: usize = 16;
        let mut inline: [(&CoreType, &CoreType); INLINE_CAP] = [(self, other); INLINE_CAP];
        let mut sp = 1usize;
        let mut overflow: Vec<(&CoreType, &CoreType)> = Vec::new();
        let mut equal_seen: Option<HashSet<(usize, usize)>> = None;
        let mut steps = 0usize;
        loop {
            let (lhs, rhs) = if let Some(pair) = overflow.pop() {
                pair
            } else if sp > 0 {
                sp -= 1;
                inline[sp]
            } else {
                break;
            };
            if std::ptr::eq(lhs, rhs) {
                continue;
            }
            steps += 1;
            if steps > INLINE_CAP {
                let seen = equal_seen.get_or_insert_with(HashSet::new);
                let pair = (
                    lhs as *const CoreType as usize,
                    rhs as *const CoreType as usize,
                );
                if !seen.insert(pair) {
                    continue;
                }
            }
            match (lhs, rhs) {
                (CoreType::Arrow(a, b), CoreType::Arrow(c, d)) => {
                    if !Arc::ptr_eq(b, d) {
                        if overflow.is_empty() && sp < INLINE_CAP {
                            inline[sp] = (b.as_ref(), d.as_ref());
                            sp += 1;
                        } else {
                            overflow.push((b.as_ref(), d.as_ref()));
                        }
                    }
                    if !Arc::ptr_eq(a, c) {
                        if overflow.is_empty() && sp < INLINE_CAP {
                            inline[sp] = (a.as_ref(), c.as_ref());
                            sp += 1;
                        } else {
                            overflow.push((a.as_ref(), c.as_ref()));
                        }
                    }
                }
                _ => {
                    let ord = lhs.tag().cmp(&rhs.tag());
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for CoreType {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Drop for CoreType {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(ty: &CoreType) -> bool {
            matches!(ty, CoreType::Prop | CoreType::Set)
        }

        let has_non_leaf_child = match self {
            CoreType::Arrow(a, b) => !is_leaf(a) || !is_leaf(b),
            CoreType::Prop | CoreType::Set => false,
        };
        if !has_non_leaf_child {
            return;
        }

        // Per-thread sentinel (`R16-G7-P1-1`, `R17-G1-P2`): eliminates cross-core MESI
        // atomic cache-line contention on a process-global `OnceLock<Arc<CoreType>>` under
        // multi-worker parallelism, while `try_with` falls back cleanly during TLS teardown.
        thread_local! {
            static PROP_SENTINEL: Arc<CoreType> = Arc::new(CoreType::Prop);
        }
        let mut run_drop = |sentinel: &Arc<CoreType>| {
            const INLINE_CAP: usize = 16;
            let mut inline: [Option<Arc<CoreType>>; INLINE_CAP] = Default::default();
            let mut sp = 0usize;
            let mut overflow: Vec<Arc<CoreType>> = Vec::new();
            let push = |child: Arc<CoreType>,
                        inline: &mut [Option<Arc<CoreType>>; INLINE_CAP],
                        sp: &mut usize,
                        overflow: &mut Vec<Arc<CoreType>>| {
                if overflow.is_empty() && *sp < INLINE_CAP {
                    inline[*sp] = Some(child);
                    *sp += 1;
                } else {
                    overflow.push(child);
                }
            };
            let peel = |ty: &mut CoreType,
                        inline: &mut [Option<Arc<CoreType>>; INLINE_CAP],
                        sp: &mut usize,
                        overflow: &mut Vec<Arc<CoreType>>| {
                if let CoreType::Arrow(a, b) = ty {
                    if !is_leaf(a) {
                        push(
                            std::mem::replace(a, Arc::clone(sentinel)),
                            inline,
                            sp,
                            overflow,
                        );
                    }
                    if !is_leaf(b) {
                        push(
                            std::mem::replace(b, Arc::clone(sentinel)),
                            inline,
                            sp,
                            overflow,
                        );
                    }
                }
            };

            peel(self, &mut inline, &mut sp, &mut overflow);
            loop {
                let child = if let Some(c) = overflow.pop() {
                    c
                } else if sp > 0 {
                    sp -= 1;
                    match inline[sp].take() {
                        Some(c) => c,
                        None => break,
                    }
                } else {
                    break;
                };
                if let Ok(mut inner) = Arc::try_unwrap(child) {
                    peel(&mut inner, &mut inline, &mut sp, &mut overflow);
                }
            }
        };
        if PROP_SENTINEL
            .try_with(|sentinel| run_drop(sentinel))
            .is_err()
        {
            let fallback = Arc::new(CoreType::Prop);
            run_drop(&fallback);
        }
    }
}

/// Persistent nearest-first lexical binder context (O(1) push, tail, len, clone).
#[derive(Clone, Default)]
pub struct CoreContext {
    head: Option<Arc<ContextNode>>,
}

#[derive(Clone)]
struct ContextNode {
    binder: CoreType,
    tail: Option<Arc<ContextNode>>,
    len: usize,
}

impl Drop for CoreContext {
    fn drop(&mut self) {
        let mut cur = self.head.take();
        while let Some(node) = cur {
            match Arc::try_unwrap(node) {
                Ok(mut inner) => {
                    cur = inner.tail.take();
                }
                Err(_) => break,
            }
        }
    }
}

impl CoreContext {
    #[inline]
    pub fn empty() -> Self {
        Self { head: None }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.head.as_ref().map_or(0, |n| n.len)
    }

    /// Push a new nearest binder (index 0).
    #[inline]
    pub fn push(&self, binder: CoreType) -> Self {
        let len = self.len() + 1;
        Self {
            head: Some(Arc::new(ContextNode {
                binder,
                tail: self.head.clone(),
                len,
            })),
        }
    }

    /// View the nearest binder and the remaining outer context.
    #[inline]
    pub fn uncons(&self) -> Option<(&CoreType, CoreContext)> {
        self.head.as_ref().map(|n| {
            (
                &n.binder,
                CoreContext {
                    head: n.tail.clone(),
                },
            )
        })
    }

    /// Lookup binder type at de Bruijn index (0 = nearest).
    pub fn get(&self, index: usize) -> Option<&CoreType> {
        let mut cur = self.head.as_deref();
        let mut i = index;
        while let Some(node) = cur {
            if i == 0 {
                return Some(&node.binder);
            }
            i -= 1;
            cur = node.tail.as_deref();
        }
        None
    }

    /// Construct from a nearest-first slice.
    pub fn from_nearest_first(types: &[CoreType]) -> Self {
        let mut ctx = Self::empty();
        for ty in types.iter().rev() {
            ctx = ctx.push(ty.clone());
        }
        ctx
    }

    /// Collect into a nearest-first `Vec<CoreType>`.
    pub fn to_vec(&self) -> Vec<CoreType> {
        let mut out = Vec::with_capacity(self.len());
        let mut cur = self.head.as_deref();
        while let Some(node) = cur {
            out.push(node.binder.clone());
            cur = node.tail.as_deref();
        }
        out
    }

    /// Iterate nearest-first.
    pub fn iter(&self) -> CoreContextIter<'_> {
        CoreContextIter {
            cur: self.head.as_deref(),
        }
    }

    /// Drop `count` nearest binders. Returns `None` if `count > self.len()`.
    pub fn drop_prefix(&self, count: usize) -> Option<CoreContext> {
        let mut cur = self.head.as_ref();
        for _ in 0..count {
            cur = cur?.tail.as_ref();
        }
        Some(CoreContext { head: cur.cloned() })
    }

    /// Insert `binder` at depth `depth` (0 = nearest, `len` = outermost).
    pub fn insert_at(&self, depth: usize, binder: CoreType) -> Option<CoreContext> {
        if depth > self.len() {
            return None;
        }
        let mut prefix = Vec::with_capacity(depth);
        let mut cur = self.head.as_ref();
        for _ in 0..depth {
            let node = cur?;
            prefix.push(node.binder.clone());
            cur = node.tail.as_ref();
        }
        let mut result = CoreContext { head: cur.cloned() }.push(binder);
        for ty in prefix.into_iter().rev() {
            result = result.push(ty);
        }
        Some(result)
    }

    /// Iterative, tail-sharing, DAG-memoized metered structural equality check on `CoreContext`.
    pub fn counted_eq_with<E>(
        &self,
        other: &Self,
        charge: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<bool, E> {
        charge()?;
        if self.len() != other.len() {
            return Ok(false);
        }
        let mut a = self.head.as_ref();
        let mut b = other.head.as_ref();
        while let (Some(na), Some(nb)) = (a, b) {
            if Arc::ptr_eq(na, nb) {
                return Ok(true);
            }
            charge()?;
            if !na.binder.counted_eq_with(&nb.binder, charge)? {
                return Ok(false);
            }
            a = na.tail.as_ref();
            b = nb.tail.as_ref();
        }
        Ok(true)
    }
}

pub struct CoreContextIter<'a> {
    cur: Option<&'a ContextNode>,
}

impl CoreContextIter<'_> {
    /// Iterative, budget-sharing debug formatter (`R11-G1-1`, `R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        f.write_str("[")?;
        let mut cur = self.cur;
        let mut first = true;
        while let Some(node) = cur {
            if !first {
                f.write_str(", ")?;
            }
            first = false;
            if *remaining == 0 {
                write!(f, "... ({} more)", node.len)?;
                break;
            }
            *remaining -= 1;
            node.binder.fmt_debug_bounded(f, remaining)?;
            cur = node.tail.as_deref();
        }
        f.write_str("]")
    }
}

impl fmt::Debug for CoreContextIter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

impl<'a> Iterator for CoreContextIter<'a> {
    type Item = &'a CoreType;

    fn next(&mut self) -> Option<Self::Item> {
        let node = self.cur?;
        self.cur = node.tail.as_deref();
        Some(&node.binder)
    }
}

impl PartialEq for CoreContext {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        let mut a = self.head.as_ref();
        let mut b = other.head.as_ref();
        while let (Some(na), Some(nb)) = (a, b) {
            if Arc::ptr_eq(na, nb) {
                return true;
            }
            if na.binder != nb.binder {
                return false;
            }
            a = na.tail.as_ref();
            b = nb.tail.as_ref();
        }
        true
    }
}

impl Eq for CoreContext {}

impl Ord for CoreContext {
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl PartialOrd for CoreContext {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl CoreContext {
    /// Iterative, budget-sharing debug formatter (`R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        self.iter().fmt_debug_bounded(f, remaining)
    }
}

impl fmt::Debug for CoreContext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

/// Signed opaque integer literal (stack-allocated for `i128`, extensible if needed).
/// Ordering matches mathematical integer order.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct OpaqueInt(pub i128);

impl From<i128> for OpaqueInt {
    fn from(v: i128) -> Self {
        Self(v)
    }
}

impl From<i64> for OpaqueInt {
    fn from(v: i64) -> Self {
        Self(i128::from(v))
    }
}

impl From<u64> for OpaqueInt {
    fn from(v: u64) -> Self {
        Self(i128::from(v))
    }
}

/// The complete set-forming primitive inventory.
/// Variant declaration order matches Haskell `CoreIntrinsicTag` derived `Ord`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CoreIntrinsicTag {
    Member,
    Empty,
    PairSet,
    FamilyUnion,
    PowerSet,
    Sep,
    Repl,
    UnivOf,
    ISetLfp,
    GlobalChoice,
    OrderedPair,
    FirstProjection,
    SecondProjection,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnknownCoreIntrinsicCode(pub u8);

impl CoreIntrinsicTag {
    /// Complete intrinsic inventory in stable code order.
    pub const ALL: [CoreIntrinsicTag; 13] = [
        CoreIntrinsicTag::Member,
        CoreIntrinsicTag::Empty,
        CoreIntrinsicTag::PairSet,
        CoreIntrinsicTag::FamilyUnion,
        CoreIntrinsicTag::PowerSet,
        CoreIntrinsicTag::Sep,
        CoreIntrinsicTag::Repl,
        CoreIntrinsicTag::UnivOf,
        CoreIntrinsicTag::ISetLfp,
        CoreIntrinsicTag::GlobalChoice,
        CoreIntrinsicTag::OrderedPair,
        CoreIntrinsicTag::FirstProjection,
        CoreIntrinsicTag::SecondProjection,
    ];

    /// Stable durable byte code matching `Felix.Checking.Core.StableCode`.
    pub const fn code(self) -> u8 {
        match self {
            CoreIntrinsicTag::Member => 0x00,
            CoreIntrinsicTag::Empty => 0x01,
            CoreIntrinsicTag::PairSet => 0x02,
            CoreIntrinsicTag::FamilyUnion => 0x03,
            CoreIntrinsicTag::PowerSet => 0x04,
            CoreIntrinsicTag::Sep => 0x05,
            CoreIntrinsicTag::Repl => 0x06,
            CoreIntrinsicTag::UnivOf => 0x07,
            CoreIntrinsicTag::ISetLfp => 0x08,
            CoreIntrinsicTag::GlobalChoice => 0x09,
            CoreIntrinsicTag::OrderedPair => 0x0a,
            CoreIntrinsicTag::FirstProjection => 0x0b,
            CoreIntrinsicTag::SecondProjection => 0x0c,
        }
    }

    pub const fn from_code(code: u8) -> Result<Self, UnknownCoreIntrinsicCode> {
        match code {
            0x00 => Ok(CoreIntrinsicTag::Member),
            0x01 => Ok(CoreIntrinsicTag::Empty),
            0x02 => Ok(CoreIntrinsicTag::PairSet),
            0x03 => Ok(CoreIntrinsicTag::FamilyUnion),
            0x04 => Ok(CoreIntrinsicTag::PowerSet),
            0x05 => Ok(CoreIntrinsicTag::Sep),
            0x06 => Ok(CoreIntrinsicTag::Repl),
            0x07 => Ok(CoreIntrinsicTag::UnivOf),
            0x08 => Ok(CoreIntrinsicTag::ISetLfp),
            0x09 => Ok(CoreIntrinsicTag::GlobalChoice),
            0x0a => Ok(CoreIntrinsicTag::OrderedPair),
            0x0b => Ok(CoreIntrinsicTag::FirstProjection),
            0x0c => Ok(CoreIntrinsicTag::SecondProjection),
            other => Err(UnknownCoreIntrinsicCode(other)),
        }
    }

    pub fn core_type(self) -> CoreType {
        let s = CoreType::Set;
        let p = CoreType::Prop;
        match self {
            CoreIntrinsicTag::Member => CoreType::arrow(s.clone(), CoreType::arrow(s, p)),
            CoreIntrinsicTag::Empty => s,
            CoreIntrinsicTag::PairSet | CoreIntrinsicTag::OrderedPair => {
                CoreType::arrow(s.clone(), CoreType::arrow(s.clone(), s))
            }
            CoreIntrinsicTag::FamilyUnion
            | CoreIntrinsicTag::PowerSet
            | CoreIntrinsicTag::UnivOf
            | CoreIntrinsicTag::GlobalChoice
            | CoreIntrinsicTag::FirstProjection
            | CoreIntrinsicTag::SecondProjection => CoreType::arrow(s.clone(), s),
            CoreIntrinsicTag::Sep => {
                CoreType::arrow(s.clone(), CoreType::arrow(CoreType::arrow(s.clone(), p), s))
            }
            CoreIntrinsicTag::Repl | CoreIntrinsicTag::ISetLfp => CoreType::arrow(
                s.clone(),
                CoreType::arrow(CoreType::arrow(s.clone(), s.clone()), s),
            ),
        }
    }
}

/// Syntax-independent checked-Core typing failures.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoreCheckError {
    UnknownCoreGlobal,
    UnboundCoreIndex(usize),
    AppliedNonFunction(CoreType),
    ApplicationArgumentTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    ImplicationOperandTypeMismatch(CoreType),
    EqualityOperandTypeMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    QuantifierBodyTypeMismatch(CoreType),
    ExpectedCoreType {
        expected: CoreType,
        actual: CoreType,
    },
    InconsistentGlobalTyping {
        expected: CoreType,
        actual: CoreType,
    },
    StructuralLimitExceeded,
}

/// Failure from a policy-free counted Core operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CountedCoreFailure<E> {
    StructuralWorkExhausted,
    OperationFailed(E),
}

impl<E> CountedCoreFailure<E> {
    pub fn map_error<F, E2>(self, f: F) -> CountedCoreFailure<E2>
    where
        F: FnOnce(E) -> E2,
    {
        match self {
            CountedCoreFailure::StructuralWorkExhausted => {
                CountedCoreFailure::StructuralWorkExhausted
            }
            CountedCoreFailure::OperationFailed(e) => CountedCoreFailure::OperationFailed(f(e)),
        }
    }
}

impl CountedCoreFailure<std::convert::Infallible> {
    pub fn widen<E>(self) -> CountedCoreFailure<E> {
        match self {
            CountedCoreFailure::StructuralWorkExhausted => {
                CountedCoreFailure::StructuralWorkExhausted
            }
            CountedCoreFailure::OperationFailed(never) => match never {},
        }
    }
}

#[inline]
pub fn consume_core_structural_work<E>(remaining: u64) -> Result<u64, CountedCoreFailure<E>> {
    if remaining == 0 {
        Err(CountedCoreFailure::StructuralWorkExhausted)
    } else {
        Ok(remaining - 1)
    }
}

#[cfg(test)]
mod r17_types_tests {
    use super::*;
    use std::cell::RefCell;

    #[test]
    fn type_dag_budget_counts_each_node_once_including_the_root() {
        let shared = Arc::new(CoreType::arrow(CoreType::Set, CoreType::Prop));
        let dag = CoreType::Arrow(shared.clone(), shared);
        for (ty, expected) in [
            (CoreType::Set, 1),
            (CoreType::Prop, 1),
            (CoreType::arrow(CoreType::Set, CoreType::Set), 3),
            (dag, 4),
        ] {
            let check = |mut remaining: usize| {
                ty.charge_dag_nodes(&mut || {
                    remaining = remaining.checked_sub(1).ok_or(())?;
                    Ok(())
                })?;
                Ok(remaining)
            };
            assert_eq!(check(expected), Ok(0));
            assert_eq!(check(expected - 1), Err(()));
        }
    }

    #[test]
    fn r17_g1_core_type_drop_during_tls_teardown() {
        thread_local! {
            static CACHED: RefCell<Option<CoreType>> = const { RefCell::new(None) };
        }
        std::thread::spawn(|| {
            let nested = || {
                CoreType::arrow(
                    CoreType::arrow(CoreType::Set, CoreType::Prop),
                    CoreType::Set,
                )
            };
            // Register CACHED TLS destructor before PROP_SENTINEL is initialized, so LIFO
            // thread teardown destroys PROP_SENTINEL before CACHED drops its nested CoreType.
            CACHED.with(|c| *c.borrow_mut() = Some(nested()));
            drop(nested());
        })
        .join()
        .expect("R17-G1-P2: dropping nested CoreType during TLS teardown must not panic");
    }
}
