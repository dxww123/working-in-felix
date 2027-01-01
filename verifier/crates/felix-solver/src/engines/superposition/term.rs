//! First-order term, atom, literal, substitution, and symbol table representations
//! for the pure-Rust superposition engine (adapted from `mrs-core`).
//!
//! Supports:
//! - Original first-order function & predicate symbols from `ref_ctx`
//! - Fresh Skolem functions (`SymKind::Skolem`) with exact `ProtoTerm` templates for
//!   choice-free Drinker's Paradox kernel reconstruction
//! - Fresh Tseitin / Plaisted-Greenbaum definition predicates (`SymKind::TseitinDef`)
//!   that expand directly to their defining proposition in `felix-kernel`

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
use felix_kernel::ProofContext;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) struct SymId(pub u32);

pub(super) const SORT_SET: u16 = 0;
pub(super) const SORT_PROP: u16 = 1;
const VAR_ID_BITS: u32 = 24;
const RIGID_VAR_BIT: u32 = 1 << (VAR_ID_BITS - 1);
pub(super) const VAR_ID_MASK: u32 = RIGID_VAR_BIT - 1;
const MAX_SORTS: usize = (1 << (32 - VAR_ID_BITS)) - 1;

/// Many-sorted variable identifier: low 23 bits store variable index (`0..8_388_607`),
/// bit 23 marks an opened rigid binder inside `reconstruct_clausal` (`AvatarSplit`),
/// and high 8 bits store `SortId` (`0 = CoreType::Set`, so pure FOF `VarId(i)` is bit-identical).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) struct VarId(pub u32);

impl VarId {
    #[inline]
    pub(super) fn new(index: u32, sort: u16) -> Self {
        debug_assert!(index <= VAR_ID_MASK && (sort as usize) <= MAX_SORTS);
        Self(((sort as u32) << VAR_ID_BITS) | (index & VAR_ID_MASK))
    }

    #[inline]
    pub(super) fn rigid_binder(level: u32, sort: u16) -> Self {
        debug_assert!(level <= VAR_ID_MASK && (sort as usize) <= MAX_SORTS);
        Self(((sort as u32) << VAR_ID_BITS) | RIGID_VAR_BIT | (level & VAR_ID_MASK))
    }

    #[inline]
    pub(super) fn is_rigid_binder(self) -> bool {
        (self.0 & RIGID_VAR_BIT) != 0
    }

    #[inline]
    pub(super) fn index(self) -> u32 {
        self.0 & VAR_ID_MASK
    }

    #[inline]
    pub(super) fn sort(self) -> u16 {
        (self.0 >> VAR_ID_BITS) as u16
    }

    #[inline]
    pub(super) fn rename(self, offset: u32) -> Self {
        debug_assert!(!self.is_rigid_binder());
        Self::new(self.index() + offset, self.sort())
    }
}

/// Constructive zero-choice closed inhabitant for every Felix `CoreType`:
/// `Set ↦ ∅`, `Prop ↦ ⊤`, `Arrow(A, B) ↦ λ_:A. default(B)`.
pub(super) fn default_inhabitant<G>(ty: &CoreType) -> CanonicalTerm<G> {
    match ty {
        CoreType::Set => CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        CoreType::Prop => CanonicalTerm::Truth,
        CoreType::Arrow(dom, cod) => {
            CanonicalTerm::Lam(dom.as_ref().clone(), Arc::new(default_inhabitant(cod)))
        }
    }
}

/// Return the sort ID of `term` using `sym_sorts` (empty slice = single-sorted pure `Set`).
#[inline]
pub(super) fn term_sort(term: &FoTerm, sym_sorts: &[u16]) -> u16 {
    match term {
        FoTerm::Var(v) => v.sort(),
        FoTerm::App(sym, _) => sym_sorts.get(sym.0 as usize).copied().unwrap_or(SORT_SET),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) struct ClauseId(pub u32);

#[derive(Debug)]
struct FoArgsFixed<const N: usize> {
    hash: u64,
    weight: u32,
    max_var_plus_one: u32,
    max_depth: u16,
    items: [FoTerm; N],
}

#[derive(Debug)]
struct FoArgsMany {
    hash: u64,
    weight: u32,
    max_var_plus_one: u32,
    max_depth: u16,
    items: Box<[FoTerm]>,
}

#[derive(Clone, Debug)]
enum FoArgsRepr {
    Empty,
    One(Arc<FoArgsFixed<1>>),
    Two(Arc<FoArgsFixed<2>>),
    Three(Arc<FoArgsFixed<3>>),
    Many(Arc<FoArgsMany>),
}

#[inline]
fn mix_u64(acc: u64, x: u64) -> u64 {
    (acc ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(27)
}

#[inline]
fn compute_args_meta(items: &[FoTerm]) -> (u64, u32, u32, u16) {
    let mut hash = mix_u64(0xCBF2_9CE4_8422_2325, items.len() as u64);
    let mut weight = 0u32;
    let mut max_v = 0u32;
    let mut max_d = 0u16;
    for item in items {
        hash = mix_u64(hash, item.fast_hash());
        weight = weight.saturating_add(item.weight_u32());
        max_v = max_v.max(item.max_var_plus_one());
        max_d = max_d.max(item.height_u16());
    }
    (hash, weight, max_v, max_d)
}

/// Structurally shared, immutable argument list for `FoTerm::App` and `FoAtom::Pred`.
///
/// - Zero-arity constants use `Empty` (zero heap allocations).
/// - Arity 1, 2, 3 use a single flat `Arc<FoArgsFixed<N>>` allocation (no inner `Vec`/`Box`).
/// - Caches deterministic structural `hash`, total `weight`, `max_var_plus_one` (`0` iff ground),
///   and `max_depth`, giving O(1) `clone`, `weight`, `is_ground`, `max_var`, `height`, `Hash`,
///   and `ptr_eq` fast paths with zero `unsafe`.
#[derive(Clone, Debug)]
pub(super) struct FoArgs(FoArgsRepr);

impl FoArgs {
    pub(super) const EMPTY: Self = Self(FoArgsRepr::Empty);

    #[inline]
    pub(super) fn one(a0: FoTerm) -> Self {
        let items = [a0];
        let (hash, weight, max_var_plus_one, max_depth) = compute_args_meta(&items);
        Self(FoArgsRepr::One(Arc::new(FoArgsFixed {
            hash,
            weight,
            max_var_plus_one,
            max_depth,
            items,
        })))
    }

    #[inline]
    pub(super) fn two(a0: FoTerm, a1: FoTerm) -> Self {
        let items = [a0, a1];
        let (hash, weight, max_var_plus_one, max_depth) = compute_args_meta(&items);
        Self(FoArgsRepr::Two(Arc::new(FoArgsFixed {
            hash,
            weight,
            max_var_plus_one,
            max_depth,
            items,
        })))
    }

    #[inline]
    pub(super) fn three(a0: FoTerm, a1: FoTerm, a2: FoTerm) -> Self {
        let items = [a0, a1, a2];
        let (hash, weight, max_var_plus_one, max_depth) = compute_args_meta(&items);
        Self(FoArgsRepr::Three(Arc::new(FoArgsFixed {
            hash,
            weight,
            max_var_plus_one,
            max_depth,
            items,
        })))
    }

    #[inline]
    pub(super) fn from_vec(mut v: Vec<FoTerm>) -> Self {
        match v.len() {
            0 => Self::EMPTY,
            1 => Self::one(v.pop().unwrap()),
            2 => {
                let a1 = v.pop().unwrap();
                let a0 = v.pop().unwrap();
                Self::two(a0, a1)
            }
            3 => {
                let a2 = v.pop().unwrap();
                let a1 = v.pop().unwrap();
                let a0 = v.pop().unwrap();
                Self::three(a0, a1, a2)
            }
            _ => {
                let items: Box<[FoTerm]> = v.into_boxed_slice();
                let (hash, weight, max_var_plus_one, max_depth) = compute_args_meta(&items);
                Self(FoArgsRepr::Many(Arc::new(FoArgsMany {
                    hash,
                    weight,
                    max_var_plus_one,
                    max_depth,
                    items,
                })))
            }
        }
    }

    #[inline]
    pub(super) fn as_slice(&self) -> &[FoTerm] {
        match &self.0 {
            FoArgsRepr::Empty => &[],
            FoArgsRepr::One(a) => &a.items,
            FoArgsRepr::Two(a) => &a.items,
            FoArgsRepr::Three(a) => &a.items,
            FoArgsRepr::Many(a) => &a.items,
        }
    }

    #[inline]
    pub(super) fn cached_hash(&self) -> u64 {
        match &self.0 {
            FoArgsRepr::Empty => 0,
            FoArgsRepr::One(a) => a.hash,
            FoArgsRepr::Two(a) => a.hash,
            FoArgsRepr::Three(a) => a.hash,
            FoArgsRepr::Many(a) => a.hash,
        }
    }

    #[inline]
    pub(super) fn cached_weight(&self) -> u32 {
        match &self.0 {
            FoArgsRepr::Empty => 0,
            FoArgsRepr::One(a) => a.weight,
            FoArgsRepr::Two(a) => a.weight,
            FoArgsRepr::Three(a) => a.weight,
            FoArgsRepr::Many(a) => a.weight,
        }
    }

    #[inline]
    pub(super) fn max_var_plus_one(&self) -> u32 {
        match &self.0 {
            FoArgsRepr::Empty => 0,
            FoArgsRepr::One(a) => a.max_var_plus_one,
            FoArgsRepr::Two(a) => a.max_var_plus_one,
            FoArgsRepr::Three(a) => a.max_var_plus_one,
            FoArgsRepr::Many(a) => a.max_var_plus_one,
        }
    }

    #[inline]
    pub(super) fn max_depth(&self) -> u16 {
        match &self.0 {
            FoArgsRepr::Empty => 0,
            FoArgsRepr::One(a) => a.max_depth,
            FoArgsRepr::Two(a) => a.max_depth,
            FoArgsRepr::Three(a) => a.max_depth,
            FoArgsRepr::Many(a) => a.max_depth,
        }
    }

    #[inline]
    pub(super) fn is_ground(&self) -> bool {
        self.max_var_plus_one() == 0
    }

    #[inline]
    pub(super) fn max_var(&self) -> Option<u32> {
        self.max_var_plus_one().checked_sub(1)
    }

    #[inline]
    pub(super) fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (FoArgsRepr::Empty, FoArgsRepr::Empty) => true,
            (FoArgsRepr::One(a), FoArgsRepr::One(b)) => Arc::ptr_eq(a, b),
            (FoArgsRepr::Two(a), FoArgsRepr::Two(b)) => Arc::ptr_eq(a, b),
            (FoArgsRepr::Three(a), FoArgsRepr::Three(b)) => Arc::ptr_eq(a, b),
            (FoArgsRepr::Many(a), FoArgsRepr::Many(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    #[inline]
    pub(super) fn with_replaced(&self, idx: usize, new_val: FoTerm) -> Self {
        match &self.0 {
            FoArgsRepr::One(_) => Self::one(new_val),
            FoArgsRepr::Two(a) => {
                if idx == 0 {
                    Self::two(new_val, a.items[1].clone())
                } else {
                    Self::two(a.items[0].clone(), new_val)
                }
            }
            FoArgsRepr::Three(a) => match idx {
                0 => Self::three(new_val, a.items[1].clone(), a.items[2].clone()),
                1 => Self::three(a.items[0].clone(), new_val, a.items[2].clone()),
                _ => Self::three(a.items[0].clone(), a.items[1].clone(), new_val),
            },
            FoArgsRepr::Many(a) => {
                let mut v = a.items.to_vec();
                v[idx] = new_val;
                Self::from_vec(v)
            }
            FoArgsRepr::Empty => Self::EMPTY,
        }
    }

    #[inline]
    pub(super) fn map_terms_cow(&self, mut f: impl FnMut(&FoTerm) -> FoTerm) -> Self {
        self.try_map_terms_cow(|t| Some(f(t)))
            .expect("infallible argument mapping")
    }

    #[inline]
    fn try_map_terms_cow(&self, mut f: impl FnMut(&FoTerm) -> Option<FoTerm>) -> Option<Self> {
        Some(match &self.0 {
            FoArgsRepr::Empty => Self::EMPTY,
            FoArgsRepr::One(a) => {
                let n0 = f(&a.items[0])?;
                if n0.ptr_eq(&a.items[0]) {
                    self.clone()
                } else {
                    Self::one(n0)
                }
            }
            FoArgsRepr::Two(a) => {
                let n0 = f(&a.items[0])?;
                let n1 = f(&a.items[1])?;
                if n0.ptr_eq(&a.items[0]) && n1.ptr_eq(&a.items[1]) {
                    self.clone()
                } else {
                    Self::two(n0, n1)
                }
            }
            FoArgsRepr::Three(a) => {
                let n0 = f(&a.items[0])?;
                let n1 = f(&a.items[1])?;
                let n2 = f(&a.items[2])?;
                if n0.ptr_eq(&a.items[0]) && n1.ptr_eq(&a.items[1]) && n2.ptr_eq(&a.items[2]) {
                    self.clone()
                } else {
                    Self::three(n0, n1, n2)
                }
            }
            FoArgsRepr::Many(a) => {
                for (i, item) in a.items.iter().enumerate() {
                    let mapped = f(item)?;
                    if !mapped.ptr_eq(item) {
                        let mut v = Vec::with_capacity(a.items.len());
                        v.extend_from_slice(&a.items[..i]);
                        v.push(mapped);
                        for rest in &a.items[i + 1..] {
                            v.push(f(rest)?);
                        }
                        return Some(Self::from_vec(v));
                    }
                }
                self.clone()
            }
        })
    }
}

impl Default for FoArgs {
    #[inline]
    fn default() -> Self {
        Self::EMPTY
    }
}

impl std::ops::Deref for FoArgs {
    type Target = [FoTerm];
    #[inline]
    fn deref(&self) -> &[FoTerm] {
        self.as_slice()
    }
}

impl AsRef<[FoTerm]> for FoArgs {
    #[inline]
    fn as_ref(&self) -> &[FoTerm] {
        self.as_slice()
    }
}

impl PartialEq for FoArgs {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.ptr_eq(other) {
            return true;
        }
        if self.cached_hash() != other.cached_hash()
            || self.cached_weight() != other.cached_weight()
            || self.max_var_plus_one() != other.max_var_plus_one()
        {
            return false;
        }
        self.as_slice() == other.as_slice()
    }
}

impl Eq for FoArgs {}

impl PartialOrd for FoArgs {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FoArgs {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.ptr_eq(other) {
            return std::cmp::Ordering::Equal;
        }
        self.as_slice().cmp(other.as_slice())
    }
}

impl std::hash::Hash for FoArgs {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.cached_hash().hash(state);
    }
}

impl From<Vec<FoTerm>> for FoArgs {
    #[inline]
    fn from(v: Vec<FoTerm>) -> Self {
        Self::from_vec(v)
    }
}

impl From<&[FoTerm]> for FoArgs {
    #[inline]
    fn from(slice: &[FoTerm]) -> Self {
        match slice {
            [] => Self::EMPTY,
            [a0] => Self::one(a0.clone()),
            [a0, a1] => Self::two(a0.clone(), a1.clone()),
            [a0, a1, a2] => Self::three(a0.clone(), a1.clone(), a2.clone()),
            other => Self::from_vec(other.to_vec()),
        }
    }
}

impl From<[FoTerm; 0]> for FoArgs {
    #[inline]
    fn from(_: [FoTerm; 0]) -> Self {
        Self::EMPTY
    }
}

impl From<[FoTerm; 1]> for FoArgs {
    #[inline]
    fn from([a0]: [FoTerm; 1]) -> Self {
        Self::one(a0)
    }
}

impl From<[FoTerm; 2]> for FoArgs {
    #[inline]
    fn from([a0, a1]: [FoTerm; 2]) -> Self {
        Self::two(a0, a1)
    }
}

impl From<[FoTerm; 3]> for FoArgs {
    #[inline]
    fn from([a0, a1, a2]: [FoTerm; 3]) -> Self {
        Self::three(a0, a1, a2)
    }
}

impl FromIterator<FoTerm> for FoArgs {
    #[inline]
    fn from_iter<I: IntoIterator<Item = FoTerm>>(iter: I) -> Self {
        let mut it = iter.into_iter();
        let Some(a0) = it.next() else {
            return Self::EMPTY;
        };
        let Some(a1) = it.next() else {
            return Self::one(a0);
        };
        let Some(a2) = it.next() else {
            return Self::two(a0, a1);
        };
        let Some(a3) = it.next() else {
            return Self::three(a0, a1, a2);
        };
        let (lo, _) = it.size_hint();
        let mut v = Vec::with_capacity(4 + lo);
        v.push(a0);
        v.push(a1);
        v.push(a2);
        v.push(a3);
        v.extend(it);
        Self::from_vec(v)
    }
}

impl<'a> IntoIterator for &'a FoArgs {
    type Item = &'a FoTerm;
    type IntoIter = std::slice::Iter<'a, FoTerm>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) enum FoTerm {
    Var(VarId),
    App(SymId, FoArgs),
}

impl FoTerm {
    #[inline]
    pub(super) fn app(sym: SymId, args: impl Into<FoArgs>) -> Self {
        Self::App(sym, args.into())
    }

    #[inline]
    pub(super) fn constant(sym: SymId) -> Self {
        Self::App(sym, FoArgs::EMPTY)
    }

    #[inline]
    pub(super) fn ptr_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Var(a), Self::Var(b)) => a == b,
            (Self::App(f, a), Self::App(g, b)) => f == g && a.ptr_eq(b),
            _ => false,
        }
    }

    #[inline]
    pub(super) fn fast_hash(&self) -> u64 {
        match self {
            Self::Var(v) => mix_u64(0x517C_C1B7_2722_0A95, u64::from(v.0)),
            Self::App(sym, args) => {
                mix_u64(u64::from(sym.0) ^ 0xA24B_AED4_963E_E407, args.cached_hash())
            }
        }
    }

    #[inline]
    pub(super) fn weight_u32(&self) -> u32 {
        match self {
            Self::Var(_) => 1,
            Self::App(_, args) => args.cached_weight().saturating_add(1),
        }
    }

    #[inline]
    pub(super) fn max_var_plus_one(&self) -> u32 {
        match self {
            Self::Var(v) => v.index() + 1,
            Self::App(_, args) => args.max_var_plus_one(),
        }
    }

    #[inline]
    pub(super) fn height_u16(&self) -> u16 {
        match self {
            Self::Var(_) => 0,
            Self::App(_, args) => {
                if args.is_empty() {
                    0
                } else {
                    args.max_depth().saturating_add(1)
                }
            }
        }
    }

    #[inline]
    pub(super) fn height(&self) -> usize {
        usize::from(self.height_u16())
    }

    #[inline]
    pub(super) fn head_sym(&self) -> Option<SymId> {
        match self {
            Self::App(f, _) => Some(*f),
            Self::Var(_) => None,
        }
    }

    #[inline]
    pub(super) fn weight(&self) -> usize {
        self.weight_u32() as usize
    }

    #[inline]
    pub(super) fn is_ground(&self) -> bool {
        self.max_var_plus_one() == 0
    }

    pub(super) fn contains_var(&self, v: VarId) -> bool {
        if self.max_var_plus_one() <= v.index() {
            return false;
        }
        match self {
            Self::Var(x) => *x == v,
            Self::App(_, args) => args.iter().any(|a| a.contains_var(v)),
        }
    }

    pub(super) fn collect_vars(&self, out: &mut BTreeSet<VarId>) {
        if self.is_ground() {
            return;
        }
        match self {
            Self::Var(v) => {
                out.insert(*v);
            }
            Self::App(_, args) => {
                for a in args {
                    a.collect_vars(out);
                }
            }
        }
    }

    pub(super) fn rename(&self, offset: u32) -> Self {
        if offset == 0 || self.is_ground() {
            return self.clone();
        }
        match self {
            Self::Var(v) => Self::Var(v.rename(offset)),
            Self::App(f, args) => Self::App(*f, args.map_terms_cow(|a| a.rename(offset))),
        }
    }

    /// Replace the subterm at `pos` (argument index path) with `replacement`.
    pub(super) fn replace_at(&self, pos: &[usize], replacement: &FoTerm) -> Option<FoTerm> {
        if pos.is_empty() {
            return Some(replacement.clone());
        }
        match self {
            Self::Var(_) => None,
            Self::App(f, args) => {
                let idx = pos[0];
                if idx >= args.len() {
                    return None;
                }
                let updated = args[idx].replace_at(&pos[1..], replacement)?;
                Some(Self::App(*f, args.with_replaced(idx, updated)))
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) enum FoAtom {
    Pred(SymId, FoArgs),
    Eq(FoTerm, FoTerm),
}

impl FoAtom {
    #[inline]
    pub(super) fn pred(sym: SymId, args: impl Into<FoArgs>) -> Self {
        Self::Pred(sym, args.into())
    }

    #[inline]
    pub(super) fn weight(&self) -> usize {
        match self {
            Self::Pred(_, args) => 1 + args.cached_weight() as usize,
            Self::Eq(l, r) => 1 + l.weight() + r.weight(),
        }
    }

    pub(super) fn collect_vars(&self, out: &mut BTreeSet<VarId>) {
        match self {
            Self::Pred(_, args) => {
                if args.is_ground() {
                    return;
                }
                for a in args {
                    a.collect_vars(out);
                }
            }
            Self::Eq(l, r) => {
                l.collect_vars(out);
                r.collect_vars(out);
            }
        }
    }

    #[inline]
    pub(super) fn max_var(&self) -> Option<u32> {
        match self {
            Self::Pred(_, args) => args.max_var(),
            Self::Eq(l, r) => l.max_var_plus_one().max(r.max_var_plus_one()).checked_sub(1),
        }
    }

    pub(super) fn rename(&self, offset: u32) -> Self {
        if offset == 0 || self.is_ground() {
            return self.clone();
        }
        match self {
            Self::Pred(p, args) => Self::Pred(*p, args.map_terms_cow(|a| a.rename(offset))),
            Self::Eq(l, r) => Self::Eq(l.rename(offset), r.rename(offset)),
        }
    }

    /// Position inside an atom: `(arg_index, term_path)`.
    /// For `Pred(p, args)`: `arg_index < args.len()`.
    /// For `Eq(l, r)`: `arg_index = 0` for `l`, `1` for `r`.
    pub(super) fn replace_at(
        &self,
        arg_index: usize,
        path: &[usize],
        replacement: &FoTerm,
    ) -> Option<FoAtom> {
        match self {
            Self::Pred(p, args) => {
                if arg_index >= args.len() {
                    return None;
                }
                let updated = args[arg_index].replace_at(path, replacement)?;
                Some(Self::Pred(*p, args.with_replaced(arg_index, updated)))
            }
            Self::Eq(l, r) => match arg_index {
                0 => Some(Self::Eq(l.replace_at(path, replacement)?, r.clone())),
                1 => Some(Self::Eq(l.clone(), r.replace_at(path, replacement)?)),
                _ => None,
            },
        }
    }

    #[inline]
    pub(super) fn is_ground(&self) -> bool {
        match self {
            Self::Pred(_, args) => args.is_ground(),
            Self::Eq(l, r) => l.is_ground() && r.is_ground(),
        }
    }

    pub(super) fn eq_mod_symm(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Pred(p1, a1), Self::Pred(p2, a2)) => p1 == p2 && a1 == a2,
            (Self::Eq(l1, r1), Self::Eq(l2, r2)) => {
                (l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)
            }
            _ => false,
        }
    }

    pub(super) fn canonical_eq_key(&self) -> Self {
        match self {
            Self::Eq(l, r) if r < l => Self::Eq(r.clone(), l.clone()),
            other => other.clone(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) struct FoLit {
    pub positive: bool,
    pub atom: FoAtom,
}

impl FoLit {
    pub(super) fn neg(atom: FoAtom) -> Self {
        Self {
            positive: false,
            atom,
        }
    }

    pub(super) fn weight(&self) -> usize {
        self.atom.weight()
    }

    pub(super) fn collect_vars(&self, out: &mut BTreeSet<VarId>) {
        self.atom.collect_vars(out);
    }

    pub(super) fn max_var(&self) -> Option<u32> {
        self.atom.max_var()
    }

    pub(super) fn rename(&self, offset: u32) -> Self {
        Self {
            positive: self.positive,
            atom: self.atom.rename(offset),
        }
    }

    pub(super) fn is_eq_tautology(&self) -> bool {
        self.positive && matches!(&self.atom, FoAtom::Eq(l, r) if l == r)
    }

    pub(super) fn canonical_key(&self) -> Self {
        Self {
            positive: self.positive,
            atom: self.atom.canonical_eq_key(),
        }
    }
}

/// Compact pure-`std` deterministic substitution over `VarId`.
///
/// Most unifiers and matchers bind 1–6 variables; storing bindings in a flat
/// `Vec<(VarId, FoTerm)>` avoids `BTreeMap` node allocations on the hot path.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct FoSubst {
    pub bindings: Vec<(VarId, FoTerm)>,
}

impl FoSubst {
    pub(super) fn new() -> Self {
        Self {
            bindings: Vec::new(),
        }
    }

    pub(super) fn get(&self, v: VarId) -> Option<&FoTerm> {
        for (k, t) in &self.bindings {
            if *k == v {
                return Some(t);
            }
        }
        None
    }

    pub(super) fn bind(&mut self, v: VarId, t: FoTerm) {
        for (k, slot) in &mut self.bindings {
            if *k == v {
                *slot = t;
                return;
            }
        }
        self.bindings.push((v, t));
    }

    pub(super) fn shift_keys(&mut self, offset: u32) {
        if offset == 0 {
            return;
        }
        for (k, _) in &mut self.bindings {
            *k = k.rename(offset);
        }
    }

    /// Simultaneous (single-pass) application of this substitution.
    pub(super) fn apply_term(&self, term: &FoTerm) -> FoTerm {
        if self.bindings.is_empty() || term.is_ground() {
            return term.clone();
        }
        match term {
            FoTerm::Var(v) => self.get(*v).cloned().unwrap_or(FoTerm::Var(*v)),
            FoTerm::App(f, args) => FoTerm::App(*f, args.map_terms_cow(|a| self.apply_term(a))),
        }
    }

    pub(super) fn apply_atom(&self, atom: &FoAtom) -> FoAtom {
        if self.bindings.is_empty() || atom.is_ground() {
            return atom.clone();
        }
        match atom {
            FoAtom::Pred(p, args) => FoAtom::Pred(*p, args.map_terms_cow(|a| self.apply_term(a))),
            FoAtom::Eq(l, r) => FoAtom::Eq(self.apply_term(l), self.apply_term(r)),
        }
    }

    pub(super) fn apply_lit(&self, lit: &FoLit) -> FoLit {
        if self.bindings.is_empty() {
            return lit.clone();
        }
        FoLit {
            positive: lit.positive,
            atom: self.apply_atom(&lit.atom),
        }
    }

    /// Consume a candidate MGU. Only a fully acyclic, normalized substitution
    /// may be returned. One-way matchers still apply substitutions simultaneously.
    pub(super) fn normalized(mut self) -> Option<Self> {
        if self.bindings.is_empty() {
            return Some(self);
        }
        self.bindings.sort_unstable_by_key(|(v, _)| *v);
        if self.bindings.windows(2).any(|p| p[0].0 == p[1].0) {
            return None;
        }
        let len = self.bindings.len();
        // Keep the common case allocation-free. A variable's number need not
        // fit an array index, so look it up in the sorted bindings instead.
        let mut inline = [Visit::Fresh; 8];
        let mut extra;
        let state = if len <= inline.len() {
            &mut inline[..len]
        } else {
            extra = vec![Visit::Fresh; len];
            &mut extra[..]
        };
        let mut resolver = Resolver {
            bindings: &mut self.bindings,
            state,
            remaining: crate::SolverBudget::default().max_work,
        };
        for i in 0..len {
            resolver.resolve(i, 1)?;
        }
        Some(self)
    }
}

/// A single chain cannot exceed this many substitutions. Bound expansion
/// depth too, since the resulting first-order trees are cloned recursively.
pub(super) const MAX_SUBSTITUTION_DEPTH: usize = 256;

#[derive(Clone, Copy)]
enum Visit {
    Fresh,
    Active,
    Done { size: usize, depth: usize },
}

struct Resolver<'a> {
    bindings: &'a mut [(VarId, FoTerm)],
    state: &'a mut [Visit],
    // A single MGU is materialized outside the search loop. Cap its output
    // by one ordinary solver work allowance, including every cloned subtree.
    remaining: usize,
}

impl Resolver<'_> {
    fn resolve(&mut self, i: usize, depth: usize) -> Option<(usize, usize)> {
        match self.state[i] {
            Visit::Active => return None,
            Visit::Done { size, depth } => return Some((size, depth)),
            Visit::Fresh => {}
        }
        self.state[i] = Visit::Active;
        let (key, term) = &mut self.bindings[i];
        let mut term = std::mem::replace(term, FoTerm::Var(*key));
        // Resolving a dependency can also spend work on its own binding.
        // Only the materialized subtree contributes to this binding's size.
        let (size, height) = self.expand(&mut term, depth)?;
        self.bindings[i].1 = term;
        self.state[i] = Visit::Done {
            size,
            depth: height,
        };
        Some((size, height))
    }

    /// Depth includes aliases, so meeting the limit cannot depend on whether
    /// the referred binding happened to be visited earlier.
    fn expand(&mut self, term: &mut FoTerm, depth: usize) -> Option<(usize, usize)> {
        let slack = MAX_SUBSTITUTION_DEPTH.checked_sub(depth)?;
        if term.is_ground() {
            let size = term.weight();
            let height = term.height();
            if height > slack {
                return None;
            }
            self.remaining = self.remaining.checked_sub(size)?;
            return Some((size, height));
        }
        if let FoTerm::Var(v) = term {
            if let Ok(i) = self.bindings.binary_search_by_key(v, |(key, _)| *key) {
                let (size, height) = self.resolve(i, depth + 1)?;
                if height + 1 > slack {
                    return None;
                }
                self.remaining = self.remaining.checked_sub(size)?;
                *term = self.bindings[i].1.clone();
                return Some((size, height + 1));
            }
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let (mut size, mut height) = (1, 0);
        if let FoTerm::App(_, args) = term {
            *args = args.try_map_terms_cow(|arg| {
                let mut child = arg.clone();
                let (nodes, child_height) = self.expand(&mut child, depth + 1)?;
                size += nodes;
                height = height.max(1 + child_height);
                Some(child)
            })?;
        }
        Some((size, height))
    }
}

/// Parameterized `CanonicalTerm<G>` template used by Skolem bodies and Tseitin definitions.
///
/// - `Param(i)`: `i`-th argument of the Skolem/Tseitin symbol (`0..arity`).
/// - `LocalBound(idx)`: de Bruijn variable bound INSIDE this template
///   (for a Skolem body, `LocalBound(0)` at depth 0 is the Skolemized variable `x`).
/// - `AmbientBound(idx)`: ambient binder of `ref_ctx` (`0..ref_ctx.types().len()`),
///   automatically shifted when instantiated inside an extended Skolem context.
/// - `Closed(t)`: closed leaf (`Global`, `Intrinsic`, `OpaqueInteger`, `LogicalSelect`,
///   `Truth`, `Falsum`).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum ProtoTerm<G: Ord> {
    Param(usize),
    LocalBound(usize),
    AmbientBound(usize),
    Closed(CanonicalTerm<G>),
    App(Arc<ProtoTerm<G>>, Arc<ProtoTerm<G>>),
    Lam(CoreType, Arc<ProtoTerm<G>>),
    Not(Arc<ProtoTerm<G>>),
    And(Arc<ProtoTerm<G>>, Arc<ProtoTerm<G>>),
    Or(Arc<ProtoTerm<G>>, Arc<ProtoTerm<G>>),
    Imp(Arc<ProtoTerm<G>>, Arc<ProtoTerm<G>>),
    Eq(CoreType, Arc<ProtoTerm<G>>, Arc<ProtoTerm<G>>),
    Forall(CoreType, Arc<ProtoTerm<G>>),
    Exists(CoreType, Arc<ProtoTerm<G>>),
}

impl<G: Clone + Ord> ProtoTerm<G> {
    /// Convert a `CanonicalTerm` living in `ref_ctx` (at binder depth `local_d`) into a
    /// `ProtoTerm`, mapping local binders `< local_d` to `LocalBound` and ambient binders
    /// `>= local_d` to `AmbientBound(i - local_d)`.
    pub(super) fn from_ref_ctx_term(term: &CanonicalTerm<G>, local_d: usize) -> Self {
        match term {
            CanonicalTerm::Bound(i) if *i < local_d => Self::LocalBound(*i),
            CanonicalTerm::Bound(i) => Self::AmbientBound(*i - local_d),
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => Self::Closed(term.clone()),
            CanonicalTerm::App(a, b) => Self::App(
                Arc::new(Self::from_ref_ctx_term(a, local_d)),
                Arc::new(Self::from_ref_ctx_term(b, local_d)),
            ),
            CanonicalTerm::Not(a) => Self::Not(Arc::new(Self::from_ref_ctx_term(a, local_d))),
            CanonicalTerm::And(a, b) => Self::And(
                Arc::new(Self::from_ref_ctx_term(a, local_d)),
                Arc::new(Self::from_ref_ctx_term(b, local_d)),
            ),
            CanonicalTerm::Or(a, b) => Self::Or(
                Arc::new(Self::from_ref_ctx_term(a, local_d)),
                Arc::new(Self::from_ref_ctx_term(b, local_d)),
            ),
            CanonicalTerm::Imp(a, b) => Self::Imp(
                Arc::new(Self::from_ref_ctx_term(a, local_d)),
                Arc::new(Self::from_ref_ctx_term(b, local_d)),
            ),
            CanonicalTerm::Eq(ty, a, b) => Self::Eq(
                ty.clone(),
                Arc::new(Self::from_ref_ctx_term(a, local_d)),
                Arc::new(Self::from_ref_ctx_term(b, local_d)),
            ),
            CanonicalTerm::Lam(ty, b) => {
                Self::Lam(ty.clone(), Arc::new(Self::from_ref_ctx_term(b, local_d + 1)))
            }
            CanonicalTerm::Forall(ty, b) => {
                Self::Forall(ty.clone(), Arc::new(Self::from_ref_ctx_term(b, local_d + 1)))
            }
            CanonicalTerm::Exists(ty, b) => {
                Self::Exists(ty.clone(), Arc::new(Self::from_ref_ctx_term(b, local_d + 1)))
            }
        }
    }

    fn shift_local_bound(&self, shift: usize, cutoff: usize) -> Self {
        if shift == 0 {
            return self.clone();
        }
        match self {
            Self::Param(_) | Self::AmbientBound(_) | Self::Closed(_) => self.clone(),
            Self::LocalBound(idx) if *idx >= cutoff => Self::LocalBound(*idx + shift),
            Self::LocalBound(idx) => Self::LocalBound(*idx),
            Self::Not(a) => Self::Not(Arc::new(a.shift_local_bound(shift, cutoff))),
            Self::App(a, b) => Self::App(
                Arc::new(a.shift_local_bound(shift, cutoff)),
                Arc::new(b.shift_local_bound(shift, cutoff)),
            ),
            Self::And(a, b) => Self::And(
                Arc::new(a.shift_local_bound(shift, cutoff)),
                Arc::new(b.shift_local_bound(shift, cutoff)),
            ),
            Self::Or(a, b) => Self::Or(
                Arc::new(a.shift_local_bound(shift, cutoff)),
                Arc::new(b.shift_local_bound(shift, cutoff)),
            ),
            Self::Imp(a, b) => Self::Imp(
                Arc::new(a.shift_local_bound(shift, cutoff)),
                Arc::new(b.shift_local_bound(shift, cutoff)),
            ),
            Self::Eq(ty, a, b) => Self::Eq(
                ty.clone(),
                Arc::new(a.shift_local_bound(shift, cutoff)),
                Arc::new(b.shift_local_bound(shift, cutoff)),
            ),
            Self::Lam(ty, b) => Self::Lam(ty.clone(), Arc::new(b.shift_local_bound(shift, cutoff + 1))),
            Self::Forall(ty, b) => {
                Self::Forall(ty.clone(), Arc::new(b.shift_local_bound(shift, cutoff + 1)))
            }
            Self::Exists(ty, b) => {
                Self::Exists(ty.clone(), Arc::new(b.shift_local_bound(shift, cutoff + 1)))
            }
        }
    }

    /// Substitute `Param(i)` with `param_protos[i]` (living at `inner_d == 0`), shifting
    /// `LocalBound` inside substituted `param_protos[i]` by `inner_d` under inner binders.
    pub(super) fn compose(&self, param_protos: &[Self], inner_d: usize) -> Self {
        match self {
            Self::Param(i) => param_protos[*i].shift_local_bound(inner_d, 0),
            Self::LocalBound(_) | Self::AmbientBound(_) | Self::Closed(_) => self.clone(),
            Self::Not(a) => Self::Not(Arc::new(a.compose(param_protos, inner_d))),
            Self::App(a, b) => Self::App(
                Arc::new(a.compose(param_protos, inner_d)),
                Arc::new(b.compose(param_protos, inner_d)),
            ),
            Self::And(a, b) => Self::And(
                Arc::new(a.compose(param_protos, inner_d)),
                Arc::new(b.compose(param_protos, inner_d)),
            ),
            Self::Or(a, b) => Self::Or(
                Arc::new(a.compose(param_protos, inner_d)),
                Arc::new(b.compose(param_protos, inner_d)),
            ),
            Self::Imp(a, b) => Self::Imp(
                Arc::new(a.compose(param_protos, inner_d)),
                Arc::new(b.compose(param_protos, inner_d)),
            ),
            Self::Eq(ty, a, b) => Self::Eq(
                ty.clone(),
                Arc::new(a.compose(param_protos, inner_d)),
                Arc::new(b.compose(param_protos, inner_d)),
            ),
            Self::Lam(ty, b) => {
                Self::Lam(ty.clone(), Arc::new(b.compose(param_protos, inner_d + 1)))
            }
            Self::Forall(ty, b) => {
                Self::Forall(ty.clone(), Arc::new(b.compose(param_protos, inner_d + 1)))
            }
            Self::Exists(ty, b) => {
                Self::Exists(ty.clone(), Arc::new(b.compose(param_protos, inner_d + 1)))
            }
        }
    }

    /// Returns `true` iff `LocalBound(target_depth)` occurs free inside `self`.
    pub(super) fn uses_local_bound(&self, target_depth: usize) -> bool {
        match self {
            Self::Param(_) | Self::AmbientBound(_) | Self::Closed(_) => false,
            Self::LocalBound(idx) => *idx == target_depth,
            Self::Not(a) => a.uses_local_bound(target_depth),
            Self::App(a, b)
            | Self::And(a, b)
            | Self::Or(a, b)
            | Self::Imp(a, b)
            | Self::Eq(_, a, b) => {
                a.uses_local_bound(target_depth) || b.uses_local_bound(target_depth)
            }
            Self::Lam(_, b) | Self::Forall(_, b) | Self::Exists(_, b) => {
                b.uses_local_bound(target_depth + 1)
            }
        }
    }

    /// Instantiate this template into a context that sits `ambient_shift` binders deeper
    /// than `ref_ctx` (plus `local_depth` extra inner binders already open at the root,
    /// e.g. `1` for a Skolem body where `LocalBound(0)` is the Skolemized binder).
    ///
    /// `params[i]` must already live in the target context at `local_depth == 0`
    /// (so inside `inner_binders` additional binders, `params[i]` is shifted by `inner_binders`).
    pub(super) fn instantiate(
        &self,
        params: &[CanonicalTerm<G>],
        ambient_shift: usize,
        inner_binders: usize,
    ) -> CanonicalTerm<G> {
        match self {
            Self::Param(i) => {
                if inner_binders == 0 {
                    params[*i].clone()
                } else {
                    felix_core::shift_canonical(inner_binders, 0, &params[*i])
                }
            }
            Self::LocalBound(idx) => CanonicalTerm::Bound(*idx),
            Self::AmbientBound(idx) => CanonicalTerm::Bound(*idx + ambient_shift + inner_binders),
            Self::Closed(t) => t.clone(),
            Self::App(a, b) => CanonicalTerm::App(
                Arc::new(a.instantiate(params, ambient_shift, inner_binders)),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders)),
            ),
            Self::Lam(ty, b) => CanonicalTerm::Lam(
                ty.clone(),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders + 1)),
            ),
            Self::Not(a) => CanonicalTerm::Not(Arc::new(a.instantiate(
                params,
                ambient_shift,
                inner_binders,
            ))),
            Self::And(a, b) => CanonicalTerm::And(
                Arc::new(a.instantiate(params, ambient_shift, inner_binders)),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders)),
            ),
            Self::Or(a, b) => CanonicalTerm::Or(
                Arc::new(a.instantiate(params, ambient_shift, inner_binders)),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders)),
            ),
            Self::Imp(a, b) => CanonicalTerm::Imp(
                Arc::new(a.instantiate(params, ambient_shift, inner_binders)),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders)),
            ),
            Self::Eq(ty, a, b) => CanonicalTerm::Eq(
                ty.clone(),
                Arc::new(a.instantiate(params, ambient_shift, inner_binders)),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders)),
            ),
            Self::Forall(ty, b) => CanonicalTerm::Forall(
                ty.clone(),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders + 1)),
            ),
            Self::Exists(ty, b) => CanonicalTerm::Exists(
                ty.clone(),
                Arc::new(b.instantiate(params, ambient_shift, inner_binders + 1)),
            ),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum SymKind<G: Ord> {
    /// Original symbol from `ref_ctx` (`Global`, `Intrinsic`, `OpaqueInteger`, ambient `Bound`,
    /// or closed `default_inhabitant` constant).
    Original(CanonicalTerm<G>),
    /// Fresh Skolem function for `+∃x:ty. body` (`is_pos_exists = true`)
    /// or `-∀x:ty. body` (`is_pos_exists = false`) of arbitrary `CoreType`.
    Skolem {
        ty: CoreType,
        param_sorts: Vec<u16>,
        is_pos_exists: bool,
        body_template: ProtoTerm<G>,
    },
    /// Fresh Tseitin / Plaisted-Greenbaum definition predicate.
    TseitinDef { rhs_template: ProtoTerm<G> },
    /// Parameterized higher-order term of arbitrary non-`Prop` (or `Prop` term) type,
    /// exposing its lowered parameters to first-order unification & equality rewriting.
    TypedTemplate { template: ProtoTerm<G> },
    /// Parameterized `Prop`-valued higher-order atom, exposing its lowered parameters.
    PropTemplate { template: ProtoTerm<G> },
    /// FOOL `$o` truth predicate: lifts a `Prop`-sorted `FoTerm` into an `FoAtom` (`t` as formula).
    PropTrue,
    /// Binary higher-order application `f @ a` (used for arrow-typed variables & partial apps).
    HoApp,
    /// Twee Goal Transformation (`tgt`) constant alias for a ground Skolem-free term `u`.
    /// Expands directly back to `u` during proof reconstruction (`u = d` proves by `prove_refl` = 1 node!).
    Alias(FoTerm),
}

#[derive(Clone, Debug)]
pub(super) struct SymEntry<G: Ord> {
    pub arity: usize,
    pub ret_sort: u16,
    pub is_default_sym: bool,
    pub is_split_pred: bool,
    pub kind: SymKind<G>,
}

/// Bidirectional table mapping `SymId` <-> original symbols, Skolem symbols, Tseitin defs,
/// FOOL `$o` truth predicate, `HoApp` applicators, and typed templates, plus a compact
/// `CoreType` sort table (`0 = CoreType::Set`, `1+` allocated lazily on TH0/many-sorted inputs).
#[derive(Clone, Debug)]
pub(super) struct SymTable<G: Ord> {
    pub(super) positional_only: bool,
    by_key: BTreeMap<(CanonicalTerm<G>, usize, u16), SymId>,
    by_template: BTreeMap<(bool, u16, Vec<u16>, ProtoTerm<G>), SymId>,
    by_tseitin: BTreeMap<(Vec<u16>, ProtoTerm<G>), SymId>,
    by_ho_app: BTreeMap<(u16, u16), SymId>,
    sorts: Vec<CoreType>,
    sort_by_type: BTreeMap<CoreType, u16>,
    default_syms: Vec<SymId>,
    entries: Vec<SymEntry<G>>,
    pub empty_set_sym: SymId,
    prop_true_pred: Option<SymId>,
    fool_syms: Option<FoolSyms>,
    ho_pred_consts: BTreeMap<u16, (SymId, SymId)>,
    ho_leibniz_eq1: BTreeMap<u16, SymId>,
    ho_leibniz_eq2: BTreeMap<u16, (SymId, SymId)>,
    ho_leibniz_neq1: BTreeMap<u16, SymId>,
    ho_leibniz_neq2: BTreeMap<u16, (SymId, SymId)>,
    ho_ext_diff: BTreeMap<u16, (SymId, SymId, bool)>,
    ho_curry_parent: BTreeMap<SymId, (SymId, u16)>,
    ho_const_default: BTreeMap<u16, SymId>,
    ho_const_k1: BTreeMap<u16, SymId>,
    ho_const_k2: BTreeMap<u16, SymId>,
    ho_proj1: BTreeMap<u16, SymId>,
    ho_proj2: BTreeMap<u16, (Option<SymId>, Option<SymId>)>,
    ho_prim_prop1: Option<(u16, SymId, SymId)>,
    ho_prim_eq2: BTreeMap<u16, (SymId, SymId)>,
    /// Pre-CNF βη-normalized target formulas (in `ref_ctx`) referenced by `CnfStep::BetaEtaConvert`.
    norm_targets: Vec<CanonicalTerm<G>>,
    /// Input sources tagged by pre-CNF `classify_ho_congruence_axiom` for on-demand quarantine.
    ho_cong_sources: Vec<super::cnf::InputSource>,
    /// Input sources tagged by pre-CNF `classify_ho_type_guard_axiom` for on-demand quarantine.
    ho_type_guard_sources: Vec<super::cnf::InputSource>,
    /// True iff some `Original` symbol in the lowered signature takes a `CoreType::Prop` argument
    /// (e.g. `If`, `of_bool`, `holdsDuring`), enabling targeted non-unit `BoolSup` without
    /// firing on pure-algebraic problems that only carry `$o` tautology boilerplate.
    has_prop_arg_fun: bool,
}

/// Target context for a pass-local higher-order rigid-context lambda template
/// `T_ctx(x_0..x_{m-2}) = λz. Q(x_0, ..., z, ..., x_{m-2})` allocated during saturation.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(super) enum PredCtxTarget {
    /// Original predicate symbol `pred_sym` (`arity` arguments, hole at `hole_pos < arity`).
    Pred {
        pred_sym: SymId,
        arity: usize,
        hole_pos: usize,
    },
    /// Typed equality `Eq(arg_sort, hole, x0)` (`hole_pos == 0`) or `Eq(arg_sort, x0, hole)`.
    Eq {
        arg_sort: u16,
        hole_pos: usize,
    },
}

/// `G`-free syntactic AST for the body of a λ-abstraction `TypedTemplate`
/// `λz_0:D_0 ... λz_{k-1}:D_{k-1}. body(Param(0..m), Bound(0..k))`.
/// Uses de Bruijn indexing: `Bound(0)` is innermost `z_{k-1}`, `Bound(k - 1)` is outermost `z_0`.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) enum HoLamBody {
    Bound(u8),
    Param(u8),
    App(SymId, Vec<HoLamBody>),
    HoApp(SymId, Box<HoLamBody>, Box<HoLamBody>),
    Eq(u16, Box<HoLamBody>, Box<HoLamBody>),
    Not(Box<HoLamBody>),
    And(Box<HoLamBody>, Box<HoLamBody>),
    Or(Box<HoLamBody>, Box<HoLamBody>),
    Imp(Box<HoLamBody>, Box<HoLamBody>),
    Top,
    Bot,
}

/// Complete `G`-free specification of a parameterized λ-abstraction symbol
/// `sym(p_0..p_{m-1}) = λz_0:dom_sorts[0] ... λz_{k-1}:dom_sorts[k-1]. body`.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) struct LamProtoSpec {
    pub ret_sort: u16,
    pub dom_sorts: Vec<u16>,
    pub param_sorts: Vec<u16>,
    pub body: HoLamBody,
}

/// Pass-local dynamic symbol allocated during saturation and replayed deterministically into
/// `local_table` at the start of `reconstruct_refutation_in_ctx`.
#[derive(Clone, Debug)]
pub(super) enum DynamicSym {
    Alias(FoTerm),
    PredCtxLam {
        ret_sort: u16,
        dom_sort: u16,
        param_sorts: Vec<u16>,
        target: PredCtxTarget,
    },
    LamProto(LamProtoSpec),
}

/// Canonical symbols for Vampire-style `FOOLParamodulation` (`C[s] ⊢ C[⊤] ∨ s = ⊥`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FoolSyms {
    pub prop_sort: u16,
    pub top_sym: SymId,
    pub bot_sym: SymId,
    pub prop_true: SymId,
}

/// Kind of curried `HoApp` bridge emitted for `(head_k, head_{k+1})`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HoBridgeKind {
    /// Value-level equality: `HoApp(head_k(x̄), y) = head_{k+1}(x̄, y)`.
    Eq,
    /// Non-FOOL predicate biconditional: `¬HoApp(head_k(x̄), y) ∨ head_{k+1}(x̄, y)` and converse.
    Pred,
    /// FOOL predicate biconditional: `¬PropTrue(HoApp(head_k(x̄), y)) ∨ head_{k+1}(x̄, y)` and converse.
    FoolPred,
}

impl<G: Clone + Ord> SymTable<G> {
    pub(super) fn new() -> Self {
        let mut sort_by_type = BTreeMap::new();
        sort_by_type.insert(CoreType::Set, SORT_SET);
        let mut table = Self {
            positional_only: false,
            by_key: BTreeMap::new(),
            by_template: BTreeMap::new(),
            by_tseitin: BTreeMap::new(),
            by_ho_app: BTreeMap::new(),
            sorts: vec![CoreType::Set],
            sort_by_type,
            default_syms: Vec::new(),
            entries: Vec::new(),
            empty_set_sym: SymId(0),
            prop_true_pred: None,
            fool_syms: None,
            ho_pred_consts: BTreeMap::new(),
            ho_leibniz_eq1: BTreeMap::new(),
            ho_leibniz_eq2: BTreeMap::new(),
            ho_leibniz_neq1: BTreeMap::new(),
            ho_leibniz_neq2: BTreeMap::new(),
            ho_ext_diff: BTreeMap::new(),
            ho_curry_parent: BTreeMap::new(),
            ho_const_default: BTreeMap::new(),
            ho_const_k1: BTreeMap::new(),
            ho_const_k2: BTreeMap::new(),
            ho_proj1: BTreeMap::new(),
            ho_proj2: BTreeMap::new(),
            ho_prim_prop1: None,
            ho_prim_eq2: BTreeMap::new(),
            norm_targets: Vec::new(),
            ho_cong_sources: Vec::new(),
            ho_type_guard_sources: Vec::new(),
            has_prop_arg_fun: false,
        };
        let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        let empty_id = table.intern_default_sym(empty, SORT_SET);
        table.empty_set_sym = empty_id;
        table.default_syms.push(empty_id);
        table
    }

    fn intern_default_sym(&mut self, term: CanonicalTerm<G>, sort: u16) -> SymId {
        let key = (term.clone(), 0, sort);
        if let Some(&id) = self.by_key.get(&key) {
            self.entries[id.0 as usize].is_default_sym = true;
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: 0,
            ret_sort: sort,
            is_default_sym: true,
            is_split_pred: false,
            kind: SymKind::Original(term),
        });
        self.by_key.insert(key, id);
        id
    }

    /// Intern `ty` into the sort table, eagerly allocating its closed default inhabitant symbol.
    pub(super) fn intern_sort(&mut self, ty: &CoreType) -> Option<u16> {
        if *ty == CoreType::Set {
            return Some(SORT_SET);
        }
        if let Some(&s) = self.sort_by_type.get(ty) {
            return Some(s);
        }
        // Keep `SORT_PROP == 1` canonical whenever any non-Set sort is introduced.
        if self.sorts.len() == 1 && *ty != CoreType::Prop {
            let prop_s = SORT_PROP;
            self.sorts.push(CoreType::Prop);
            self.sort_by_type.insert(CoreType::Prop, prop_s);
            let truth_sym = self.intern_default_sym(default_inhabitant(&CoreType::Prop), prop_s);
            self.default_syms.push(truth_sym);
        }
        if self.sorts.len() > MAX_SORTS {
            return None;
        }
        let s = self.sorts.len() as u16;
        self.sorts.push(ty.clone());
        self.sort_by_type.insert(ty.clone(), s);
        let def_sym = self.intern_default_sym(default_inhabitant(ty), s);
        self.default_syms.push(def_sym);
        Some(s)
    }

    #[inline]
    pub(super) fn sort_type(&self, sort: u16) -> &CoreType {
        self.sorts
            .get(sort as usize)
            .unwrap_or(&self.sorts[0])
    }

    #[inline]
    pub(super) fn default_sym(&self, sort: u16) -> SymId {
        self.default_syms
            .get(sort as usize)
            .copied()
            .unwrap_or(self.empty_set_sym)
    }

    #[inline]
    pub(super) fn sym_ret_sort(&self, id: SymId) -> u16 {
        self.entries
            .get(id.0 as usize)
            .map_or(SORT_SET, |e| e.ret_sort)
    }

    #[inline]
    pub(super) fn term_sort(&self, term: &FoTerm) -> u16 {
        match term {
            FoTerm::Var(v) => v.sort(),
            FoTerm::App(sym, _) => self.sym_ret_sort(*sym),
        }
    }

    #[inline]
    pub(super) fn term_type(&self, term: &FoTerm) -> &CoreType {
        self.sort_type(self.term_sort(term))
    }

    pub(super) fn intern_prop_true_pred(&mut self) -> SymId {
        if let Some(id) = self.prop_true_pred {
            return id;
        }
        let prop_sort = self.intern_sort(&CoreType::Prop).unwrap_or(SORT_PROP);
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: 1,
            ret_sort: prop_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::PropTrue,
        });
        self.prop_true_pred = Some(id);
        id
    }

    pub(super) fn intern_ho_app(&mut self, dom_sort: u16, cod_sort: u16) -> SymId {
        let key = (dom_sort, cod_sort);
        if let Some(&id) = self.by_ho_app.get(&key) {
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: 2,
            ret_sort: cod_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::HoApp,
        });
        self.by_ho_app.insert(key, id);
        id
    }

    pub(super) fn intern(&mut self, head: CanonicalTerm<G>, arity: usize) -> SymId {
        self.intern_sorted(head, arity, SORT_SET)
    }

    pub(super) fn intern_sorted(
        &mut self,
        head: CanonicalTerm<G>,
        arity: usize,
        ret_sort: u16,
    ) -> SymId {
        let key = (head.clone(), arity, ret_sort);
        if let Some(&id) = self.by_key.get(&key) {
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity,
            ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::Original(head),
        });
        self.by_key.insert(key, id);
        id
    }

    pub(super) fn intern_skolem(
        &mut self,
        ty: CoreType,
        param_sorts: Vec<u16>,
        is_pos_exists: bool,
        body_template: ProtoTerm<G>,
    ) -> SymId {
        let ret_sort = self.intern_sort(&ty).unwrap_or(SORT_SET);
        let arity = param_sorts.len();
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity,
            ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::Skolem {
                ty,
                param_sorts,
                is_pos_exists,
                body_template,
            },
        });
        id
    }

    /// Lower a Skolem-free `GeneralSplitting` component `mdv_lits(shared_vars, mdv_vars)` into
    /// its exact choice-free `ProtoTerm` definition `∀v_0:T_0..∀v_{r-1}:T_{r-1}. enc(mdv_lits)`
    /// (with `Param(0..shared_vars.len())` for `shared_vars` and curried sequent encoding matching
    /// `prove_clause_curried` / `apply_clause_to_falsum`). Returns `None` if any `Skolem` or
    /// `Alias` symbol occurs in `mdv_lits`.
    pub(super) fn lower_split_mdv_to_proto(
        &self,
        shared_vars: &[VarId],
        mdv_vars: &[VarId],
        mdv_lits: &[FoLit],
    ) -> Option<ProtoTerm<G>> {
        if mdv_lits.is_empty() || mdv_vars.is_empty() {
            return None;
        }
        let r = mdv_vars.len();
        let convert_term = |term: &FoTerm| -> Option<ProtoTerm<G>> {
            fn rec<G: Clone + Ord>(
                table: &SymTable<G>,
                term: &FoTerm,
                shared_vars: &[VarId],
                mdv_vars: &[VarId],
                r: usize,
            ) -> Option<ProtoTerm<G>> {
                match term {
                    FoTerm::Var(v) => {
                        if let Some(si) = shared_vars.iter().position(|x| x == v) {
                            Some(ProtoTerm::Param(si))
                        } else if let Some(mi) = mdv_vars.iter().position(|x| x == v) {
                            Some(ProtoTerm::LocalBound(r - 1 - mi))
                        } else {
                            None
                        }
                    }
                    FoTerm::App(sym, args) => {
                        let p_args: Vec<ProtoTerm<G>> = args
                            .iter()
                            .map(|a| rec(table, a, shared_vars, mdv_vars, r))
                            .collect::<Option<Vec<_>>>()?;
                        match table.kind(*sym) {
                            SymKind::Original(head) => {
                                let mut acc = ProtoTerm::from_ref_ctx_term(head, 0);
                                for pa in p_args {
                                    acc = ProtoTerm::App(Arc::new(acc), Arc::new(pa));
                                }
                                Some(acc)
                            }
                            SymKind::TypedTemplate { template } => {
                                Some(template.compose(&p_args, 0))
                            }
                            SymKind::HoApp if p_args.len() == 2 => Some(ProtoTerm::App(
                                Arc::new(p_args[0].clone()),
                                Arc::new(p_args[1].clone()),
                            )),
                            SymKind::Skolem { .. }
                            | SymKind::TseitinDef { .. }
                            | SymKind::PropTemplate { .. }
                            | SymKind::PropTrue
                            | SymKind::HoApp
                            | SymKind::Alias(_) => None,
                        }
                    }
                }
            }
            rec(self, term, shared_vars, mdv_vars, r)
        };
        let convert_atom = |atom: &FoAtom| -> Option<ProtoTerm<G>> {
            match atom {
                FoAtom::Pred(sym, args) => {
                    let p_args: Vec<ProtoTerm<G>> = args
                        .iter()
                        .map(&convert_term)
                        .collect::<Option<Vec<_>>>()?;
                    match self.kind(*sym) {
                        SymKind::Original(head) => {
                            let mut acc = ProtoTerm::from_ref_ctx_term(head, 0);
                            for pa in p_args {
                                acc = ProtoTerm::App(Arc::new(acc), Arc::new(pa));
                            }
                            Some(acc)
                        }
                        SymKind::TseitinDef { rhs_template }
                        | SymKind::PropTemplate {
                            template: rhs_template,
                        } => Some(rhs_template.compose(&p_args, 0)),
                        SymKind::PropTrue if p_args.len() == 1 => Some(p_args[0].clone()),
                        SymKind::HoApp if p_args.len() == 2 => Some(ProtoTerm::App(
                            Arc::new(p_args[0].clone()),
                            Arc::new(p_args[1].clone()),
                        )),
                        SymKind::Skolem { .. }
                        | SymKind::TypedTemplate { .. }
                        | SymKind::PropTrue
                        | SymKind::HoApp
                        | SymKind::Alias(_) => None,
                    }
                }
                FoAtom::Eq(l, r_t) => {
                    let ty = self.term_type(l).clone();
                    let pl = convert_term(l)?;
                    let pr = convert_term(r_t)?;
                    Some(ProtoTerm::Eq(ty, Arc::new(pl), Arc::new(pr)))
                }
            }
        };

        let mut body = if mdv_lits.len() == 1 {
            let a = convert_atom(&mdv_lits[0].atom)?;
            if mdv_lits[0].positive {
                a
            } else {
                ProtoTerm::Not(Arc::new(a))
            }
        } else {
            let mut acc = ProtoTerm::Closed(CanonicalTerm::Falsum);
            for lit in mdv_lits.iter().rev() {
                let a = convert_atom(&lit.atom)?;
                let bar = if lit.positive {
                    ProtoTerm::Not(Arc::new(a))
                } else {
                    a
                };
                acc = ProtoTerm::Imp(Arc::new(bar), Arc::new(acc));
            }
            acc
        };
        for &v in mdv_vars.iter().rev() {
            let ty = self.sort_type(v.sort()).clone();
            body = ProtoTerm::Forall(ty, Arc::new(body));
        }
        Some(body)
    }

    pub(super) fn intern_tseitin(
        &mut self,
        param_sorts: Vec<u16>,
        rhs_template: ProtoTerm<G>,
    ) -> SymId {
        self.intern_tseitin_inner(param_sorts, rhs_template, false)
    }

    pub(super) fn intern_split_tseitin(
        &mut self,
        param_sorts: Vec<u16>,
        rhs_template: ProtoTerm<G>,
    ) -> SymId {
        self.intern_tseitin_inner(param_sorts, rhs_template, true)
    }

    fn intern_tseitin_inner(
        &mut self,
        param_sorts: Vec<u16>,
        rhs_template: ProtoTerm<G>,
        is_split_pred: bool,
    ) -> SymId {
        let arity = param_sorts.len();
        let key = (param_sorts, rhs_template);
        if let Some(&id) = self.by_tseitin.get(&key) {
            if is_split_pred {
                self.entries[id.0 as usize].is_split_pred = true;
            }
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity,
            ret_sort: SORT_SET,
            is_default_sym: false,
            is_split_pred,
            kind: SymKind::TseitinDef {
                rhs_template: key.1.clone(),
            },
        });
        self.by_tseitin.insert(key, id);
        id
    }

    pub(super) fn intern_typed_template(
        &mut self,
        ty: CoreType,
        param_sorts: Vec<u16>,
        template: ProtoTerm<G>,
    ) -> SymId {
        let ret_sort = self.intern_sort(&ty).unwrap_or(SORT_SET);
        let arity = param_sorts.len();
        let key = (false, ret_sort, param_sorts, template.clone());
        if let Some(&id) = self.by_template.get(&key) {
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity,
            ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::TypedTemplate { template },
        });
        self.by_template.insert(key, id);
        id
    }

    pub(super) fn intern_prop_template(
        &mut self,
        param_sorts: Vec<u16>,
        template: ProtoTerm<G>,
    ) -> SymId {
        let arity = param_sorts.len();
        let key = (true, SORT_SET, param_sorts, template.clone());
        if let Some(&id) = self.by_template.get(&key) {
            return id;
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity,
            ret_sort: SORT_SET,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::PropTemplate { template },
        });
        self.by_template.insert(key, id);
        id
    }

    pub(super) fn intern_alias(&mut self, target: FoTerm) -> SymId {
        let ret_sort = self.term_sort(&target);
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: 0,
            ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::Alias(target),
        });
        id
    }

    /// Deterministically replay a pass-local `DynamicSym::PredCtxLam` into `self` at the exact
    /// next `SymId` slot (`λz:dom. Q(x_0, ..., z, ..., x_{m-2})` or `λz:dom. Eq(z, x_0)`).
    pub(super) fn intern_dynamic_pred_ctx_lam(
        &mut self,
        ret_sort: u16,
        dom_sort: u16,
        param_sorts: &[u16],
        target: &PredCtxTarget,
    ) -> Option<SymId> {
        let dom_ty = self.sort_type(dom_sort).clone();
        let body_proto = match target {
            PredCtxTarget::Pred {
                pred_sym,
                arity,
                hole_pos,
            } => {
                if *arity == 0 || *hole_pos >= *arity || param_sorts.len() + 1 != *arity {
                    return None;
                }
                let SymKind::Original(head) = &self.entries.get(pred_sym.0 as usize)?.kind else {
                    return None;
                };
                let mut acc = ProtoTerm::from_ref_ctx_term(head, 0);
                for i in 0..*arity {
                    let arg_p = if i == *hole_pos {
                        ProtoTerm::LocalBound(0)
                    } else if i < *hole_pos {
                        ProtoTerm::Param(i)
                    } else {
                        ProtoTerm::Param(i - 1)
                    };
                    acc = ProtoTerm::App(Arc::new(acc), Arc::new(arg_p));
                }
                acc
            }
            PredCtxTarget::Eq { arg_sort, hole_pos } => {
                if *hole_pos > 1 || param_sorts.len() != 1 {
                    return None;
                }
                let eq_ty = self.sort_type(*arg_sort).clone();
                if *hole_pos == 0 {
                    ProtoTerm::Eq(
                        eq_ty,
                        Arc::new(ProtoTerm::LocalBound(0)),
                        Arc::new(ProtoTerm::Param(0)),
                    )
                } else {
                    ProtoTerm::Eq(
                        eq_ty,
                        Arc::new(ProtoTerm::Param(0)),
                        Arc::new(ProtoTerm::LocalBound(0)),
                    )
                }
            }
        };
        let template = ProtoTerm::Lam(dom_ty, Arc::new(body_proto));
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: param_sorts.len(),
            ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::TypedTemplate { template },
        });
        Some(id)
    }

    /// Deterministically replay a pass-local `DynamicSym::LamProto(spec)` into `self` at the
    /// exact next `SymId` slot (`λz_0:D_0 ... λz_{k-1}:D_{k-1}. body(Param(0..m), Bound(0..k))`).
    pub(super) fn intern_dynamic_lam_proto(&mut self, spec: &LamProtoSpec) -> Option<SymId> {
        if spec.dom_sorts.is_empty() || spec.dom_sorts.len() > 4 || spec.param_sorts.len() > 8 {
            return None;
        }
        fn body_to_proto<G: Clone + Ord>(
            table: &SymTable<G>,
            body: &HoLamBody,
            dom_len: usize,
            param_len: usize,
        ) -> Option<ProtoTerm<G>> {
            match body {
                HoLamBody::Bound(b) => ((*b as usize) < dom_len)
                    .then_some(ProtoTerm::LocalBound(*b as usize)),
                HoLamBody::Param(p) => ((*p as usize) < param_len)
                    .then_some(ProtoTerm::Param(*p as usize)),
                HoLamBody::Top => Some(ProtoTerm::Closed(CanonicalTerm::Truth)),
                HoLamBody::Bot => Some(ProtoTerm::Closed(CanonicalTerm::Falsum)),
                HoLamBody::Not(a) => Some(ProtoTerm::Not(Arc::new(body_to_proto(
                    table, a, dom_len, param_len,
                )?))),
                HoLamBody::And(l, r) => Some(ProtoTerm::And(
                    Arc::new(body_to_proto(table, l, dom_len, param_len)?),
                    Arc::new(body_to_proto(table, r, dom_len, param_len)?),
                )),
                HoLamBody::Or(l, r) => Some(ProtoTerm::Or(
                    Arc::new(body_to_proto(table, l, dom_len, param_len)?),
                    Arc::new(body_to_proto(table, r, dom_len, param_len)?),
                )),
                HoLamBody::Imp(l, r) => Some(ProtoTerm::Imp(
                    Arc::new(body_to_proto(table, l, dom_len, param_len)?),
                    Arc::new(body_to_proto(table, r, dom_len, param_len)?),
                )),
                HoLamBody::Eq(arg_sort, l, r) => Some(ProtoTerm::Eq(
                    table.sort_type(*arg_sort).clone(),
                    Arc::new(body_to_proto(table, l, dom_len, param_len)?),
                    Arc::new(body_to_proto(table, r, dom_len, param_len)?),
                )),
                HoLamBody::HoApp(_, f, a) => Some(ProtoTerm::App(
                    Arc::new(body_to_proto(table, f, dom_len, param_len)?),
                    Arc::new(body_to_proto(table, a, dom_len, param_len)?),
                )),
                HoLamBody::App(sym, args) => {
                    let entry = table.entries.get(sym.0 as usize)?;
                    if args.len() != entry.arity {
                        return None;
                    }
                    let mut p_args = Vec::with_capacity(args.len());
                    for a in args {
                        p_args.push(body_to_proto(table, a, dom_len, param_len)?);
                    }
                    match &entry.kind {
                        SymKind::Original(head) => {
                            let mut acc = ProtoTerm::from_ref_ctx_term(head, 0);
                            for pa in p_args {
                                acc = ProtoTerm::App(Arc::new(acc), Arc::new(pa));
                            }
                            Some(acc)
                        }
                        SymKind::TypedTemplate { template } => Some(template.compose(&p_args, 0)),
                        SymKind::HoApp if p_args.len() == 2 => Some(ProtoTerm::App(
                            Arc::new(p_args[0].clone()),
                            Arc::new(p_args[1].clone()),
                        )),
                        _ => None,
                    }
                }
            }
        }
        let mut proto = body_to_proto(
            self,
            &spec.body,
            spec.dom_sorts.len(),
            spec.param_sorts.len(),
        )?;
        for &ds in spec.dom_sorts.iter().rev() {
            let dom_ty = self.sort_type(ds).clone();
            proto = ProtoTerm::Lam(dom_ty, Arc::new(proto));
        }
        let id = SymId(self.entries.len() as u32);
        self.entries.push(SymEntry {
            arity: spec.param_sorts.len(),
            ret_sort: spec.ret_sort,
            is_default_sym: false,
            is_split_pred: false,
            kind: SymKind::TypedTemplate { template: proto },
        });
        Some(id)
    }

    pub(super) fn is_alias(&self, id: SymId) -> bool {
        matches!(self.entries[id.0 as usize].kind, SymKind::Alias(_))
    }

    pub(super) fn kind(&self, id: SymId) -> &SymKind<G> {
        &self.entries[id.0 as usize].kind
    }

    pub(super) fn is_skolem(&self, id: SymId) -> bool {
        matches!(self.entries[id.0 as usize].kind, SymKind::Skolem { .. })
    }

    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn push_norm_target(&mut self, target: CanonicalTerm<G>) -> u32 {
        let id = self.norm_targets.len() as u32;
        self.norm_targets.push(target);
        id
    }

    #[inline]
    pub(super) fn norm_target(&self, id: u32) -> &CanonicalTerm<G> {
        &self.norm_targets[id as usize]
    }

    pub(super) fn mark_ho_cong_source(&mut self, src: super::cnf::InputSource) {
        if !self.ho_cong_sources.contains(&src) {
            self.ho_cong_sources.push(src);
        }
    }

    #[inline]
    pub(super) fn is_ho_cong_source(&self, src: super::cnf::InputSource) -> bool {
        !self.ho_cong_sources.is_empty() && self.ho_cong_sources.contains(&src)
    }

    pub(super) fn mark_ho_type_guard_source(&mut self, src: super::cnf::InputSource) {
        if !self.ho_type_guard_sources.contains(&src) {
            self.ho_type_guard_sources.push(src);
        }
    }

    #[inline]
    pub(super) fn is_ho_type_guard_source(&self, src: super::cnf::InputSource) -> bool {
        !self.ho_type_guard_sources.is_empty() && self.ho_type_guard_sources.contains(&src)
    }

    #[inline]
    pub(super) fn mark_has_prop_arg_fun(&mut self) {
        self.has_prop_arg_fun = true;
    }

    pub(super) fn is_many_sorted(&self) -> bool {
        self.sorts.len() > 1
    }

    pub(super) fn has_ho_app(&self) -> bool {
        !self.by_ho_app.is_empty()
    }

    #[inline]
    pub(super) fn has_templates(&self) -> bool {
        !self.by_template.is_empty()
    }

    #[inline]
    pub(super) fn has_sort(&self, ty: &CoreType) -> Option<u16> {
        self.sort_by_type.get(ty).copied()
    }

    #[inline]
    pub(super) fn lookup_ho_app(&self, dom_sort: u16, cod_sort: u16) -> Option<SymId> {
        self.by_ho_app.get(&(dom_sort, cod_sort)).copied()
    }

    /// Collect all λ-abstraction `TypedTemplate` symbols `(sym, ret_sort, param_sorts, dom_ty, body_proto)`
    /// so `clausify_problem` can emit native βη-contraction/reduction bridges.
    pub(super) fn lam_templates(
        &self,
    ) -> Vec<(SymId, u16, Vec<u16>, CoreType, ProtoTerm<G>)> {
        let mut out = Vec::new();
        for ((is_pred, ret_sort, param_sorts, proto), &sym) in &self.by_template {
            if !*is_pred {
                if let ProtoTerm::Lam(dom_ty, body) = proto {
                    out.push((
                        sym,
                        *ret_sort,
                        param_sorts.clone(),
                        dom_ty.clone(),
                        body.as_ref().clone(),
                    ));
                }
            }
        }
        out
    }

    pub(super) fn enable_fool(
        &mut self,
        prop_sort: u16,
        top_sym: SymId,
        bot_sym: SymId,
        prop_true: SymId,
    ) {
        self.fool_syms = Some(FoolSyms {
            prop_sort,
            top_sym,
            bot_sym,
            prop_true,
        });
    }

    /// Collect all compound Boolean `TypedTemplate` symbols (`ret_sort == prop_sort`)
    /// so `clausify_problem` can emit bidirectional FOOL definitional clauses
    /// (`PropTrue(T(x̄)) ⇔ Φ(x̄)`, Kotelnikov–Kovács–Voronkov §4).
    pub(super) fn prop_compound_templates(
        &self,
        prop_sort: u16,
    ) -> Vec<(SymId, Vec<u16>, ProtoTerm<G>)> {
        let mut out = Vec::new();
        for ((is_pred, ret_sort, param_sorts, proto), &sym) in &self.by_template {
            if !*is_pred
                && *ret_sort == prop_sort
                && matches!(
                    proto,
                    ProtoTerm::Not(_)
                        | ProtoTerm::And(_, _)
                        | ProtoTerm::Or(_, _)
                        | ProtoTerm::Imp(_, _)
                        | ProtoTerm::Eq(_, _, _)
                        | ProtoTerm::Forall(_, _)
                        | ProtoTerm::Exists(_, _)
                )
            {
                out.push((sym, param_sorts.clone(), proto.clone()));
            }
        }
        out
    }

    /// In FOOL mode (`prop_sort != SORT_SET`), whenever an `Original(head)` symbol appears
    /// BOTH in Boolean term position `(head, k, prop_sort)` (e.g. inside `holdsDuring(t, ¬P(x))`)
    /// AND in top-level predicate position `(head, k, SORT_SET)` (e.g. `P(a)`), return
    /// `(term_sym, pred_sym, arg_sorts)` so `clausify_problem` emits the exact 0-TCB
    /// `InputSource::AliasDef` biconditional `PropTrue(term_sym(X̄)) ⇔ pred_sym(X̄)`.
    pub(super) fn fool_pred_term_bridges(
        &self,
        ctx: &ProofContext<G>,
        prop_sort: u16,
    ) -> Vec<(SymId, SymId, Vec<u16>)> {
        if prop_sort == SORT_SET {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (idx, entry) in self.entries.iter().enumerate() {
            if entry.is_default_sym || entry.ret_sort != prop_sort {
                continue;
            }
            let SymKind::Original(head) = &entry.kind else {
                continue;
            };
            if matches!(head, CanonicalTerm::Truth | CanonicalTerm::Falsum) {
                continue;
            }
            let Some(&pred_sym) = self.by_key.get(&(head.clone(), entry.arity, SORT_SET)) else {
                continue;
            };
            let mut arg_sorts = Vec::with_capacity(entry.arity);
            if entry.arity > 0 {
                let Ok(sc) = ctx.scoped_term(head) else {
                    continue;
                };
                let mut cur_ty = sc.core_type();
                let mut ok = true;
                for _ in 0..entry.arity {
                    let CoreType::Arrow(dom, cod) = cur_ty else {
                        ok = false;
                        break;
                    };
                    let Some(&ds) = self.sort_by_type.get(dom.as_ref()) else {
                        ok = false;
                        break;
                    };
                    arg_sorts.push(ds);
                    cur_ty = cod.as_ref();
                }
                if !ok || *cur_ty != CoreType::Prop {
                    continue;
                }
            }
            out.push((SymId(idx as u32), pred_sym, arg_sorts));
        }
        out
    }

    /// True iff any λ-abstraction `TypedTemplate` of exact arrow type `ty` exists in this table.
    fn has_lam_of_type(&self, ty: &CoreType) -> bool {
        let Some(&target_sort) = self.sort_by_type.get(ty) else {
            return false;
        };
        self.by_template.keys().any(|(is_pred, ret_sort, _, proto)| {
            !*is_pred && *ret_sort == target_sort && matches!(proto, ProtoTerm::Lam(_, _))
        })
    }

    /// Collect `(ho_sym, head_k_sym, head_k1_sym, prefix_sorts, dom_sort, kind)` bridges
    /// for every `Original(head)` symbol appearing at arity `k` (with arrow sort `dom -> cod`)
    /// and arity `k + 1` when `HoApp(dom, cod)` was interned in the problem (`k = 0..=9`).
    ///
    /// Also:
    /// 1. Completes intermediate curried arities (`lo < m < hi`) when `head` appears at both
    ///    `lo` and `hi` (`hi <= 10`) along interned `HoApp` steps.
    /// 2. Interns applied-only non-`Prop` witnesses (`**cod != CoreType::Prop`) whose residual
    ///    arrow type is quantified in `quant_arrow_types`:
    ///    - Unary non-`Prop` (`arity == 1`, `k == 0`, up to `MAX_APPLIED_ONLY_BRIDGES = 16`,
    ///      prioritizing conjecture heads) to restore witnesses like `SUC : Set -> Set`.
    ///    - Compact curried binary non-`Prop` (`arity == 2`, `k == 1`, up to
    ///      `MAX_BINARY_APPLIED_ONLY_BRIDGES = 4`, ONLY when `allow_binary_applied_only` is
    ///      set — i.e., `tier2 && input_formulas <= 64` — and `!has_lam_of_type(rem_ty)`) to
    ///      restore partial-application witnesses like `(times @ 2) : Set -> Set` without noise.
    /// 3. In FOOL mode (`has_prop_quant == true`), emits BOTH value-level `Eq` bridges (when
    ///    `head_{k+1}` appears in `SORT_PROP` term position) AND `FoolPred` biconditionals
    ///    (when `head_{k+1}` appears at top-level predicate position with `ret_sort == SORT_SET`).
    pub(super) fn ho_app_bridges(
        &mut self,
        ctx: &ProofContext<G>,
        has_prop_quant: bool,
        quant_arrow_types: &std::collections::HashSet<CoreType>,
        conj_syms: &std::collections::HashSet<SymId>,
        allow_binary_applied_only: bool,
    ) -> Vec<(SymId, SymId, SymId, Vec<u16>, u16, HoBridgeKind)> {
        const MAX_APPLIED_ONLY_BRIDGES: usize = 16;
        const MAX_BINARY_APPLIED_ONLY_BRIDGES: usize = 4;
        if self.by_ho_app.is_empty() {
            return Vec::new();
        }
        let mut type_cache: BTreeMap<CanonicalTerm<G>, Option<CoreType>> = BTreeMap::new();
        let mut lookup_ty = |head: &CanonicalTerm<G>| -> Option<CoreType> {
            if let Some(cached) = type_cache.get(head) {
                return cached.clone();
            }
            let ty = ctx.scoped_term(head).ok().map(|sc| sc.core_type().clone());
            type_cache.insert(head.clone(), ty.clone());
            ty
        };

        // 1. Complete intermediate curried arities (`lo < m < hi`) when `head` appears at both
        //    `lo` and `hi` (`hi <= 10`) and every intermediate `HoApp` step is already interned.
        let mut arity_bounds: BTreeMap<CanonicalTerm<G>, (usize, usize)> = BTreeMap::new();
        for entry in &self.entries {
            if entry.is_default_sym || entry.arity > 10 {
                continue;
            }
            if let SymKind::Original(head) = &entry.kind {
                arity_bounds
                    .entry(head.clone())
                    .and_modify(|(lo, hi)| {
                        *lo = (*lo).min(entry.arity);
                        *hi = (*hi).max(entry.arity);
                    })
                    .or_insert((entry.arity, entry.arity));
            }
        }
        let mut to_intern: Vec<(CanonicalTerm<G>, usize, u16)> = Vec::new();
        for (head, (lo, hi)) in arity_bounds {
            if hi <= lo + 1 {
                continue;
            }
            let Some(full_ty) = lookup_ty(&head) else {
                continue;
            };
            let mut cur_ty = &full_ty;
            let mut step_sorts: Vec<(usize, u16)> = Vec::new();
            let mut ok = true;
            for ar in 0..hi {
                let CoreType::Arrow(dom, cod) = cur_ty else {
                    ok = false;
                    break;
                };
                if ar >= lo {
                    let (Some(&ds), Some(&cs)) = (
                        self.sort_by_type.get(dom.as_ref()),
                        self.sort_by_type.get(cod.as_ref()),
                    ) else {
                        ok = false;
                        break;
                    };
                    if !self.by_ho_app.contains_key(&(ds, cs)) {
                        ok = false;
                        break;
                    }
                    if ar + 1 < hi {
                        step_sorts.push((ar + 1, cs));
                    }
                }
                cur_ty = cod.as_ref();
            }
            if ok {
                for (mid_ar, mid_sort) in step_sorts {
                    to_intern.push((head.clone(), mid_ar, mid_sort));
                }
            }
        }
        for (head, mid_ar, mid_sort) in to_intern {
            self.intern_sorted(head, mid_ar, mid_sort);
        }

        // 2. Applied-only `HoApp` bridges: strictly restricted to UNARY NON-`Prop` functions
        //    (`entry.arity == 1`, `k == 0`, `**cod != CoreType::Prop`, capped at 16).
        //    These emit strictly oriented 1-literal positive unit equalities `HoApp(g_0, X) = g_1(X)`
        //    with zero FO resolution noise, restoring witnesses like `SUC : $i -> $i` without
        //    flooding HOL4/Mizar/Isabelle saturation with unary predicate/guard `FoolPred` bridges!
        if !quant_arrow_types.is_empty() {
            let mut applied_cands: Vec<((bool, u32), CanonicalTerm<G>, u16)> = Vec::new();
            for (idx, entry) in self.entries.iter().enumerate() {
                if entry.is_default_sym || entry.arity != 1 {
                    continue;
                }
                let SymKind::Original(head) = &entry.kind else {
                    continue;
                };
                let Some(full_ty) = lookup_ty(head) else {
                    continue;
                };
                let CoreType::Arrow(dom, cod) = &full_ty else {
                    continue;
                };
                if **cod == CoreType::Prop || !quant_arrow_types.contains(&full_ty) {
                    continue;
                }
                let (Some(&ds), Some(&cs), Some(&arrow_s)) = (
                    self.sort_by_type.get(dom.as_ref()),
                    self.sort_by_type.get(cod.as_ref()),
                    self.sort_by_type.get(&full_ty),
                ) else {
                    continue;
                };
                if entry.ret_sort != cs || !self.by_ho_app.contains_key(&(ds, cs)) {
                    continue;
                }
                if self.by_key.contains_key(&(head.clone(), 0, arrow_s)) {
                    continue;
                }
                let in_conj = conj_syms.contains(&SymId(idx as u32));
                applied_cands.push(((!in_conj, idx as u32), head.clone(), arrow_s));
            }
            applied_cands.sort_by(|a, b| a.0.cmp(&b.0));
            let mut added = 0usize;
            for (_, head, arrow_s) in applied_cands {
                if added >= MAX_APPLIED_ONLY_BRIDGES {
                    break;
                }
                if !self.by_key.contains_key(&(head.clone(), 0, arrow_s)) {
                    self.intern_sorted(head, 0, arrow_s);
                    added += 1;
                }
            }

            // 2b. Compact curried binary non-`Prop` applied-only bridges (`arity == 2`, `k == 1`,
            //     cap 4, strictly gated to `allow_binary_applied_only` (`tier2 && input_formulas <= 64`)
            //     and `!has_lam_of_type(rem_ty)`): restores partial-application witnesses like
            //     `times_1(X)` for `∀f : dom2 -> cod` with zero noise on problems already carrying
            //     λ-terms of `rem_ty` or large axiom theories!
            if allow_binary_applied_only {
                let mut bin_cands: Vec<((bool, u32), CanonicalTerm<G>, u16)> = Vec::new();
                for (idx, entry) in self.entries.iter().enumerate() {
                    if entry.is_default_sym || entry.arity != 2 {
                        continue;
                    }
                    let SymKind::Original(head) = &entry.kind else {
                        continue;
                    };
                    let Some(full_ty) = lookup_ty(head) else {
                        continue;
                    };
                    let CoreType::Arrow(dom1, rem_ty) = &full_ty else {
                        continue;
                    };
                    let CoreType::Arrow(dom2, cod) = rem_ty.as_ref() else {
                        continue;
                    };
                    if **cod == CoreType::Prop
                        || !quant_arrow_types.contains(rem_ty.as_ref())
                        || self.has_lam_of_type(rem_ty.as_ref())
                    {
                        continue;
                    }
                    let (Some(_), Some(&d2s), Some(&cs), Some(&rem_s)) = (
                        self.sort_by_type.get(dom1.as_ref()),
                        self.sort_by_type.get(dom2.as_ref()),
                        self.sort_by_type.get(cod.as_ref()),
                        self.sort_by_type.get(rem_ty.as_ref()),
                    ) else {
                        continue;
                    };
                    if entry.ret_sort != cs || !self.by_ho_app.contains_key(&(d2s, cs)) {
                        continue;
                    }
                    if self.by_key.contains_key(&(head.clone(), 1, rem_s)) {
                        continue;
                    }
                    let in_conj = conj_syms.contains(&SymId(idx as u32));
                    bin_cands.push(((!in_conj, idx as u32), head.clone(), rem_s));
                }
                bin_cands.sort_by(|a, b| a.0.cmp(&b.0));
                let mut bin_added = 0usize;
                for (_, head, rem_s) in bin_cands {
                    if bin_added >= MAX_BINARY_APPLIED_ONLY_BRIDGES {
                        break;
                    }
                    if !self.by_key.contains_key(&(head.clone(), 1, rem_s)) {
                        self.intern_sorted(head, 1, rem_s);
                        bin_added += 1;
                    }
                }
            }
        }

        let mut out = Vec::new();
        for (idx, entry) in self.entries.iter().enumerate() {
            if entry.arity > 9 || entry.is_default_sym {
                continue;
            }
            let SymKind::Original(head) = &entry.kind else {
                continue;
            };
            let CoreType::Arrow(dom, cod) = self.sort_type(entry.ret_sort) else {
                continue;
            };
            let Some(&dom_sort) = self.sort_by_type.get(dom.as_ref()) else {
                continue;
            };
            let Some(&cod_sort) = self.sort_by_type.get(cod.as_ref()) else {
                continue;
            };
            let Some(&ho_sym) = self.by_ho_app.get(&(dom_sort, cod_sort)) else {
                continue;
            };
            // For `k >= 1`, recover prefix argument sorts directly from `ctx.scoped_term(head)`
            // (works even when the bare `arity == 0` head was never interned!).
            let mut prefix_sorts = Vec::with_capacity(entry.arity);
            if entry.arity > 0 {
                let Some(full_ty) = lookup_ty(head) else {
                    continue;
                };
                let mut cur_ty = &full_ty;
                let mut ok = true;
                for _ in 0..entry.arity {
                    match cur_ty {
                        CoreType::Arrow(arg_ty, rest_ty) => {
                            if let Some(&s) = self.sort_by_type.get(arg_ty.as_ref()) {
                                prefix_sorts.push(s);
                                cur_ty = rest_ty.as_ref();
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok || cur_ty != self.sort_type(entry.ret_sort) {
                    continue;
                }
            }
            if **cod == CoreType::Prop {
                if !has_prop_quant {
                    if let Some(&app_next_sym) =
                        self.by_key
                            .get(&(head.clone(), entry.arity + 1, SORT_SET))
                    {
                        self.ho_curry_parent
                            .insert(app_next_sym, (SymId(idx as u32), entry.ret_sort));
                        out.push((
                            ho_sym,
                            SymId(idx as u32),
                            app_next_sym,
                            prefix_sorts,
                            dom_sort,
                            HoBridgeKind::Pred,
                        ));
                    }
                } else {
                    if let Some(&app_prop_sym) =
                        self.by_key
                            .get(&(head.clone(), entry.arity + 1, cod_sort))
                    {
                        self.ho_curry_parent
                            .insert(app_prop_sym, (SymId(idx as u32), entry.ret_sort));
                        out.push((
                            ho_sym,
                            SymId(idx as u32),
                            app_prop_sym,
                            prefix_sorts.clone(),
                            dom_sort,
                            HoBridgeKind::Eq,
                        ));
                    }
                    if self.prop_true_pred.is_some() {
                        if let Some(&app_pred_sym) =
                            self.by_key
                                .get(&(head.clone(), entry.arity + 1, SORT_SET))
                        {
                            self.ho_curry_parent
                                .insert(app_pred_sym, (SymId(idx as u32), entry.ret_sort));
                            out.push((
                                ho_sym,
                                SymId(idx as u32),
                                app_pred_sym,
                                prefix_sorts,
                                dom_sort,
                                HoBridgeKind::FoolPred,
                            ));
                        }
                    }
                }
            } else if let Some(&app_next_sym) =
                self.by_key
                    .get(&(head.clone(), entry.arity + 1, cod_sort))
            {
                self.ho_curry_parent
                    .insert(app_next_sym, (SymId(idx as u32), entry.ret_sort));
                out.push((
                    ho_sym,
                    SymId(idx as u32),
                    app_next_sym,
                    prefix_sorts,
                    dom_sort,
                    HoBridgeKind::Eq,
                ));
            }
        }
        out
    }

    /// Collect the set of all arrow types `A → B` that are actually applied or abstracted
    /// anywhere in `self` in a single pass, using `type_cache` to avoid redundant kernel
    /// typechecks. Opaque arrow sorts (e.g. Metamath classes `$i > $o` that are never applied
    /// to `$i` and have no `Lam`) are excluded, preventing spurious `HoApp`/`ArgCong` blowup.
    pub(super) fn collect_active_arrows(
        &self,
        ctx: &ProofContext<G>,
        type_cache: &mut BTreeMap<CanonicalTerm<G>, Option<CoreType>>,
    ) -> std::collections::HashSet<CoreType> {
        let mut active = std::collections::HashSet::new();
        for &(ds, cs) in self.by_ho_app.keys() {
            active.insert(CoreType::Arrow(
                Arc::new(self.sort_type(ds).clone()),
                Arc::new(self.sort_type(cs).clone()),
            ));
        }
        for entry in &self.entries {
            match &entry.kind {
                SymKind::TypedTemplate {
                    template: ProtoTerm::Lam(..),
                    ..
                } => {
                    let mut cur = self.sort_type(entry.ret_sort);
                    let mut depth = 0usize;
                    while let CoreType::Arrow(_, next_cod) = cur {
                        active.insert(cur.clone());
                        depth += 1;
                        if depth >= 10 {
                            break;
                        }
                        cur = next_cod.as_ref();
                    }
                }
                SymKind::Original(head) if entry.arity >= 1 && !entry.is_default_sym => {
                    let ty_opt = if let Some(cached) = type_cache.get(head) {
                        cached.clone()
                    } else {
                        let ty = ctx
                            .scoped_term(head)
                            .ok()
                            .map(|sc| sc.core_type().clone());
                        type_cache.insert(head.clone(), ty.clone());
                        ty
                    };
                    if let Some(full_ty) = ty_opt {
                        let mut cur = &full_ty;
                        for _ in 0..entry.arity {
                            if matches!(cur, CoreType::Arrow(..)) {
                                active.insert(cur.clone());
                            }
                            match cur {
                                CoreType::Arrow(_, next_cod) => cur = next_cod.as_ref(),
                                _ => break,
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        active
    }

    /// Snapshot `G`-free symbol metadata (`Send + Sync`) so Tier-2 saturation passes can
    /// execute concurrently via `std::thread::scope` without requiring `G: Send + Sync`.
    #[inline]
    pub(super) fn is_cc_safe(&self, id: SymId) -> bool {
        matches!(self.kind(id), SymKind::Original(_) | SymKind::HoApp)
    }

    pub(super) fn ret_sorts_vec(&self) -> Vec<u16> {
        if self.is_many_sorted() {
            self.entries.iter().map(|e| e.ret_sort).collect()
        } else {
            Vec::new()
        }
    }

    pub(super) fn snapshot_meta(&self) -> SymMeta {
        let many_sorted = self.is_many_sorted();
        let mut arities = Vec::with_capacity(self.entries.len());
        let mut flags = Vec::with_capacity(self.entries.len());
        let mut ret_sorts = if many_sorted {
            Vec::with_capacity(self.entries.len())
        } else {
            Vec::new()
        };
        for (i, e) in self.entries.iter().enumerate() {
            let sid = SymId(i as u32);
            arities.push(e.arity);
            if many_sorted {
                ret_sorts.push(e.ret_sort);
            }
            let mut f = 0u16;
            if e.is_default_sym {
                f |= SymMeta::FLAG_DEFAULT_SYM;
            }
            if e.is_split_pred {
                f |= SymMeta::FLAG_SPLIT_PRED;
            }
            if self
                .fool_syms
                .is_some_and(|fs| sid == fs.top_sym || sid == fs.bot_sym)
            {
                f |= SymMeta::FLAG_STRUCTURAL;
            }
            match &e.kind {
                SymKind::Skolem { .. } => f |= SymMeta::FLAG_SKOLEM,
                SymKind::TseitinDef { .. } => f |= SymMeta::FLAG_TSEITIN,
                SymKind::Alias(_) => f |= SymMeta::FLAG_ALIAS,
                SymKind::Original(_) => {
                    f |= SymMeta::FLAG_SKOLEM_FREE_TERM
                        | SymMeta::FLAG_SKOLEM_FREE_PRED
                        | SymMeta::FLAG_CC_SAFE
                        | SymMeta::FLAG_ORIGINAL;
                }
                SymKind::TypedTemplate { .. } => {
                    f |= SymMeta::FLAG_SKOLEM_FREE_TERM | SymMeta::FLAG_SKOLEM_FREE_PRED;
                }
                SymKind::HoApp => {
                    f |= SymMeta::FLAG_SKOLEM_FREE_TERM
                        | SymMeta::FLAG_SKOLEM_FREE_PRED
                        | SymMeta::FLAG_STRUCTURAL
                        | SymMeta::FLAG_CC_SAFE;
                }
                SymKind::PropTemplate { .. } => {
                    f |= SymMeta::FLAG_SKOLEM_FREE_TERM | SymMeta::FLAG_SKOLEM_FREE_PRED;
                }
                SymKind::PropTrue => {
                    f |= SymMeta::FLAG_SKOLEM_FREE_TERM
                        | SymMeta::FLAG_SKOLEM_FREE_PRED
                        | SymMeta::FLAG_STRUCTURAL;
                }
            }
            flags.push(f);
        }
        let mut arg_cong = Vec::new();
        let mut ho_app_by_sym = BTreeMap::new();
        let mut arrow_sorts = BTreeMap::new();
        for (&(dom_sort, cod_sort), &ho_sym) in &self.by_ho_app {
            let cod_ty = self.sort_type(cod_sort);
            let arrow_ty = CoreType::Arrow(
                Arc::new(self.sort_type(dom_sort).clone()),
                Arc::new(cod_ty.clone()),
            );
            if let Some(&arrow_sort) = self.sort_by_type.get(&arrow_ty) {
                ho_app_by_sym.insert(ho_sym, (arrow_sort, dom_sort, cod_sort));
                arrow_sorts.insert((dom_sort, cod_sort), (arrow_sort, ho_sym));
                if *cod_ty != CoreType::Prop || self.fool_syms.is_some() {
                    arg_cong.push((arrow_sort, ho_sym, dom_sort));
                }
            }
        }
        let mut lam_bodies = BTreeMap::new();
        if !ho_app_by_sym.is_empty() {
            let mut by_orig_head_arity: BTreeMap<(CanonicalTerm<G>, usize), SymId> =
                BTreeMap::new();
            for (i, e) in self.entries.iter().enumerate() {
                if let SymKind::Original(head) = &e.kind {
                    let key = (head.clone(), e.arity);
                    let sid = SymId(i as u32);
                    // When FOOL is active, prefer `prop_sort` term variant over `SORT_SET` pred variant.
                    let prefer_replace = self.fool_syms.is_some_and(|fs| e.ret_sort == fs.prop_sort);
                    by_orig_head_arity
                        .entry(key)
                        .and_modify(|cur| {
                            if prefer_replace {
                                *cur = sid;
                            }
                        })
                        .or_insert(sid);
                }
            }
            fn proto_to_ho_lam_body<G: Clone + Ord>(
                table: &SymTable<G>,
                proto: &ProtoTerm<G>,
                dom_sorts: &[u16],
                param_sorts: &[u16],
                by_orig: &BTreeMap<(CanonicalTerm<G>, usize), SymId>,
            ) -> Option<(HoLamBody, Option<u16>)> {
                let k = dom_sorts.len();
                match proto {
                    ProtoTerm::LocalBound(b) if *b < k => {
                        let sort = dom_sorts[k - 1 - *b];
                        Some((HoLamBody::Bound(*b as u8), Some(sort)))
                    }
                    ProtoTerm::Param(p) if *p < param_sorts.len() => {
                        Some((HoLamBody::Param(*p as u8), Some(param_sorts[*p])))
                    }
                    ProtoTerm::Closed(CanonicalTerm::Truth) => {
                        Some((HoLamBody::Top, table.fool_syms.map(|fs| fs.prop_sort)))
                    }
                    ProtoTerm::Closed(CanonicalTerm::Falsum) => {
                        Some((HoLamBody::Bot, table.fool_syms.map(|fs| fs.prop_sort)))
                    }
                    ProtoTerm::Closed(c) => {
                        let &sym = by_orig.get(&(c.clone(), 0))?;
                        Some((HoLamBody::App(sym, Vec::new()), Some(table.sym_ret_sort(sym))))
                    }
                    ProtoTerm::AmbientBound(i) => {
                        let &sym = by_orig.get(&(CanonicalTerm::Bound(*i), 0))?;
                        Some((HoLamBody::App(sym, Vec::new()), Some(table.sym_ret_sort(sym))))
                    }
                    ProtoTerm::Not(a) => {
                        let (ba, sa) =
                            proto_to_ho_lam_body(table, a, dom_sorts, param_sorts, by_orig)?;
                        if let Some(fs) = table.fool_syms {
                            if sa != Some(fs.prop_sort) {
                                return None;
                            }
                        }
                        Some((
                            HoLamBody::Not(Box::new(ba)),
                            table.fool_syms.map(|fs| fs.prop_sort),
                        ))
                    }
                    ProtoTerm::And(l, r) => {
                        let (bl, sl) =
                            proto_to_ho_lam_body(table, l, dom_sorts, param_sorts, by_orig)?;
                        let (br, sr) =
                            proto_to_ho_lam_body(table, r, dom_sorts, param_sorts, by_orig)?;
                        if let Some(fs) = table.fool_syms {
                            if sl != Some(fs.prop_sort) || sr != Some(fs.prop_sort) {
                                return None;
                            }
                        }
                        Some((
                            HoLamBody::And(Box::new(bl), Box::new(br)),
                            table.fool_syms.map(|fs| fs.prop_sort),
                        ))
                    }
                    ProtoTerm::Or(l, r) => {
                        let (bl, sl) =
                            proto_to_ho_lam_body(table, l, dom_sorts, param_sorts, by_orig)?;
                        let (br, sr) =
                            proto_to_ho_lam_body(table, r, dom_sorts, param_sorts, by_orig)?;
                        if let Some(fs) = table.fool_syms {
                            if sl != Some(fs.prop_sort) || sr != Some(fs.prop_sort) {
                                return None;
                            }
                        }
                        Some((
                            HoLamBody::Or(Box::new(bl), Box::new(br)),
                            table.fool_syms.map(|fs| fs.prop_sort),
                        ))
                    }
                    ProtoTerm::Imp(l, r) => {
                        let (bl, sl) =
                            proto_to_ho_lam_body(table, l, dom_sorts, param_sorts, by_orig)?;
                        let (br, sr) =
                            proto_to_ho_lam_body(table, r, dom_sorts, param_sorts, by_orig)?;
                        if let Some(fs) = table.fool_syms {
                            if sl != Some(fs.prop_sort) || sr != Some(fs.prop_sort) {
                                return None;
                            }
                        }
                        Some((
                            HoLamBody::Imp(Box::new(bl), Box::new(br)),
                            table.fool_syms.map(|fs| fs.prop_sort),
                        ))
                    }
                    ProtoTerm::Eq(ty, l, r) => {
                        let &arg_sort = table.sort_by_type.get(ty)?;
                        let (bl, sl) =
                            proto_to_ho_lam_body(table, l, dom_sorts, param_sorts, by_orig)?;
                        let (br, sr) =
                            proto_to_ho_lam_body(table, r, dom_sorts, param_sorts, by_orig)?;
                        if sl != Some(arg_sort) || sr != Some(arg_sort) {
                            return None;
                        }
                        Some((
                            HoLamBody::Eq(arg_sort, Box::new(bl), Box::new(br)),
                            table.fool_syms.map(|fs| fs.prop_sort),
                        ))
                    }
                    ProtoTerm::App(_, _) => {
                        // First check uncurried `Original` application spine.
                        let mut rev_args = Vec::new();
                        let mut head = proto;
                        while let ProtoTerm::App(f, a) = head {
                            rev_args.push(a.as_ref());
                            head = f.as_ref();
                        }
                        rev_args.reverse();
                        let head_can = match head {
                            ProtoTerm::Closed(c) => Some(c.clone()),
                            ProtoTerm::AmbientBound(i) => Some(CanonicalTerm::Bound(*i)),
                            _ => None,
                        };
                        if let Some(hc) = head_can {
                            if let Some(&sym) = by_orig.get(&(hc, rev_args.len())) {
                                let mut b_args = Vec::with_capacity(rev_args.len());
                                for a in rev_args {
                                    let (ba, sa) = proto_to_ho_lam_body(
                                        table,
                                        a,
                                        dom_sorts,
                                        param_sorts,
                                        by_orig,
                                    )?;
                                    if table.fool_syms.is_some() && sa.is_none() {
                                        return None;
                                    }
                                    b_args.push(ba);
                                }
                                return Some((
                                    HoLamBody::App(sym, b_args),
                                    Some(table.sym_ret_sort(sym)),
                                ));
                            }
                        }
                        // Fallback: curried `HoApp` binary application.
                        let ProtoTerm::App(f, a) = proto else {
                            unreachable!()
                        };
                        let (bf, f_sort_opt) =
                            proto_to_ho_lam_body(table, f, dom_sorts, param_sorts, by_orig)?;
                        let (ba, a_sort_opt) =
                            proto_to_ho_lam_body(table, a, dom_sorts, param_sorts, by_orig)?;
                        let f_sort = f_sort_opt?;
                        let CoreType::Arrow(dom_ty, cod_ty) = table.sort_type(f_sort) else {
                            return None;
                        };
                        let &d_sort = table.sort_by_type.get(dom_ty.as_ref())?;
                        if a_sort_opt != Some(d_sort) {
                            return None;
                        }
                        let &c_sort = table.sort_by_type.get(cod_ty.as_ref())?;
                        let &ho_sym = table.by_ho_app.get(&(d_sort, c_sort))?;
                        Some((
                            HoLamBody::HoApp(ho_sym, Box::new(bf), Box::new(ba)),
                            Some(c_sort),
                        ))
                    }
                    _ => None,
                }
            }
            for ((is_pred, ret_sort, param_sorts, proto), &sym) in &self.by_template {
                if *is_pred || param_sorts.len() > 8 || !matches!(proto, ProtoTerm::Lam(..)) {
                    continue;
                }
                let mut cur = proto;
                let mut dom_sorts = Vec::new();
                while let ProtoTerm::Lam(dom_ty, body) = cur {
                    if dom_sorts.len() >= 4 {
                        dom_sorts.clear();
                        break;
                    }
                    let Some(&ds) = self.sort_by_type.get(dom_ty) else {
                        dom_sorts.clear();
                        break;
                    };
                    dom_sorts.push(ds);
                    cur = body.as_ref();
                }
                if dom_sorts.is_empty() {
                    continue;
                }
                let mut cod_ty = self.sort_type(*ret_sort);
                let mut ok_cod = true;
                for _ in 0..dom_sorts.len() {
                    if let CoreType::Arrow(_, next_cod) = cod_ty {
                        cod_ty = next_cod.as_ref();
                    } else {
                        ok_cod = false;
                        break;
                    }
                }
                if !ok_cod {
                    continue;
                }
                let expected_cod_sort: Option<u16> = if *cod_ty == CoreType::Prop {
                    self.fool_syms.map(|fs| fs.prop_sort)
                } else {
                    let Some(&cs) = self.sort_by_type.get(cod_ty) else {
                        continue;
                    };
                    Some(cs)
                };
                if let Some((body, body_sort)) = proto_to_ho_lam_body(
                    self,
                    cur,
                    &dom_sorts,
                    param_sorts,
                    &by_orig_head_arity,
                ) {
                    if let Some(exp) = expected_cod_sort {
                        if body_sort != Some(exp) {
                            continue;
                        }
                    }
                    lam_bodies.insert(
                        sym,
                        LamProtoSpec {
                            ret_sort: *ret_sort,
                            dom_sorts,
                            param_sorts: param_sorts.clone(),
                            body,
                        },
                    );
                }
            }
        }
        let mut bool_ops = BTreeMap::new();
        if let Some(fs) = self.fool_syms {
            for (i, e) in self.entries.iter().enumerate() {
                if e.ret_sort != fs.prop_sort {
                    continue;
                }
                let SymKind::TypedTemplate { template } = &e.kind else {
                    continue;
                };
                let arity = e.arity;
                let shape = match template {
                    ProtoTerm::Not(a) => match a.as_ref() {
                        ProtoTerm::Param(p) if *p < arity => Some(BoolOpShape::Not { arg: *p }),
                        ProtoTerm::Closed(CanonicalTerm::Truth) => Some(BoolOpShape::Const(false)),
                        ProtoTerm::Closed(CanonicalTerm::Falsum) => Some(BoolOpShape::Const(true)),
                        ProtoTerm::Not(inner) => match inner.as_ref() {
                            ProtoTerm::Param(p) if *p < arity => {
                                Some(BoolOpShape::Identity { arg: *p })
                            }
                            _ => None,
                        },
                        ProtoTerm::Eq(ty, l, r) => match (l.as_ref(), r.as_ref()) {
                            (ProtoTerm::Param(li), ProtoTerm::Param(ri))
                                if *li < arity && *ri < arity =>
                            {
                                if li == ri {
                                    Some(BoolOpShape::Const(false))
                                } else {
                                    self.sort_by_type.get(ty).map(|&arg_sort| {
                                        BoolOpShape::NotEq {
                                            arg_sort,
                                            lhs: *li,
                                            rhs: *ri,
                                        }
                                    })
                                }
                            }
                            (
                                ProtoTerm::Closed(CanonicalTerm::Truth),
                                ProtoTerm::Closed(CanonicalTerm::Falsum),
                            )
                            | (
                                ProtoTerm::Closed(CanonicalTerm::Falsum),
                                ProtoTerm::Closed(CanonicalTerm::Truth),
                            ) => Some(BoolOpShape::Const(true)),
                            (
                                ProtoTerm::Closed(CanonicalTerm::Truth),
                                ProtoTerm::Closed(CanonicalTerm::Truth),
                            )
                            | (
                                ProtoTerm::Closed(CanonicalTerm::Falsum),
                                ProtoTerm::Closed(CanonicalTerm::Falsum),
                            ) => Some(BoolOpShape::Const(false)),
                            _ => None,
                        },
                        _ => None,
                    },
                    ProtoTerm::And(l, r) => match (l.as_ref(), r.as_ref()) {
                        (ProtoTerm::Param(li), ProtoTerm::Param(ri))
                            if *li < arity && *ri < arity =>
                        {
                            Some(BoolOpShape::And { lhs: *li, rhs: *ri })
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Falsum), _)
                        | (_, ProtoTerm::Closed(CanonicalTerm::Falsum)) => {
                            Some(BoolOpShape::Const(false))
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Truth), ProtoTerm::Param(p))
                        | (ProtoTerm::Param(p), ProtoTerm::Closed(CanonicalTerm::Truth))
                            if *p < arity =>
                        {
                            Some(BoolOpShape::Identity { arg: *p })
                        }
                        (
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                        ) => Some(BoolOpShape::Const(true)),
                        _ => None,
                    },
                    ProtoTerm::Or(l, r) => match (l.as_ref(), r.as_ref()) {
                        (ProtoTerm::Param(li), ProtoTerm::Param(ri))
                            if *li < arity && *ri < arity =>
                        {
                            Some(BoolOpShape::Or { lhs: *li, rhs: *ri })
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Truth), _)
                        | (_, ProtoTerm::Closed(CanonicalTerm::Truth)) => {
                            Some(BoolOpShape::Const(true))
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Falsum), ProtoTerm::Param(p))
                        | (ProtoTerm::Param(p), ProtoTerm::Closed(CanonicalTerm::Falsum))
                            if *p < arity =>
                        {
                            Some(BoolOpShape::Identity { arg: *p })
                        }
                        (
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                        ) => Some(BoolOpShape::Const(false)),
                        _ => None,
                    },
                    ProtoTerm::Imp(l, r) => match (l.as_ref(), r.as_ref()) {
                        (ProtoTerm::Param(li), ProtoTerm::Param(ri))
                            if *li < arity && *ri < arity =>
                        {
                            Some(BoolOpShape::Imp { lhs: *li, rhs: *ri })
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Falsum), _)
                        | (_, ProtoTerm::Closed(CanonicalTerm::Truth)) => {
                            Some(BoolOpShape::Const(true))
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Truth), ProtoTerm::Param(p))
                            if *p < arity =>
                        {
                            Some(BoolOpShape::Identity { arg: *p })
                        }
                        (
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                        ) => Some(BoolOpShape::Const(false)),
                        _ => None,
                    },
                    ProtoTerm::Eq(ty, l, r) => match (l.as_ref(), r.as_ref()) {
                        (ProtoTerm::Param(li), ProtoTerm::Param(ri))
                            if *li < arity && *ri < arity =>
                        {
                            if li == ri {
                                Some(BoolOpShape::Const(true))
                            } else {
                                self.sort_by_type.get(ty).map(|&arg_sort| BoolOpShape::Eq {
                                    arg_sort,
                                    lhs: *li,
                                    rhs: *ri,
                                })
                            }
                        }
                        (ProtoTerm::Closed(CanonicalTerm::Truth), ProtoTerm::Param(p))
                        | (ProtoTerm::Param(p), ProtoTerm::Closed(CanonicalTerm::Truth))
                            if *ty == CoreType::Prop && *p < arity =>
                        {
                            Some(BoolOpShape::Identity { arg: *p })
                        }
                        (
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                        )
                        | (
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                        ) => Some(BoolOpShape::Const(false)),
                        (
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                            ProtoTerm::Closed(CanonicalTerm::Truth),
                        )
                        | (
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                            ProtoTerm::Closed(CanonicalTerm::Falsum),
                        ) => Some(BoolOpShape::Const(true)),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(sh) = shape {
                    bool_ops.insert(SymId(i as u32), sh);
                }
            }
        }
        let ho_meta = HoMeta {
            ho_app_by_sym,
            arrow_sorts,
            pred_consts: self.ho_pred_consts.clone(),
            leibniz_eq1: self.ho_leibniz_eq1.clone(),
            leibniz_eq2: self.ho_leibniz_eq2.clone(),
            leibniz_neq1: self.ho_leibniz_neq1.clone(),
            leibniz_neq2: self.ho_leibniz_neq2.clone(),
            ext_diff: self.ho_ext_diff.clone(),
            curry_parent: self.ho_curry_parent.clone(),
            const_default: self.ho_const_default.clone(),
            const_k1: self.ho_const_k1.clone(),
            const_k2: self.ho_const_k2.clone(),
            proj1: self.ho_proj1.clone(),
            proj2: self.ho_proj2.clone(),
            prim_prop1: self.ho_prim_prop1,
            prim_eq2: self.ho_prim_eq2.clone(),
            bool_ops,
            lam_bodies,
            has_prop_arg_fun: self.has_prop_arg_fun,
        };
        SymMeta {
            empty_set_sym: self.empty_set_sym,
            arities,
            flags,
            ret_sorts,
            fool_syms: self.fool_syms,
            arg_cong,
            ho_meta,
            ho_cong_sources: self.ho_cong_sources.clone(),
            ho_type_guard_sources: self.ho_type_guard_sources.clone(),
        }
    }

    /// Pre-intern higher-order combinator `TypedTemplate`s (constant predicates, standard &
    /// dual Leibniz equalities, `ImitateProject` K-combinators/projections, pragmatic
    /// `PrimitiveInstantiation`, `FlexFlexSimplify` default combinators) and demand-driven
    /// Drinker diff Skolems (`PosExt`/`NegExt`) for active arrow sorts with `HoApp` interned.
    /// Zero input clauses are added; every rule reconstructs in `felix-kernel` via `BetaConv`
    /// or `prove_fun_ext_in` (0-TCB). Must be called AFTER `cnf::problem`'s βη-bridge loop.
    pub(super) fn populate_ho_templates(&mut self) {
        if let Some(fs) = self.fool_syms {
            self.ho_pred_consts
                .insert(fs.prop_sort, (fs.top_sym, fs.bot_sym));
        }
        let sorts_snapshot: Vec<(u16, CoreType)> = self
            .sorts
            .iter()
            .enumerate()
            .map(|(i, ty)| (i as u16, ty.clone()))
            .collect();
        for (s_id, ty) in sorts_snapshot {
            let CoreType::Arrow(dom1, cod1) = &ty else {
                continue;
            };
            let Some(&dom1_sort) = self.sort_by_type.get(dom1.as_ref()) else {
                continue;
            };
            let Some(&cod1_sort) = self.sort_by_type.get(cod1.as_ref()) else {
                continue;
            };
            let Some(&ho1_sym) = self.by_ho_app.get(&(dom1_sort, cod1_sort)) else {
                continue;
            };

            // Pre-intern Drinker extensionality witness `diff_S(f, g) : dom1` for in-loop
            // `PosExt` / `PosPredExt` / `NegExt` (zero input clauses emitted!).
            let diff_body = ProtoTerm::Eq(
                cod1.as_ref().clone(),
                Arc::new(ProtoTerm::App(
                    Arc::new(ProtoTerm::Param(0)),
                    Arc::new(ProtoTerm::LocalBound(0)),
                )),
                Arc::new(ProtoTerm::App(
                    Arc::new(ProtoTerm::Param(1)),
                    Arc::new(ProtoTerm::LocalBound(0)),
                )),
            );
            let diff_sym = self.intern_skolem(
                dom1.as_ref().clone(),
                vec![s_id, s_id],
                false,
                diff_body,
            );
            self.ho_ext_diff
                .insert(s_id, (ho1_sym, diff_sym, **cod1 == CoreType::Prop));

            // Reuse the sort's canonical closed default inhabitant (`λz̄. default(cod)`) for
            // `FlexFlexSimplify` instead of allocating duplicate `TypedTemplate` symbols, plus
            // `ImitateProject` K-combinator (`λz:A. Y:B`) and projection (`λz:A. z`).
            self.ho_const_default.insert(s_id, self.default_sym(s_id));
            let ck1_sym = self.intern_typed_template(
                ty.clone(),
                vec![cod1_sort],
                ProtoTerm::Lam(dom1.as_ref().clone(), Arc::new(ProtoTerm::Param(0))),
            );
            self.ho_const_k1.insert(s_id, ck1_sym);
            if dom1 == cod1 {
                let p1_sym = self.intern_typed_template(
                    ty.clone(),
                    Vec::new(),
                    ProtoTerm::Lam(dom1.as_ref().clone(), Arc::new(ProtoTerm::LocalBound(0))),
                );
                self.ho_proj1.insert(s_id, p1_sym);
            }

            if **cod1 == CoreType::Prop {
                // Unary predicate sort `A → Prop`
                let c_true = self.intern_typed_template(
                    ty.clone(),
                    Vec::new(),
                    ProtoTerm::Lam(
                        dom1.as_ref().clone(),
                        Arc::new(ProtoTerm::Closed(CanonicalTerm::Truth)),
                    ),
                );
                let c_false = self.intern_typed_template(
                    ty.clone(),
                    Vec::new(),
                    ProtoTerm::Lam(
                        dom1.as_ref().clone(),
                        Arc::new(ProtoTerm::Closed(CanonicalTerm::Falsum)),
                    ),
                );
                self.ho_pred_consts.insert(s_id, (c_true, c_false));

                let leib1 = self.intern_typed_template(
                    ty.clone(),
                    vec![dom1_sort],
                    ProtoTerm::Lam(
                        dom1.as_ref().clone(),
                        Arc::new(ProtoTerm::Eq(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Param(0)),
                            Arc::new(ProtoTerm::LocalBound(0)),
                        )),
                    ),
                );
                self.ho_leibniz_eq1.insert(s_id, leib1);
                let leib_neq1 = self.intern_typed_template(
                    ty.clone(),
                    vec![dom1_sort],
                    ProtoTerm::Lam(
                        dom1.as_ref().clone(),
                        Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::Eq(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Param(0)),
                            Arc::new(ProtoTerm::LocalBound(0)),
                        )))),
                    ),
                );
                self.ho_leibniz_neq1.insert(s_id, leib_neq1);

                if **dom1 == CoreType::Prop {
                    let id_sym = self.ho_proj1[&s_id];
                    let not_sym = self.intern_typed_template(
                        ty.clone(),
                        Vec::new(),
                        ProtoTerm::Lam(
                            CoreType::Prop,
                            Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::LocalBound(0)))),
                        ),
                    );
                    self.ho_prim_prop1 = Some((s_id, id_sym, not_sym));
                }
            } else if let CoreType::Arrow(dom2, cod2) = cod1.as_ref() {
                let Some(&dom2_sort) = self.sort_by_type.get(dom2.as_ref()) else {
                    continue;
                };
                let Some(&cod2_sort) = self.sort_by_type.get(cod2.as_ref()) else {
                    continue;
                };
                if !self.by_ho_app.contains_key(&(dom2_sort, cod2_sort)) {
                    continue;
                }
                // Binary `ImitateProject` templates for `A → B → C` (`ho_const_default`
                // already reuses `self.default_sym(s_id)` which is `λ_:A. λ_:B. default(C)`).
                let ck2_sym = self.intern_typed_template(
                    ty.clone(),
                    vec![cod2_sort],
                    ProtoTerm::Lam(
                        dom1.as_ref().clone(),
                        Arc::new(ProtoTerm::Lam(
                            dom2.as_ref().clone(),
                            Arc::new(ProtoTerm::Param(0)),
                        )),
                    ),
                );
                self.ho_const_k2.insert(s_id, ck2_sym);
                let p2_0 = (dom1 == cod2).then(|| {
                    self.intern_typed_template(
                        ty.clone(),
                        Vec::new(),
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::LocalBound(1)),
                            )),
                        ),
                    )
                });
                let p2_1 = (dom2 == cod2).then(|| {
                    self.intern_typed_template(
                        ty.clone(),
                        Vec::new(),
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::LocalBound(0)),
                            )),
                        ),
                    )
                });
                if p2_0.is_some() || p2_1.is_some() {
                    self.ho_proj2.insert(s_id, (p2_0, p2_1));
                }

                if **cod2 == CoreType::Prop {
                    // Binary predicate sort `A → B → Prop`
                    let c_true = self.intern_typed_template(
                        ty.clone(),
                        Vec::new(),
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Closed(CanonicalTerm::Truth)),
                            )),
                        ),
                    );
                    let c_false = self.intern_typed_template(
                        ty.clone(),
                        Vec::new(),
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Closed(CanonicalTerm::Falsum)),
                            )),
                        ),
                    );
                    self.ho_pred_consts.insert(s_id, (c_true, c_false));

                    let leib2_0 = self.intern_typed_template(
                        ty.clone(),
                        vec![dom1_sort],
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Eq(
                                    dom1.as_ref().clone(),
                                    Arc::new(ProtoTerm::Param(0)),
                                    Arc::new(ProtoTerm::LocalBound(1)),
                                )),
                            )),
                        ),
                    );
                    let leib2_1 = self.intern_typed_template(
                        ty.clone(),
                        vec![dom2_sort],
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Eq(
                                    dom2.as_ref().clone(),
                                    Arc::new(ProtoTerm::Param(0)),
                                    Arc::new(ProtoTerm::LocalBound(0)),
                                )),
                            )),
                        ),
                    );
                    self.ho_leibniz_eq2.insert(s_id, (leib2_0, leib2_1));

                    let leib_neq2_0 = self.intern_typed_template(
                        ty.clone(),
                        vec![dom1_sort],
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::Eq(
                                    dom1.as_ref().clone(),
                                    Arc::new(ProtoTerm::Param(0)),
                                    Arc::new(ProtoTerm::LocalBound(1)),
                                )))),
                            )),
                        ),
                    );
                    let leib_neq2_1 = self.intern_typed_template(
                        ty.clone(),
                        vec![dom2_sort],
                        ProtoTerm::Lam(
                            dom1.as_ref().clone(),
                            Arc::new(ProtoTerm::Lam(
                                dom2.as_ref().clone(),
                                Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::Eq(
                                    dom2.as_ref().clone(),
                                    Arc::new(ProtoTerm::Param(0)),
                                    Arc::new(ProtoTerm::LocalBound(0)),
                                )))),
                            )),
                        ),
                    );
                    self.ho_leibniz_neq2
                        .insert(s_id, (leib_neq2_0, leib_neq2_1));

                    if dom1 == dom2 {
                        let eq2_sym = self.intern_typed_template(
                            ty.clone(),
                            Vec::new(),
                            ProtoTerm::Lam(
                                dom1.as_ref().clone(),
                                Arc::new(ProtoTerm::Lam(
                                    dom2.as_ref().clone(),
                                    Arc::new(ProtoTerm::Eq(
                                        dom1.as_ref().clone(),
                                        Arc::new(ProtoTerm::LocalBound(1)),
                                        Arc::new(ProtoTerm::LocalBound(0)),
                                    )),
                                )),
                            ),
                        );
                        let neq2_sym = self.intern_typed_template(
                            ty.clone(),
                            Vec::new(),
                            ProtoTerm::Lam(
                                dom1.as_ref().clone(),
                                Arc::new(ProtoTerm::Lam(
                                    dom2.as_ref().clone(),
                                    Arc::new(ProtoTerm::Not(Arc::new(ProtoTerm::Eq(
                                        dom1.as_ref().clone(),
                                        Arc::new(ProtoTerm::LocalBound(1)),
                                        Arc::new(ProtoTerm::LocalBound(0)),
                                    )))),
                                )),
                            ),
                        );
                        self.ho_prim_eq2.insert(s_id, (eq2_sym, neq2_sym));
                    }
                }
            }
        }
    }
}

/// Structural classification of `Prop`-sorted `TypedTemplate` Boolean operators
/// (`Not`, `And`, `Or`, `Imp`, `Eq`, `NotEq`, constant/identity simplifications) for
/// zero-overhead in-loop Boolean narrowing, nested equality rewriting, and hoisting.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BoolOpShape {
    Const(bool),
    Identity { arg: usize },
    Not { arg: usize },
    And { lhs: usize, rhs: usize },
    Or { lhs: usize, rhs: usize },
    Imp { lhs: usize, rhs: usize },
    Eq { arg_sort: u16, lhs: usize, rhs: usize },
    NotEq { arg_sort: u16, lhs: usize, rhs: usize },
}

/// Compact `G`-free higher-order metadata snapshot for in-loop HO inferences (`ho_infer.rs`).
/// Completely empty on pure FOF problems (zero allocation, zero search overhead).
#[derive(Clone, Debug, Default)]
pub(super) struct HoMeta {
    pub ho_app_by_sym: BTreeMap<SymId, (u16, u16, u16)>,
    pub arrow_sorts: BTreeMap<(u16, u16), (u16, SymId)>,
    pub pred_consts: BTreeMap<u16, (SymId, SymId)>,
    pub leibniz_eq1: BTreeMap<u16, SymId>,
    pub leibniz_eq2: BTreeMap<u16, (SymId, SymId)>,
    pub leibniz_neq1: BTreeMap<u16, SymId>,
    pub leibniz_neq2: BTreeMap<u16, (SymId, SymId)>,
    pub ext_diff: BTreeMap<u16, (SymId, SymId, bool)>,
    pub curry_parent: BTreeMap<SymId, (SymId, u16)>,
    pub const_default: BTreeMap<u16, SymId>,
    pub const_k1: BTreeMap<u16, SymId>,
    pub const_k2: BTreeMap<u16, SymId>,
    pub proj1: BTreeMap<u16, SymId>,
    pub proj2: BTreeMap<u16, (Option<SymId>, Option<SymId>)>,
    pub prim_prop1: Option<(u16, SymId, SymId)>,
    pub prim_eq2: BTreeMap<u16, (SymId, SymId)>,
    pub bool_ops: BTreeMap<SymId, BoolOpShape>,
    pub lam_bodies: BTreeMap<SymId, LamProtoSpec>,
    pub has_prop_arg_fun: bool,
}

/// `G`-free, `Send + Sync` snapshot of symbol arities and structural flags from `SymTable<G>`.
#[derive(Clone, Debug)]
pub(super) struct SymMeta {
    pub empty_set_sym: SymId,
    arities: Vec<usize>,
    flags: Vec<u16>,
    /// Empty on pure single-sorted `Set` problems.
    ret_sorts: Vec<u16>,
    fool_syms: Option<FoolSyms>,
    /// `(arrow_sort, ho_app_sym, dom_sort)` entries enabling higher-order `ArgCong`
    /// (`s =_{A→B} t ⊢ HoApp(s, X:A) =_B HoApp(t, X:A)`). Empty on pure FOF.
    arg_cong: Vec<(u16, SymId, u16)>,
    ho_meta: HoMeta,
    ho_cong_sources: Vec<super::cnf::InputSource>,
    ho_type_guard_sources: Vec<super::cnf::InputSource>,
}

impl SymMeta {
    const FLAG_SKOLEM: u16 = 1 << 0;
    const FLAG_TSEITIN: u16 = 1 << 1;
    const FLAG_ALIAS: u16 = 1 << 2;
    const FLAG_SKOLEM_FREE_TERM: u16 = 1 << 3;
    const FLAG_SKOLEM_FREE_PRED: u16 = 1 << 4;
    const FLAG_DEFAULT_SYM: u16 = 1 << 5;
    const FLAG_STRUCTURAL: u16 = 1 << 6;
    const FLAG_CC_SAFE: u16 = 1 << 7;
    const FLAG_SPLIT_PRED: u16 = 1 << 8;
    const FLAG_ORIGINAL: u16 = 1 << 9;

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.arities.len()
    }

    #[inline]
    pub(super) fn ret_sorts(&self) -> &[u16] {
        &self.ret_sorts
    }

    #[inline]
    pub(super) fn fool_syms(&self) -> Option<FoolSyms> {
        self.fool_syms
    }

    #[inline]
    pub(super) fn arg_cong(&self) -> &[(u16, SymId, u16)] {
        &self.arg_cong
    }

    #[inline]
    pub(super) fn ho_meta(&self) -> &HoMeta {
        &self.ho_meta
    }

    #[inline]
    pub(super) fn ho_cong_sources(&self) -> &[super::cnf::InputSource] {
        &self.ho_cong_sources
    }

    #[inline]
    pub(super) fn ho_type_guard_sources(&self) -> &[super::cnf::InputSource] {
        &self.ho_type_guard_sources
    }

    #[inline]
    pub(super) fn is_fool_const(&self, id: SymId) -> bool {
        self.fool_syms
            .is_some_and(|fs| id == fs.top_sym || id == fs.bot_sym)
    }

    #[inline]
    pub(super) fn is_default_sym(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_DEFAULT_SYM) != 0)
    }

    #[inline]
    pub(super) fn is_structural(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_STRUCTURAL) != 0)
    }

    #[inline]
    pub(super) fn arity(&self, id: SymId) -> usize {
        self.arities.get(id.0 as usize).copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn is_skolem(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_SKOLEM) != 0)
    }

    #[inline]
    pub(super) fn is_tseitin(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_TSEITIN) != 0)
    }

    #[inline]
    pub(super) fn is_split_pred(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_SPLIT_PRED) != 0)
    }

    #[inline]
    pub(super) fn is_alias(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_ALIAS) != 0)
    }

    #[inline]
    pub(super) fn is_skolem_free_term_sym(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_SKOLEM_FREE_TERM) != 0)
    }

    #[inline]
    pub(super) fn is_skolem_free_pred_sym(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_SKOLEM_FREE_PRED) != 0)
    }

    #[inline]
    pub(super) fn is_cc_safe(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_CC_SAFE) != 0)
    }

    #[inline]
    pub(super) fn is_original(&self, id: SymId) -> bool {
        self.flags
            .get(id.0 as usize)
            .is_some_and(|&f| (f & Self::FLAG_ORIGINAL) != 0)
    }
}

const MAX_CANON_CACHE_ENTRIES: usize = 16_384;
const MIN_CANON_MEMO_WEIGHT: u32 = 8;

/// Lazy DAG-memoization cache for `CanonEnv::to_canonical_term` and shifted `Original` heads
/// (`extra_shift == 0`). Zero allocation on tiny proofs (`weight < 8` and `opened_binders == 0`);
/// prevents exponential re-expansion of `Arc`-shared `FoTerm` DAGs during `reconstruct_clausal`.
struct CanonCache<G> {
    terms: HashMap<FoTerm, CanonicalTerm<G>>,
    shifted_heads: Vec<Option<CanonicalTerm<G>>>,
}

impl<G> Default for CanonCache<G> {
    fn default() -> Self {
        Self {
            terms: HashMap::new(),
            shifted_heads: Vec::new(),
        }
    }
}

/// Context mapping opened ground Skolem terms -> de Bruijn binder indices inside
/// the extended reconstruction `ProofContext` (`sk_ctx`), which sits `opened_binders`
/// binders deeper than `ref_ctx`.
pub(super) struct CanonEnv<'a, G: Ord> {
    pub table: &'a SymTable<G>,
    /// Maps each opened ground Skolem term -> its binder depth offset from the root of `ref_ctx`
    /// (`0` = first opened Skolem, `opened_binders - 1` = most recently opened Skolem).
    /// Its de Bruijn index in `sk_ctx` is `opened_binders - 1 - level`!
    pub sk_level: &'a BTreeMap<FoTerm, usize>,
    pub opened_binders: usize,
    cache: RefCell<Option<CanonCache<G>>>,
}

impl<'a, G: Clone + Ord> CanonEnv<'a, G> {
    #[inline]
    pub(super) fn new(
        table: &'a SymTable<G>,
        sk_level: &'a BTreeMap<FoTerm, usize>,
        opened_binders: usize,
    ) -> Self {
        Self {
            table,
            sk_level,
            opened_binders,
            cache: RefCell::new(None),
        }
    }

    /// De Bruijn index of an opened Skolem term in `sk_ctx`.
    pub(super) fn skolem_bound_idx(&self, sk_term: &FoTerm) -> Option<usize> {
        let &level = self.sk_level.get(sk_term)?;
        self.opened_binders.checked_sub(1 + level)
    }

    /// Shift an original symbol head from `ref_ctx` into `sk_ctx`.
    fn shift_original_head(&self, head: &CanonicalTerm<G>, extra_shift: usize) -> CanonicalTerm<G> {
        let total = self.opened_binders + extra_shift;
        if total == 0 {
            head.clone()
        } else {
            felix_core::shift_canonical(total, 0, head)
        }
    }

    /// Cached version of `shift_original_head(head, 0)` indexed by `SymId`.
    fn shift_original_head_cached(&self, sym: SymId, head: &CanonicalTerm<G>) -> CanonicalTerm<G> {
        if self.opened_binders == 0 {
            return head.clone();
        }
        let idx = sym.0 as usize;
        if let Some(ref c) = *self.cache.borrow() {
            if let Some(Some(cached)) = c.shifted_heads.get(idx) {
                return cached.clone();
            }
        }
        let shifted = felix_core::shift_canonical(self.opened_binders, 0, head);
        let mut guard = self.cache.borrow_mut();
        let c = guard.get_or_insert_with(CanonCache::default);
        if idx >= c.shifted_heads.len() {
            c.shifted_heads.resize(idx + 1, None);
        }
        c.shifted_heads[idx] = Some(shifted.clone());
        shifted
    }

    /// Return the exact `CoreType` of `term`.
    #[inline]
    pub(super) fn term_core_type(&self, term: &FoTerm) -> CoreType {
        self.table.term_type(term).clone()
    }

    /// Apply an `Original`, `TypedTemplate`, `PropTemplate`, `PropTrue`, or `HoApp` symbol
    /// to pre-translated canonical arguments under `self.opened_binders`.
    pub(super) fn apply_sym_to_canonical(
        &self,
        sym: SymId,
        c_args: &[CanonicalTerm<G>],
    ) -> CanonicalTerm<G> {
        match self.table.kind(sym) {
            SymKind::Original(head) => {
                let mut acc = self.shift_original_head_cached(sym, head);
                for a in c_args {
                    acc = CanonicalTerm::App(Arc::new(acc), Arc::new(a.clone()));
                }
                acc
            }
            SymKind::TypedTemplate { template, .. } | SymKind::PropTemplate { template } => {
                template.instantiate(c_args, self.opened_binders, 0)
            }
            SymKind::PropTrue if c_args.len() == 1 => c_args[0].clone(),
            SymKind::HoApp if c_args.len() == 2 => {
                CanonicalTerm::App(Arc::new(c_args[0].clone()), Arc::new(c_args[1].clone()))
            }
            _ => CanonicalTerm::Falsum,
        }
    }

    /// Translate a ground `FoTerm` into `CanonicalTerm<G>` inside `sk_ctx`.
    /// Any remaining variable is grounded to its sort's closed default inhabitant.
    pub(super) fn to_canonical_term(&self, term: &FoTerm) -> CanonicalTerm<G> {
        match term {
            FoTerm::Var(v) => {
                if let Some(b_idx) = self.skolem_bound_idx(term) {
                    CanonicalTerm::Bound(b_idx)
                } else {
                    default_inhabitant(self.table.sort_type(v.sort()))
                }
            }
            FoTerm::App(sym, args) => {
                let memo = !args.is_empty() && term.weight_u32() >= MIN_CANON_MEMO_WEIGHT;
                if memo {
                    if let Some(ref c) = *self.cache.borrow() {
                        if let Some(hit) = c.terms.get(term) {
                            return hit.clone();
                        }
                    }
                }
                let result = match self.table.kind(*sym) {
                    SymKind::Original(head) => {
                        let mut acc = self.shift_original_head_cached(*sym, head);
                        for a in args {
                            acc = CanonicalTerm::App(
                                Arc::new(acc),
                                Arc::new(self.to_canonical_term(a)),
                            );
                        }
                        acc
                    }
                    SymKind::Skolem { ty, .. } => {
                        if let Some(b_idx) = self.skolem_bound_idx(term) {
                            CanonicalTerm::Bound(b_idx)
                        } else {
                            default_inhabitant(ty)
                        }
                    }
                    SymKind::TypedTemplate { template, .. } => {
                        let param_terms: Vec<CanonicalTerm<G>> =
                            args.iter().map(|a| self.to_canonical_term(a)).collect();
                        template.instantiate(&param_terms, self.opened_binders, 0)
                    }
                    SymKind::HoApp if args.len() == 2 => CanonicalTerm::App(
                        Arc::new(self.to_canonical_term(&args[0])),
                        Arc::new(self.to_canonical_term(&args[1])),
                    ),
                    SymKind::Alias(target) => self.to_canonical_term(target),
                    SymKind::TseitinDef { .. }
                    | SymKind::PropTemplate { .. }
                    | SymKind::PropTrue
                    | SymKind::HoApp => default_inhabitant(
                        self.table.sort_type(self.table.sym_ret_sort(*sym)),
                    ),
                };
                if memo {
                    let mut guard = self.cache.borrow_mut();
                    let c = guard.get_or_insert_with(CanonCache::default);
                    if c.terms.len() < MAX_CANON_CACHE_ENTRIES {
                        c.terms.insert(term.clone(), result.clone());
                    }
                }
                result
            }
        }
    }

    /// Translate a ground `FoAtom` into `CanonicalTerm<G>` inside `sk_ctx`.
    pub(super) fn to_canonical_atom(&self, atom: &FoAtom) -> CanonicalTerm<G> {
        match atom {
            FoAtom::Pred(sym, args) => match self.table.kind(*sym) {
                SymKind::Original(head) => {
                    let mut acc = self.shift_original_head_cached(*sym, head);
                    for a in args {
                        acc =
                            CanonicalTerm::App(Arc::new(acc), Arc::new(self.to_canonical_term(a)));
                    }
                    acc
                }
                SymKind::TseitinDef { rhs_template } => {
                    let param_terms: Vec<CanonicalTerm<G>> =
                        args.iter().map(|a| self.to_canonical_term(a)).collect();
                    rhs_template.instantiate(&param_terms, self.opened_binders, 0)
                }
                SymKind::PropTemplate { template } => {
                    let param_terms: Vec<CanonicalTerm<G>> =
                        args.iter().map(|a| self.to_canonical_term(a)).collect();
                    template.instantiate(&param_terms, self.opened_binders, 0)
                }
                SymKind::PropTrue if args.len() == 1 => self.to_canonical_term(&args[0]),
                SymKind::HoApp if args.len() == 2 => CanonicalTerm::App(
                    Arc::new(self.to_canonical_term(&args[0])),
                    Arc::new(self.to_canonical_term(&args[1])),
                ),
                SymKind::Skolem { .. }
                | SymKind::TypedTemplate { .. }
                | SymKind::Alias(_)
                | SymKind::PropTrue
                | SymKind::HoApp => CanonicalTerm::Falsum,
            },
            FoAtom::Eq(l, r) => CanonicalTerm::Eq(
                self.term_core_type(l),
                Arc::new(self.to_canonical_term(l)),
                Arc::new(self.to_canonical_term(r)),
            ),
        }
    }

    /// Translate a ground `FoLit` into a `CanonicalTerm<G>` proposition inside `sk_ctx`.
    pub(super) fn to_canonical_lit(&self, lit: &FoLit) -> CanonicalTerm<G> {
        let atom = self.to_canonical_atom(&lit.atom);
        if lit.positive {
            atom
        } else {
            CanonicalTerm::Not(Arc::new(atom))
        }
    }

    /// Translate a ground `FoTerm` while replacing the subterm at `pos` with `Bound(0)`
    /// (and shifting existing `sk_ctx` de Bruijn indices by `+1`) to build a Leibniz predicate.
    ///
    /// Returns `None` if `pos` descends inside a Skolem symbol (those rewrites are lifted
    /// via `prove_term_eq_from_rewrite` to an equality at the Skolem boundary first!).
    pub(super) fn to_canonical_term_with_hole(
        &self,
        term: &FoTerm,
        pos: &[usize],
    ) -> Option<CanonicalTerm<G>> {
        if pos.is_empty() {
            return Some(CanonicalTerm::Bound(0));
        }
        match term {
            FoTerm::Var(_) => None,
            FoTerm::App(sym, args) => match self.table.kind(*sym) {
                SymKind::Original(head) => {
                    let target_idx = pos[0];
                    if target_idx >= args.len() {
                        return None;
                    }
                    let mut acc = self.shift_original_head(head, 1);
                    for (i, a) in args.iter().enumerate() {
                        let arg_term = if i == target_idx {
                            self.to_canonical_term_with_hole(a, &pos[1..])?
                        } else {
                            felix_core::shift_canonical(1, 0, &self.to_canonical_term(a))
                        };
                        acc = CanonicalTerm::App(Arc::new(acc), Arc::new(arg_term));
                    }
                    Some(acc)
                }
                SymKind::TypedTemplate { template, .. } => {
                    let target_idx = pos[0];
                    if target_idx >= args.len() {
                        return None;
                    }
                    let mut param_terms = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        if i == target_idx {
                            param_terms.push(self.to_canonical_term_with_hole(a, &pos[1..])?);
                        } else {
                            param_terms.push(felix_core::shift_canonical(
                                1,
                                0,
                                &self.to_canonical_term(a),
                            ));
                        }
                    }
                    Some(template.instantiate(&param_terms, self.opened_binders + 1, 0))
                }
                SymKind::HoApp if args.len() == 2 => match pos[0] {
                    0 => Some(CanonicalTerm::App(
                        Arc::new(self.to_canonical_term_with_hole(&args[0], &pos[1..])?),
                        Arc::new(felix_core::shift_canonical(
                            1,
                            0,
                            &self.to_canonical_term(&args[1]),
                        )),
                    )),
                    1 => Some(CanonicalTerm::App(
                        Arc::new(felix_core::shift_canonical(
                            1,
                            0,
                            &self.to_canonical_term(&args[0]),
                        )),
                        Arc::new(self.to_canonical_term_with_hole(&args[1], &pos[1..])?),
                    )),
                    _ => None,
                },
                SymKind::Skolem { .. }
                | SymKind::TseitinDef { .. }
                | SymKind::PropTemplate { .. }
                | SymKind::PropTrue
                | SymKind::HoApp
                | SymKind::Alias(_) => None,
            },
        }
    }

    /// Build a Leibniz predicate body `L[Bound(0)]` (shifted +1) for rewriting
    /// `(arg_index, path)` inside a grounded literal `lit`.
    pub(super) fn to_canonical_lit_with_hole(
        &self,
        lit: &FoLit,
        arg_index: usize,
        path: &[usize],
    ) -> Option<CanonicalTerm<G>> {
        let atom_body = match &lit.atom {
            FoAtom::Pred(sym, args) => {
                if arg_index >= args.len() {
                    return None;
                }
                match self.table.kind(*sym) {
                    SymKind::Original(head) => {
                        let mut acc = self.shift_original_head(head, 1);
                        for (i, a) in args.iter().enumerate() {
                            let arg_term = if i == arg_index {
                                self.to_canonical_term_with_hole(a, path)?
                            } else {
                                felix_core::shift_canonical(1, 0, &self.to_canonical_term(a))
                            };
                            acc = CanonicalTerm::App(Arc::new(acc), Arc::new(arg_term));
                        }
                        acc
                    }
                    SymKind::TseitinDef { rhs_template }
                    | SymKind::PropTemplate {
                        template: rhs_template,
                    } => {
                        let mut param_terms = Vec::with_capacity(args.len());
                        for (i, a) in args.iter().enumerate() {
                            if i == arg_index {
                                param_terms.push(self.to_canonical_term_with_hole(a, path)?);
                            } else {
                                param_terms.push(felix_core::shift_canonical(
                                    1,
                                    0,
                                    &self.to_canonical_term(a),
                                ));
                            }
                        }
                        rhs_template.instantiate(&param_terms, self.opened_binders + 1, 0)
                    }
                    SymKind::PropTrue if args.len() == 1 && arg_index == 0 => {
                        self.to_canonical_term_with_hole(&args[0], path)?
                    }
                    SymKind::HoApp if args.len() == 2 => match arg_index {
                        0 => CanonicalTerm::App(
                            Arc::new(self.to_canonical_term_with_hole(&args[0], path)?),
                            Arc::new(felix_core::shift_canonical(
                                1,
                                0,
                                &self.to_canonical_term(&args[1]),
                            )),
                        ),
                        1 => CanonicalTerm::App(
                            Arc::new(felix_core::shift_canonical(
                                1,
                                0,
                                &self.to_canonical_term(&args[0]),
                            )),
                            Arc::new(self.to_canonical_term_with_hole(&args[1], path)?),
                        ),
                        _ => return None,
                    },
                    SymKind::Skolem { .. }
                    | SymKind::TypedTemplate { .. }
                    | SymKind::PropTrue
                    | SymKind::HoApp
                    | SymKind::Alias(_) => return None,
                }
            }
            FoAtom::Eq(l, r) => {
                let ty = self.term_core_type(l);
                match arg_index {
                    0 => CanonicalTerm::Eq(
                        ty,
                        Arc::new(self.to_canonical_term_with_hole(l, path)?),
                        Arc::new(felix_core::shift_canonical(
                            1,
                            0,
                            &self.to_canonical_term(r),
                        )),
                    ),
                    1 => CanonicalTerm::Eq(
                        ty,
                        Arc::new(felix_core::shift_canonical(
                            1,
                            0,
                            &self.to_canonical_term(l),
                        )),
                        Arc::new(self.to_canonical_term_with_hole(r, path)?),
                    ),
                    _ => return None,
                }
            }
        };
        if lit.positive {
            Some(atom_body)
        } else {
            Some(CanonicalTerm::Not(Arc::new(atom_body)))
        }
    }
}

#[cfg(test)]
mod canon_env_tests {
    use super::*;

    #[test]
    fn canon_env_memoizes_deep_shared_dag_and_shifts_opened_binders() {
        let mut table: SymTable<u32> = SymTable::new();
        let f_sym = table.intern(CanonicalTerm::Global(1), 2);
        let c_sym = table.intern(CanonicalTerm::Global(2), 0);
        let b0_sym = table.intern(CanonicalTerm::Bound(0), 1);

        // 1. Tiny term (`weight < MIN_CANON_MEMO_WEIGHT`) with `opened_binders == 0` stays zero-alloc.
        let tiny = FoTerm::app(f_sym, vec![FoTerm::constant(c_sym), FoTerm::constant(c_sym)]);
        assert!(tiny.weight_u32() < MIN_CANON_MEMO_WEIGHT);
        let empty_sk = BTreeMap::new();
        let env_tiny = CanonEnv::new(&table, &empty_sk, 0);
        let tiny_c = env_tiny.to_canonical_term(&tiny);
        assert!(env_tiny.cache.borrow().is_none());
        assert_eq!(
            tiny_c,
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(1), CanonicalTerm::Global(2)),
                CanonicalTerm::Global(2),
            )
        );

        // 2. Depth-24 shared binary `FoTerm` DAG (`2^24` unfolded leaves) translates in O(depth).
        let mut dag = FoTerm::constant(c_sym);
        for _ in 0..24 {
            dag = FoTerm::app(f_sym, vec![dag.clone(), dag]);
        }
        let env_dag = CanonEnv::new(&table, &empty_sk, 0);
        let canon_dag = env_dag.to_canonical_term(&dag);
        let cached_terms = env_dag.cache.borrow().as_ref().map_or(0, |c| c.terms.len());
        assert!(
            (20..=24).contains(&cached_terms),
            "expected ~22 memoized DAG nodes, got {cached_terms}"
        );
        // Walk left spine to confirm exact 24-level structure.
        let mut cur = &canon_dag;
        for _ in 0..24 {
            let CanonicalTerm::App(lhs, rhs) = cur else {
                panic!("expected outer App");
            };
            let CanonicalTerm::App(head, left_arg) = lhs.as_ref() else {
                panic!("expected binary App");
            };
            assert_eq!(head.as_ref(), &CanonicalTerm::Global(1));
            // Both arguments were translated from identical shared `FoTerm` subtrees.
            assert_eq!(left_arg.as_ref(), rhs.as_ref());
            cur = left_arg.as_ref();
        }
        assert_eq!(cur, &CanonicalTerm::Global(2));

        // 3. `opened_binders > 0` shifts `Original(Bound(0))` once and caches per `SymId`.
        let env_shifted = CanonEnv::new(&table, &empty_sk, 3);
        let app_b0 = FoTerm::app(b0_sym, vec![FoTerm::constant(c_sym)]);
        let shifted1 = env_shifted.to_canonical_term(&app_b0);
        let shifted2 = env_shifted.to_canonical_term(&app_b0);
        assert_eq!(shifted1, shifted2);
        assert_eq!(
            shifted1,
            CanonicalTerm::app(CanonicalTerm::Bound(3), CanonicalTerm::Global(2))
        );
        assert!(env_shifted
            .cache
            .borrow()
            .as_ref()
            .is_some_and(|c| c.shifted_heads.get(b0_sym.0 as usize).and_then(Option::as_ref)
                == Some(&CanonicalTerm::Bound(3))));
    }
}
