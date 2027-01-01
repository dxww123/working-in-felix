//! Felix-owned explicit de Bruijn canonical syntax (`CanonicalTerm`) and
//! unsealed syntax transformations.

use std::cmp::Ordering;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::convert::Infallible;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use crate::types::{
    combine_structural_u64, consume_core_structural_work, mix_structural_u64, CoreIntrinsicTag,
    CoreType, CountedCoreFailure, OpaqueInt,
};

/// Explicit-index canonical syntax. Index 0 denotes the nearest enclosing binder.
/// Children are `Arc`-shared for O(1) cloning and persistent structural sharing.
#[derive(Clone, Eq)]
pub enum CanonicalTerm<G> {
    Bound(usize),
    Global(G),
    Intrinsic(CoreIntrinsicTag),
    LogicalSelect(CoreType),
    OpaqueInteger(OpaqueInt),
    App(Arc<CanonicalTerm<G>>, Arc<CanonicalTerm<G>>),
    Lam(CoreType, Arc<CanonicalTerm<G>>),
    Falsum,
    Truth,
    Not(Arc<CanonicalTerm<G>>),
    And(Arc<CanonicalTerm<G>>, Arc<CanonicalTerm<G>>),
    Or(Arc<CanonicalTerm<G>>, Arc<CanonicalTerm<G>>),
    Imp(Arc<CanonicalTerm<G>>, Arc<CanonicalTerm<G>>),
    Eq(CoreType, Arc<CanonicalTerm<G>>, Arc<CanonicalTerm<G>>),
    Forall(CoreType, Arc<CanonicalTerm<G>>),
    Exists(CoreType, Arc<CanonicalTerm<G>>),
}

impl<G> Drop for CanonicalTerm<G> {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf<G>(term: &CanonicalTerm<G>) -> bool {
            matches!(
                term,
                CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth
            )
        }

        let has_non_leaf_child = match self {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => !is_leaf(a) || !is_leaf(b),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Not(b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => !is_leaf(b),
            _ => false,
        };
        if !has_non_leaf_child {
            return;
        }

        // Fast path (`R16-G7-P1-2`): for shallow trees (depth < 16), peel uniquely-owned
        // children (`Arc::get_mut`) in place with zero heap allocations, and let genuinely
        // externally-shared children (`Arc::strong_count > 1`) decrement their refcount
        // natively in field drop glue without allocating a sentinel `Arc` or worklist `Vec`.
        // For binary nodes, re-check `a` after peeling `b` (handling asymmetric DAGs like
        // `App(t, App(t, c))` where dropping `b` drops `a`'s count to 1) and fall through
        // to the iterative `Arc::try_unwrap` loop for self-sharing diamonds (`Arc::ptr_eq(a, b)`
        // with `strong_count <= 2`), `Weak`-referenced last owners (`strong_count == 1`),
        // or `depth >= 16`.
        thread_local! {
            static DROP_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        }
        const MAX_INLINE_DROP_DEPTH: usize = 16;
        struct DepthGuard;
        impl Drop for DepthGuard {
            fn drop(&mut self) {
                DROP_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
            }
        }
        let depth = DROP_DEPTH.with(|d| d.get());
        if depth < MAX_INLINE_DROP_DEPTH {
            let mut needs_iterative = false;
            {
                DROP_DEPTH.with(|d| d.set(depth + 1));
                let _guard = DepthGuard;
                let peel_inline = |child: &mut Arc<CanonicalTerm<G>>, needs_iter: &mut bool| {
                    if is_leaf(child) {
                        return;
                    }
                    if let Some(inner) = Arc::get_mut(child) {
                        std::mem::drop(std::mem::replace(inner, CanonicalTerm::Falsum));
                    } else if Arc::strong_count(child) == 1 {
                        *needs_iter = true;
                    }
                };
                match self {
                    CanonicalTerm::App(a, b)
                    | CanonicalTerm::And(a, b)
                    | CanonicalTerm::Or(a, b)
                    | CanonicalTerm::Imp(a, b)
                    | CanonicalTerm::Eq(_, a, b) => {
                        if !is_leaf(a) && Arc::ptr_eq(a, b) && Arc::strong_count(a) <= 2 {
                            needs_iterative = true;
                        } else {
                            peel_inline(a, &mut needs_iterative);
                            peel_inline(b, &mut needs_iterative);
                            if !needs_iterative && !is_leaf(a) {
                                peel_inline(a, &mut needs_iterative);
                            }
                        }
                    }
                    CanonicalTerm::Lam(_, b)
                    | CanonicalTerm::Not(b)
                    | CanonicalTerm::Forall(_, b)
                    | CanonicalTerm::Exists(_, b) => {
                        peel_inline(b, &mut needs_iterative);
                    }
                    _ => {}
                }
            }
            if !needs_iterative {
                return;
            }
        }

        let sentinel: Arc<CanonicalTerm<G>> = Arc::new(CanonicalTerm::Falsum);
        let mut stack: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
        let peel = |term: &mut CanonicalTerm<G>,
                    sentinel: &Arc<CanonicalTerm<G>>,
                    stack: &mut Vec<Arc<CanonicalTerm<G>>>| {
            match term {
                CanonicalTerm::App(a, b)
                | CanonicalTerm::And(a, b)
                | CanonicalTerm::Or(a, b)
                | CanonicalTerm::Imp(a, b)
                | CanonicalTerm::Eq(_, a, b) => {
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a, Arc::clone(sentinel)));
                    }
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b, Arc::clone(sentinel)));
                    }
                }
                CanonicalTerm::Lam(_, b)
                | CanonicalTerm::Not(b)
                | CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b, Arc::clone(sentinel)));
                    }
                }
                _ => {}
            }
        };

        peel(self, &sentinel, &mut stack);
        while let Some(child) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(child) {
                peel(&mut inner, &sentinel, &mut stack);
            }
        }
    }
}

impl<G: fmt::Debug> CanonicalTerm<G> {
    /// Iterative, budget-sharing debug formatter (`R12-G1-2`).
    #[doc(hidden)]
    pub fn fmt_debug_bounded(
        &self,
        f: &mut fmt::Formatter<'_>,
        remaining: &mut usize,
    ) -> fmt::Result {
        enum Piece<'a, G> {
            Term(&'a CanonicalTerm<G>),
            Type(&'a CoreType),
            Lit(&'static str),
        }
        let mut stack = vec![Piece::Term(self)];
        while let Some(piece) = stack.pop() {
            match piece {
                Piece::Lit(s) => f.write_str(s)?,
                Piece::Type(ty) => ty.fmt_debug_bounded(f, remaining)?,
                Piece::Term(node) => {
                    if *remaining == 0 {
                        f.write_str("<...>")?;
                        continue;
                    }
                    *remaining -= 1;
                    match node {
                        CanonicalTerm::Bound(i) => write!(f, "Bound({i})")?,
                        CanonicalTerm::Global(g) => write!(f, "Global({g:?})")?,
                        CanonicalTerm::Intrinsic(tag) => write!(f, "Intrinsic({tag:?})")?,
                        CanonicalTerm::LogicalSelect(ty) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("LogicalSelect("));
                        }
                        CanonicalTerm::OpaqueInteger(n) => write!(f, "OpaqueInteger({n:?})")?,
                        CanonicalTerm::Falsum => f.write_str("Falsum")?,
                        CanonicalTerm::Truth => f.write_str("Truth")?,
                        CanonicalTerm::App(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("App("));
                        }
                        CanonicalTerm::Lam(ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("Lam("));
                        }
                        CanonicalTerm::Not(p) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(p));
                            stack.push(Piece::Lit("Not("));
                        }
                        CanonicalTerm::And(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("And("));
                        }
                        CanonicalTerm::Or(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("Or("));
                        }
                        CanonicalTerm::Imp(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("Imp("));
                        }
                        CanonicalTerm::Eq(ty, l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("Eq("));
                        }
                        CanonicalTerm::Forall(ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("Forall("));
                        }
                        CanonicalTerm::Exists(ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("Exists("));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl<G: fmt::Debug> fmt::Debug for CanonicalTerm<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut remaining = crate::types::MAX_DEBUG_NODES;
        self.fmt_debug_bounded(f, &mut remaining)
    }
}

impl<G> CanonicalTerm<G> {
    /// Constructor declaration order matching Haskell `CanonicalTerm` derived `Ord`.
    #[inline]
    pub fn tag(&self) -> u8 {
        match self {
            CanonicalTerm::Bound(_) => 0,
            CanonicalTerm::Global(_) => 1,
            CanonicalTerm::Intrinsic(_) => 2,
            CanonicalTerm::LogicalSelect(_) => 3,
            CanonicalTerm::OpaqueInteger(_) => 4,
            CanonicalTerm::App(_, _) => 5,
            CanonicalTerm::Lam(_, _) => 6,
            CanonicalTerm::Falsum => 7,
            CanonicalTerm::Truth => 8,
            CanonicalTerm::Not(_) => 9,
            CanonicalTerm::And(_, _) => 10,
            CanonicalTerm::Or(_, _) => 11,
            CanonicalTerm::Imp(_, _) => 12,
            CanonicalTerm::Eq(_, _, _) => 13,
            CanonicalTerm::Forall(_, _) => 14,
            CanonicalTerm::Exists(_, _) => 15,
        }
    }

    #[inline]
    pub fn app(f: CanonicalTerm<G>, a: CanonicalTerm<G>) -> Self {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    }

    #[inline]
    pub fn lam(ty: CoreType, body: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Lam(ty, Arc::new(body))
    }

    #[inline]
    #[allow(clippy::should_implement_trait)]
    pub fn not(p: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Not(Arc::new(p))
    }

    #[inline]
    pub fn and(l: CanonicalTerm<G>, r: CanonicalTerm<G>) -> Self {
        CanonicalTerm::And(Arc::new(l), Arc::new(r))
    }

    #[inline]
    pub fn or(l: CanonicalTerm<G>, r: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Or(Arc::new(l), Arc::new(r))
    }

    #[inline]
    pub fn imp(l: CanonicalTerm<G>, r: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Imp(Arc::new(l), Arc::new(r))
    }

    #[inline]
    pub fn eq_term(ty: CoreType, l: CanonicalTerm<G>, r: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Eq(ty, Arc::new(l), Arc::new(r))
    }

    #[inline]
    pub fn forall(ty: CoreType, body: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Forall(ty, Arc::new(body))
    }

    #[inline]
    pub fn exists(ty: CoreType, body: CanonicalTerm<G>) -> Self {
        CanonicalTerm::Exists(ty, Arc::new(body))
    }

    /// Split a canonical application into its head and arguments in application order.
    pub fn application_spine(&self) -> (&CanonicalTerm<G>, Vec<&CanonicalTerm<G>>) {
        let mut args = Vec::new();
        let mut cur = self;
        while let CanonicalTerm::App(f, a) = cur {
            args.push(a.as_ref());
            cur = f.as_ref();
        }
        args.reverse();
        (cur, args)
    }

    /// Build a right-associated conjunction in input order, omitting `Truth` operands.
    pub fn conjunction<I>(terms: I) -> Self
    where
        I: IntoIterator<Item = CanonicalTerm<G>>,
        I::IntoIter: DoubleEndedIterator,
    {
        terms
            .into_iter()
            .rfold(CanonicalTerm::Truth, |acc, prop| match (&prop, &acc) {
                (CanonicalTerm::Truth, _) => acc,
                (_, CanonicalTerm::Truth) => prop,
                _ => CanonicalTerm::and(prop, acc),
            })
    }

    /// Fixed checked-core interpretation of set insertion:
    /// `FamilyUnion (PairSet (PairSet elem elem) set)`.
    pub fn set_insert(element: CanonicalTerm<G>, set: CanonicalTerm<G>) -> Self
    where
        G: Clone,
    {
        let singleton = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                element.clone(),
            ),
            element,
        );
        let pair = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                singleton,
            ),
            set,
        );
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
            pair,
        )
    }

    /// Canonical equation exposed for a transparent definition.
    pub fn definition_equation_target(
        identity: G,
        core_type: &CoreType,
        body: &CanonicalTerm<G>,
    ) -> CanonicalTerm<G>
    where
        G: Clone,
    {
        if let Some((arity, result_type)) = core_type.first_order_symbol_shape() {
            let arguments: Vec<CanonicalTerm<G>> =
                (0..arity).rev().map(CanonicalTerm::Bound).collect();
            let mut left = CanonicalTerm::Global(identity);
            for arg in &arguments {
                left = CanonicalTerm::app(left, arg.clone());
            }
            let mut right = body.clone();
            for arg in &arguments {
                right = match &right {
                    CanonicalTerm::Lam(CoreType::Set, lam_body) => {
                        instantiate_canonical(arg, lam_body)
                    }
                    _ => CanonicalTerm::app(right, arg.clone()),
                };
            }
            let mut eq = CanonicalTerm::eq_term(result_type, left, right);
            for _ in 0..arity {
                eq = CanonicalTerm::forall(CoreType::Set, eq);
            }
            eq
        } else {
            CanonicalTerm::eq_term(
                core_type.clone(),
                CanonicalTerm::Global(identity),
                body.clone(),
            )
        }
    }

    pub fn map_globals<G2, F>(&self, f: &mut F) -> CanonicalTerm<G2>
    where
        F: FnMut(&G) -> G2,
    {
        enum Step<'a, G> {
            Visit(&'a CanonicalTerm<G>),
            FinishApp(usize),
            FinishLam(usize, CoreType),
            FinishNot(usize),
            FinishAnd(usize),
            FinishOr(usize),
            FinishImp(usize),
            FinishEq(usize, CoreType),
            FinishForall(usize, CoreType),
            FinishExists(usize, CoreType),
        }

        let mut memo: HashMap<usize, Arc<CanonicalTerm<G2>>> = HashMap::new();
        let mut steps = vec![Step::Visit(self)];
        let mut values: Vec<Arc<CanonicalTerm<G2>>> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(node) => {
                    let ptr = node as *const CanonicalTerm<G> as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        values.push(Arc::clone(cached));
                        continue;
                    }
                    match node {
                        CanonicalTerm::Bound(i) => {
                            let res = Arc::new(CanonicalTerm::Bound(*i));
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::Global(g) => {
                            let res = Arc::new(CanonicalTerm::Global(f(g)));
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::Intrinsic(tag) => {
                            let res = Arc::new(CanonicalTerm::Intrinsic(*tag));
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::LogicalSelect(ty) => {
                            let res = Arc::new(CanonicalTerm::LogicalSelect(ty.clone()));
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::OpaqueInteger(n) => {
                            let res = Arc::new(CanonicalTerm::OpaqueInteger(n.clone()));
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::Falsum => {
                            let res = Arc::new(CanonicalTerm::Falsum);
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::Truth => {
                            let res = Arc::new(CanonicalTerm::Truth);
                            memo.insert(ptr, Arc::clone(&res));
                            values.push(res);
                        }
                        CanonicalTerm::App(l, r) => {
                            steps.push(Step::FinishApp(ptr));
                            steps.push(Step::Visit(r.as_ref()));
                            steps.push(Step::Visit(l.as_ref()));
                        }
                        CanonicalTerm::Lam(ty, b) => {
                            steps.push(Step::FinishLam(ptr, ty.clone()));
                            steps.push(Step::Visit(b.as_ref()));
                        }
                        CanonicalTerm::Not(p) => {
                            steps.push(Step::FinishNot(ptr));
                            steps.push(Step::Visit(p.as_ref()));
                        }
                        CanonicalTerm::And(l, r) => {
                            steps.push(Step::FinishAnd(ptr));
                            steps.push(Step::Visit(r.as_ref()));
                            steps.push(Step::Visit(l.as_ref()));
                        }
                        CanonicalTerm::Or(l, r) => {
                            steps.push(Step::FinishOr(ptr));
                            steps.push(Step::Visit(r.as_ref()));
                            steps.push(Step::Visit(l.as_ref()));
                        }
                        CanonicalTerm::Imp(l, r) => {
                            steps.push(Step::FinishImp(ptr));
                            steps.push(Step::Visit(r.as_ref()));
                            steps.push(Step::Visit(l.as_ref()));
                        }
                        CanonicalTerm::Eq(ty, l, r) => {
                            steps.push(Step::FinishEq(ptr, ty.clone()));
                            steps.push(Step::Visit(r.as_ref()));
                            steps.push(Step::Visit(l.as_ref()));
                        }
                        CanonicalTerm::Forall(ty, b) => {
                            steps.push(Step::FinishForall(ptr, ty.clone()));
                            steps.push(Step::Visit(b.as_ref()));
                        }
                        CanonicalTerm::Exists(ty, b) => {
                            steps.push(Step::FinishExists(ptr, ty.clone()));
                            steps.push(Step::Visit(b.as_ref()));
                        }
                    }
                }
                Step::FinishApp(ptr) => {
                    let r = values.pop().expect("rhs");
                    let l = values.pop().expect("lhs");
                    let res = Arc::new(CanonicalTerm::App(l, r));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishLam(ptr, ty) => {
                    let b = values.pop().expect("body");
                    let res = Arc::new(CanonicalTerm::Lam(ty, b));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishNot(ptr) => {
                    let p = values.pop().expect("inner");
                    let res = Arc::new(CanonicalTerm::Not(p));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishAnd(ptr) => {
                    let r = values.pop().expect("rhs");
                    let l = values.pop().expect("lhs");
                    let res = Arc::new(CanonicalTerm::And(l, r));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishOr(ptr) => {
                    let r = values.pop().expect("rhs");
                    let l = values.pop().expect("lhs");
                    let res = Arc::new(CanonicalTerm::Or(l, r));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishImp(ptr) => {
                    let r = values.pop().expect("rhs");
                    let l = values.pop().expect("lhs");
                    let res = Arc::new(CanonicalTerm::Imp(l, r));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishEq(ptr, ty) => {
                    let r = values.pop().expect("rhs");
                    let l = values.pop().expect("lhs");
                    let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishForall(ptr, ty) => {
                    let b = values.pop().expect("body");
                    let res = Arc::new(CanonicalTerm::Forall(ty, b));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
                Step::FinishExists(ptr, ty) => {
                    let b = values.pop().expect("body");
                    let res = Arc::new(CanonicalTerm::Exists(ty, b));
                    memo.insert(ptr, Arc::clone(&res));
                    values.push(res);
                }
            }
        }
        let root = values.pop().expect("root mapped term");
        drop(memo);
        Arc::try_unwrap(root).unwrap_or_else(|_| unreachable!("root arc is uniquely owned"))
    }

    pub fn globals(&self) -> BTreeSet<G>
    where
        G: Clone + Ord,
    {
        let mut set = BTreeSet::new();
        collect_globals_into(self, &mut set);
        set
    }

    /// Iterative, DAG-memoized, metered structural equality check on `CanonicalTerm`.
    pub fn counted_eq_with<E>(
        &self,
        other: &Self,
        charge: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<bool, E>
    where
        G: PartialEq,
    {
        charge()?;
        if std::ptr::eq(self, other) {
            return Ok(true);
        }
        if self.tag() != other.tag() {
            return Ok(false);
        }
        let mut stack: Vec<(&CanonicalTerm<G>, &CanonicalTerm<G>)> = vec![(self, other)];
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        while let Some((lhs, rhs)) = stack.pop() {
            if std::ptr::eq(lhs, rhs) {
                continue;
            }
            let pair = (
                lhs as *const CanonicalTerm<G> as usize,
                rhs as *const CanonicalTerm<G> as usize,
            );
            if !seen.insert(pair) {
                continue;
            }
            charge()?;
            match (lhs, rhs) {
                (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => {
                    if a != b {
                        return Ok(false);
                    }
                }
                (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => {
                    if a != b {
                        return Ok(false);
                    }
                }
                (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => {
                    if a != b {
                        return Ok(false);
                    }
                }
                (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => {
                    if !a.counted_eq_with(b, charge)? {
                        return Ok(false);
                    }
                }
                (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => {
                    if a != b {
                        return Ok(false);
                    }
                }
                (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
                (CanonicalTerm::Not(a), CanonicalTerm::Not(b)) => {
                    if !Arc::ptr_eq(a, b) {
                        stack.push((a, b));
                    }
                }
                (CanonicalTerm::App(a1, a2), CanonicalTerm::App(b1, b2))
                | (CanonicalTerm::And(a1, a2), CanonicalTerm::And(b1, b2))
                | (CanonicalTerm::Or(a1, a2), CanonicalTerm::Or(b1, b2))
                | (CanonicalTerm::Imp(a1, a2), CanonicalTerm::Imp(b1, b2)) => {
                    if !Arc::ptr_eq(a2, b2) {
                        stack.push((a2, b2));
                    }
                    if !Arc::ptr_eq(a1, b1) {
                        stack.push((a1, b1));
                    }
                }
                (CanonicalTerm::Lam(t1, a), CanonicalTerm::Lam(t2, b))
                | (CanonicalTerm::Forall(t1, a), CanonicalTerm::Forall(t2, b))
                | (CanonicalTerm::Exists(t1, a), CanonicalTerm::Exists(t2, b)) => {
                    if !t1.counted_eq_with(t2, charge)? {
                        return Ok(false);
                    }
                    if !Arc::ptr_eq(a, b) {
                        stack.push((a, b));
                    }
                }
                (CanonicalTerm::Eq(t1, a1, a2), CanonicalTerm::Eq(t2, b1, b2)) => {
                    if !t1.counted_eq_with(t2, charge)? {
                        return Ok(false);
                    }
                    if !Arc::ptr_eq(a2, b2) {
                        stack.push((a2, b2));
                    }
                    if !Arc::ptr_eq(a1, b1) {
                        stack.push((a1, b1));
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}

fn collect_globals_into<G: Clone + Ord>(term: &CanonicalTerm<G>, out: &mut BTreeSet<G>) {
    let mut stack: Vec<&CanonicalTerm<G>> = vec![term];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<G> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(g) => {
                out.insert(g.clone());
            }
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Not(b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push(b.as_ref());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
}

impl<G: PartialEq> PartialEq for CanonicalTerm<G> {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        // Fast non-allocating check for top-level mismatch or leaves.
        if self.tag() != other.tag() {
            return false;
        }
        match (self, other) {
            (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => return a == b,
            (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => return a == b,
            (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => return a == b,
            (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => return a == b,
            (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => return a == b,
            (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            | (CanonicalTerm::Truth, CanonicalTerm::Truth) => return true,
            _ => {}
        }

        // Fixed inline stack avoids heap-allocating a `Vec` for small/medium term comparisons (`R12-G7-11`).
        let mut stack = TermPairStack::new((self, other));
        let mut seen: Option<HashSet<(usize, usize)>> = None;
        let mut steps = 0usize;
        while let Some((lhs, rhs)) = stack.pop() {
            if std::ptr::eq(lhs, rhs) {
                continue;
            }
            steps += 1;
            if steps > 16 {
                let pair = (
                    lhs as *const CanonicalTerm<G> as usize,
                    rhs as *const CanonicalTerm<G> as usize,
                );
                if !seen.get_or_insert_with(HashSet::new).insert(pair) {
                    continue;
                }
            }
            match (lhs, rhs) {
                (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
                (CanonicalTerm::Not(a), CanonicalTerm::Not(b)) => {
                    if !Arc::ptr_eq(a, b) {
                        stack.push((a, b));
                    }
                }
                (CanonicalTerm::App(a1, a2), CanonicalTerm::App(b1, b2))
                | (CanonicalTerm::And(a1, a2), CanonicalTerm::And(b1, b2))
                | (CanonicalTerm::Or(a1, a2), CanonicalTerm::Or(b1, b2))
                | (CanonicalTerm::Imp(a1, a2), CanonicalTerm::Imp(b1, b2)) => {
                    if !Arc::ptr_eq(a2, b2) {
                        stack.push((a2, b2));
                    }
                    if !Arc::ptr_eq(a1, b1) {
                        stack.push((a1, b1));
                    }
                }
                (CanonicalTerm::Lam(t1, a), CanonicalTerm::Lam(t2, b))
                | (CanonicalTerm::Forall(t1, a), CanonicalTerm::Forall(t2, b))
                | (CanonicalTerm::Exists(t1, a), CanonicalTerm::Exists(t2, b)) => {
                    if t1 != t2 {
                        return false;
                    }
                    if !Arc::ptr_eq(a, b) {
                        stack.push((a, b));
                    }
                }
                (CanonicalTerm::Eq(t1, a1, a2), CanonicalTerm::Eq(t2, b1, b2)) => {
                    if t1 != t2 {
                        return false;
                    }
                    if !Arc::ptr_eq(a2, b2) {
                        stack.push((a2, b2));
                    }
                    if !Arc::ptr_eq(a1, b1) {
                        stack.push((a1, b1));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

struct TermPairStack<'a, G> {
    inline: [Option<(&'a CanonicalTerm<G>, &'a CanonicalTerm<G>)>; 16],
    inline_len: usize,
    overflow: Vec<(&'a CanonicalTerm<G>, &'a CanonicalTerm<G>)>,
}

impl<'a, G> TermPairStack<'a, G> {
    #[inline]
    fn new(first: (&'a CanonicalTerm<G>, &'a CanonicalTerm<G>)) -> Self {
        let mut inline = [None; 16];
        inline[0] = Some(first);
        Self {
            inline,
            inline_len: 1,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, pair: (&'a CanonicalTerm<G>, &'a CanonicalTerm<G>)) {
        if self.inline_len < self.inline.len() {
            self.inline[self.inline_len] = Some(pair);
            self.inline_len += 1;
        } else {
            self.overflow.push(pair);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<(&'a CanonicalTerm<G>, &'a CanonicalTerm<G>)> {
        if let Some(pair) = self.overflow.pop() {
            Some(pair)
        } else if self.inline_len > 0 {
            self.inline_len -= 1;
            self.inline[self.inline_len].take()
        } else {
            None
        }
    }
}

#[inline]
fn hash_one_deterministic<T: Hash>(value: &T) -> u64 {
    let mut h = DefaultHasher::new();
    value.hash(&mut h);
    h.finish()
}

fn leaf_term_hash<G: Hash>(
    term: &CanonicalTerm<G>,
    type_memo: &mut HashMap<usize, u64>,
) -> Option<u64> {
    let tag = mix_structural_u64(0x4341_4e4f_0000_0000 ^ u64::from(term.tag()));
    match term {
        CanonicalTerm::Bound(i) => Some(combine_structural_u64(tag, *i as u64)),
        CanonicalTerm::Global(g) => Some(combine_structural_u64(tag, hash_one_deterministic(g))),
        CanonicalTerm::Intrinsic(i) => Some(combine_structural_u64(tag, hash_one_deterministic(i))),
        CanonicalTerm::LogicalSelect(ty) => {
            let th = ty
                .structural_hash_with_memo(type_memo, &mut || Ok::<(), Infallible>(()))
                .expect("infallible type hash");
            Some(combine_structural_u64(tag, th))
        }
        CanonicalTerm::OpaqueInteger(n) => {
            Some(combine_structural_u64(tag, hash_one_deterministic(n)))
        }
        CanonicalTerm::Falsum | CanonicalTerm::Truth => Some(tag),
        _ => None,
    }
}

/// Hash ordinary terms without allocating a memo table. Each frame holds the
/// accumulated prefix hash and the right operand still to visit (if any).
/// Depth and expanded work are bounded separately: a shared DAG can have a
/// tiny depth but exponentially many paths. On either limit the caller uses
/// the original pointer-memoized traversal.
fn try_hash_small_term<G: Hash>(root: &CanonicalTerm<G>) -> Option<u64> {
    use CanonicalTerm::*;
    const DEPTH: usize = 48;
    const VISITS: usize = 192;
    let mut pending: [(Option<&CanonicalTerm<G>>, u64); DEPTH] = [(None, 0); DEPTH];
    let mut depth = 0;
    let mut node = root;
    for _ in 0..VISITS {
        let tag = mix_structural_u64(0x4341_4e4f_0000_0000 ^ u64::from(node.tag()));
        let mut h = match node {
            Bound(i) => combine_structural_u64(tag, *i as u64),
            Global(g) => combine_structural_u64(tag, hash_one_deterministic(g)),
            Intrinsic(i) => combine_structural_u64(tag, hash_one_deterministic(i)),
            LogicalSelect(ty) => combine_structural_u64(tag, ty.try_structural_hash_inline()?),
            OpaqueInteger(n) => combine_structural_u64(tag, hash_one_deterministic(n)),
            Falsum | Truth => tag,
            App(l, r) | And(l, r) | Or(l, r) | Imp(l, r) | Eq(_, l, r) => {
                let seed = if let Eq(ty, _, _) = node {
                    combine_structural_u64(tag, ty.try_structural_hash_inline()?)
                } else {
                    tag
                };
                *pending.get_mut(depth)? = (Some(r), seed);
                depth += 1;
                node = l;
                continue;
            }
            Lam(_, b) | Forall(_, b) | Exists(_, b) | Not(b) => {
                let seed = match node {
                    Lam(ty, _) | Forall(ty, _) | Exists(ty, _) => {
                        combine_structural_u64(tag, ty.try_structural_hash_inline()?)
                    }
                    _ => tag,
                };
                *pending.get_mut(depth)? = (None, seed);
                depth += 1;
                node = b;
                continue;
            }
        };
        loop {
            if depth == 0 {
                return Some(h);
            }
            let (right, prefix) = &mut pending[depth - 1];
            h = combine_structural_u64(*prefix, h);
            if let Some(next) = right.take() {
                *prefix = h;
                node = next;
                break;
            }
            depth -= 1;
        }
    }
    None
}

impl<G: Hash> Hash for CanonicalTerm<G> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Some(h) = try_hash_small_term(self) {
            state.write_u64(h);
            return;
        }
        self.hash_dag(state);
    }
}

impl<G: Hash> CanonicalTerm<G> {
    fn hash_dag<H: Hasher>(&self, state: &mut H) {
        let mut type_memo: HashMap<usize, u64> = HashMap::new();
        if let Some(h) = leaf_term_hash(self, &mut type_memo) {
            state.write_u64(h);
            return;
        }
        let mut memo: HashMap<usize, u64> = HashMap::new();
        let mut stack: Vec<(&CanonicalTerm<G>, bool)> = vec![(self, false)];
        while let Some((node, finish)) = stack.pop() {
            let ptr = node as *const CanonicalTerm<G> as usize;
            if memo.contains_key(&ptr) {
                continue;
            }
            if let Some(h) = leaf_term_hash(node, &mut type_memo) {
                memo.insert(ptr, h);
                continue;
            }
            let tag = mix_structural_u64(0x4341_4e4f_0000_0000 ^ u64::from(node.tag()));
            match node {
                CanonicalTerm::App(l, r)
                | CanonicalTerm::And(l, r)
                | CanonicalTerm::Or(l, r)
                | CanonicalTerm::Imp(l, r) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((r.as_ref(), false));
                        stack.push((l.as_ref(), false));
                    } else {
                        let hl = memo[&(l.as_ref() as *const CanonicalTerm<G> as usize)];
                        let hr = memo[&(r.as_ref() as *const CanonicalTerm<G> as usize)];
                        memo.insert(
                            ptr,
                            combine_structural_u64(combine_structural_u64(tag, hl), hr),
                        );
                    }
                }
                CanonicalTerm::Not(b) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((b.as_ref(), false));
                    } else {
                        let hb = memo[&(b.as_ref() as *const CanonicalTerm<G> as usize)];
                        memo.insert(ptr, combine_structural_u64(tag, hb));
                    }
                }
                CanonicalTerm::Lam(ty, b)
                | CanonicalTerm::Forall(ty, b)
                | CanonicalTerm::Exists(ty, b) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((b.as_ref(), false));
                    } else {
                        let th = ty
                            .structural_hash_with_memo(&mut type_memo, &mut || {
                                Ok::<(), Infallible>(())
                            })
                            .expect("infallible type hash");
                        let hb = memo[&(b.as_ref() as *const CanonicalTerm<G> as usize)];
                        memo.insert(
                            ptr,
                            combine_structural_u64(combine_structural_u64(tag, th), hb),
                        );
                    }
                }
                CanonicalTerm::Eq(ty, l, r) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((r.as_ref(), false));
                        stack.push((l.as_ref(), false));
                    } else {
                        let th = ty
                            .structural_hash_with_memo(&mut type_memo, &mut || {
                                Ok::<(), Infallible>(())
                            })
                            .expect("infallible type hash");
                        let hl = memo[&(l.as_ref() as *const CanonicalTerm<G> as usize)];
                        let hr = memo[&(r.as_ref() as *const CanonicalTerm<G> as usize)];
                        memo.insert(
                            ptr,
                            combine_structural_u64(
                                combine_structural_u64(combine_structural_u64(tag, th), hl),
                                hr,
                            ),
                        );
                    }
                }
                CanonicalTerm::Bound(_)
                | CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => unreachable!("handled by leaf_term_hash"),
            }
        }
        state.write_u64(memo[&(self as *const CanonicalTerm<G> as usize)]);
    }
}

impl<G: Ord> Ord for CanonicalTerm<G> {
    fn cmp(&self, other: &Self) -> Ordering {
        if std::ptr::eq(self, other) {
            return Ordering::Equal;
        }
        let tag_ord = self.tag().cmp(&other.tag());
        if tag_ord != Ordering::Equal {
            return tag_ord;
        }
        match (self, other) {
            (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => return a.cmp(b),
            (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => return a.cmp(b),
            (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => return a.cmp(b),
            (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => return a.cmp(b),
            (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => return a.cmp(b),
            (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            | (CanonicalTerm::Truth, CanonicalTerm::Truth) => return Ordering::Equal,
            _ => {}
        }

        let mut stack = TermPairStack::new((self, other));
        let mut equal_seen: Option<HashSet<(usize, usize)>> = None;
        let mut steps = 0usize;
        while let Some((lhs, rhs)) = stack.pop() {
            if std::ptr::eq(lhs, rhs) {
                continue;
            }
            steps += 1;
            if steps > 16 {
                let pair = (
                    lhs as *const CanonicalTerm<G> as usize,
                    rhs as *const CanonicalTerm<G> as usize,
                );
                if !equal_seen.get_or_insert_with(HashSet::new).insert(pair) {
                    continue;
                }
            }
            let ord = match (lhs, rhs) {
                (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => a.cmp(b),
                (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => a.cmp(b),
                (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => a.cmp(b),
                (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => a.cmp(b),
                (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => a.cmp(b),
                (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                | (CanonicalTerm::Truth, CanonicalTerm::Truth) => Ordering::Equal,
                (CanonicalTerm::App(a, b), CanonicalTerm::App(c, d))
                | (CanonicalTerm::And(a, b), CanonicalTerm::And(c, d))
                | (CanonicalTerm::Or(a, b), CanonicalTerm::Or(c, d))
                | (CanonicalTerm::Imp(a, b), CanonicalTerm::Imp(c, d)) => {
                    if !Arc::ptr_eq(b, d) {
                        stack.push((b.as_ref(), d.as_ref()));
                    }
                    if !Arc::ptr_eq(a, c) {
                        stack.push((a.as_ref(), c.as_ref()));
                    }
                    Ordering::Equal
                }
                (CanonicalTerm::Lam(a, b), CanonicalTerm::Lam(c, d))
                | (CanonicalTerm::Forall(a, b), CanonicalTerm::Forall(c, d))
                | (CanonicalTerm::Exists(a, b), CanonicalTerm::Exists(c, d)) => {
                    let ty_ord = a.cmp(c);
                    if ty_ord != Ordering::Equal {
                        ty_ord
                    } else {
                        if !Arc::ptr_eq(b, d) {
                            stack.push((b.as_ref(), d.as_ref()));
                        }
                        Ordering::Equal
                    }
                }
                (CanonicalTerm::Not(a), CanonicalTerm::Not(b)) => {
                    if !Arc::ptr_eq(a, b) {
                        stack.push((a.as_ref(), b.as_ref()));
                    }
                    Ordering::Equal
                }
                (CanonicalTerm::Eq(a, b, c), CanonicalTerm::Eq(d, e, f)) => {
                    let ty_ord = a.cmp(d);
                    if ty_ord != Ordering::Equal {
                        ty_ord
                    } else {
                        if !Arc::ptr_eq(c, f) {
                            stack.push((c.as_ref(), f.as_ref()));
                        }
                        if !Arc::ptr_eq(b, e) {
                            stack.push((b.as_ref(), e.as_ref()));
                        }
                        Ordering::Equal
                    }
                }
                _ => lhs.tag().cmp(&rhs.tag()),
            };
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

impl<G: Ord> PartialOrd for CanonicalTerm<G> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Collect globals under a structural work allowance.
pub fn counted_canonical_globals<G: Clone + Ord>(
    allowance: u64,
    root: &CanonicalTerm<G>,
) -> (Result<BTreeSet<G>, CountedCoreFailure<Infallible>>, u64) {
    let mut rem = allowance;
    let mut out = BTreeSet::new();
    match counted_globals_go(&mut rem, root, &mut out) {
        Ok(()) => (Ok(out), rem),
        Err(e) => (Err(e), rem),
    }
}

fn counted_globals_go<G: Clone + Ord>(
    rem: &mut u64,
    root: &CanonicalTerm<G>,
    out: &mut BTreeSet<G>,
) -> Result<(), CountedCoreFailure<Infallible>> {
    let mut stack: Vec<&CanonicalTerm<G>> = vec![root];
    while let Some(term) = stack.pop() {
        *rem = consume_core_structural_work(*rem)?;
        match term {
            CanonicalTerm::Global(g) => {
                out.insert(g.clone());
            }
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Not(b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push(b.as_ref());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    Ok(())
}

/// Core traversal primitive mirroring `traverseCanonicalScope`.
pub fn traverse_canonical_scope<G, G2, E, FVisit, FGlobal, FReplace>(
    visit: &mut FVisit,
    global: &mut FGlobal,
    replace: &mut FReplace,
    depth: usize,
    term: &CanonicalTerm<G>,
) -> Result<CanonicalTerm<G2>, E>
where
    FVisit: FnMut() -> Result<(), E>,
    FGlobal: FnMut(&G) -> Result<CanonicalTerm<G2>, E>,
    FReplace: FnMut(&mut FVisit, usize, usize) -> Result<CanonicalTerm<G2>, E>,
{
    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>, u128),
        BuildApp,
        BuildLam(CoreType),
        BuildNot,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
    }

    let mut steps = vec![Step::Visit(term, depth as u128)];
    let mut values: Vec<CanonicalTerm<G2>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node, d) => {
                visit()?;
                match node {
                    CanonicalTerm::Bound(index) => {
                        if let Ok(d_usize) = usize::try_from(d) {
                            values.push(replace(visit, d_usize, *index)?);
                        } else {
                            // `d > usize::MAX`, so `*index < d` strictly holds for every `usize`.
                            values.push(CanonicalTerm::Bound(*index));
                        }
                    }
                    CanonicalTerm::Global(value) => {
                        values.push(global(value)?);
                    }
                    CanonicalTerm::Intrinsic(i) => values.push(CanonicalTerm::Intrinsic(*i)),
                    CanonicalTerm::LogicalSelect(ty) => {
                        values.push(CanonicalTerm::LogicalSelect(ty.clone()))
                    }
                    CanonicalTerm::OpaqueInteger(n) => {
                        values.push(CanonicalTerm::OpaqueInteger(n.clone()))
                    }
                    CanonicalTerm::Falsum => values.push(CanonicalTerm::Falsum),
                    CanonicalTerm::Truth => values.push(CanonicalTerm::Truth),
                    CanonicalTerm::App(f, a) => {
                        steps.push(Step::BuildApp);
                        steps.push(Step::Visit(a.as_ref(), d));
                        steps.push(Step::Visit(f.as_ref(), d));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::BuildLam(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), d + 1));
                    }
                    CanonicalTerm::Not(b) => {
                        steps.push(Step::BuildNot);
                        steps.push(Step::Visit(b.as_ref(), d));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::BuildAnd);
                        steps.push(Step::Visit(r.as_ref(), d));
                        steps.push(Step::Visit(l.as_ref(), d));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::BuildOr);
                        steps.push(Step::Visit(r.as_ref(), d));
                        steps.push(Step::Visit(l.as_ref(), d));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::BuildImp);
                        steps.push(Step::Visit(r.as_ref(), d));
                        steps.push(Step::Visit(l.as_ref(), d));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::BuildEq(ty.clone()));
                        steps.push(Step::Visit(r.as_ref(), d));
                        steps.push(Step::Visit(l.as_ref(), d));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::BuildForall(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), d + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::BuildExists(ty.clone()));
                        steps.push(Step::Visit(b.as_ref(), d + 1));
                    }
                }
            }
            Step::BuildApp => {
                let a2 = values.pop().expect("app rhs");
                let f2 = values.pop().expect("app lhs");
                values.push(CanonicalTerm::app(f2, a2));
            }
            Step::BuildLam(ty) => {
                let b2 = values.pop().expect("lam body");
                values.push(CanonicalTerm::lam(ty, b2));
            }
            Step::BuildNot => {
                let b2 = values.pop().expect("not body");
                values.push(CanonicalTerm::not(b2));
            }
            Step::BuildAnd => {
                let r2 = values.pop().expect("and rhs");
                let l2 = values.pop().expect("and lhs");
                values.push(CanonicalTerm::and(l2, r2));
            }
            Step::BuildOr => {
                let r2 = values.pop().expect("or rhs");
                let l2 = values.pop().expect("or lhs");
                values.push(CanonicalTerm::or(l2, r2));
            }
            Step::BuildImp => {
                let r2 = values.pop().expect("imp rhs");
                let l2 = values.pop().expect("imp lhs");
                values.push(CanonicalTerm::imp(l2, r2));
            }
            Step::BuildEq(ty) => {
                let r2 = values.pop().expect("eq rhs");
                let l2 = values.pop().expect("eq lhs");
                values.push(CanonicalTerm::eq_term(ty, l2, r2));
            }
            Step::BuildForall(ty) => {
                let b2 = values.pop().expect("forall body");
                values.push(CanonicalTerm::forall(ty, b2));
            }
            Step::BuildExists(ty) => {
                let b2 = values.pop().expect("exists body");
                values.push(CanonicalTerm::exists(ty, b2));
            }
        }
    }
    Ok(values.pop().expect("root traversed term"))
}

/// Unsealed infallible de Bruijn index shift.
///
/// Indices at or above `cutoff` saturate at `usize::MAX` instead of wrapping to
/// `0` or panicking; no addressable `CoreContext` can hold `usize::MAX` binders,
/// so saturated indices are unconditionally rejected by checked/replay APIs.
pub fn shift_canonical_with<G: Clone, E, FVisit>(
    visit: &mut FVisit,
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
) -> Result<CanonicalTerm<G>, E>
where
    FVisit: FnMut() -> Result<(), E>,
{
    traverse_canonical_scope(
        visit,
        &mut |g: &G| Ok(CanonicalTerm::Global(g.clone())),
        &mut |_v, cur_cutoff, index| {
            Ok(CanonicalTerm::Bound(if index >= cur_cutoff {
                index.saturating_add(amount)
            } else {
                index
            }))
        },
        cutoff,
        term,
    )
}

fn charge_term_budget(budget: &mut Option<&mut u64>) -> Result<(), CountedCoreFailure<Infallible>> {
    if let Some(rem) = budget.as_deref_mut() {
        *rem = consume_core_structural_work(*rem)?;
    }
    Ok(())
}

/// Compute the maximum free de Bruijn index (`None` if closed) for every unique
/// node in a `CanonicalTerm` DAG in O(V) visits, optionally charging `budget`.
pub(crate) fn compute_max_free_index_dag<G>(
    root: &CanonicalTerm<G>,
    budget: &mut Option<&mut u64>,
) -> Result<HashMap<usize, Option<usize>>, CountedCoreFailure<Infallible>> {
    Ok(index_free_variables(root, budget)?.max_free)
}

struct FreeIndex {
    max_free: HashMap<usize, Option<usize>>,
    shared: bool,
}

fn index_free_variables<G>(
    root: &CanonicalTerm<G>,
    budget: &mut Option<&mut u64>,
) -> Result<FreeIndex, CountedCoreFailure<Infallible>> {
    enum Task<'a, G> {
        Enter(&'a CanonicalTerm<G>),
        FinishUnary(usize),
        FinishBinary(usize),
        FinishBinder(usize),
    }

    let mut max_free: HashMap<usize, Option<usize>> = HashMap::new();
    let mut shared = false;
    // Pass child results directly to their parent. Looking them up again
    // by address would hash every edge a second time, even in a tree.
    let mut values = Vec::new();
    let mut stack = vec![Task::Enter(root)];
    while let Some(task) = stack.pop() {
        let (ptr, value) = match task {
            Task::Enter(node) => {
                let ptr = node as *const CanonicalTerm<G> as usize;
                if let Some(&cached) = max_free.get(&ptr) {
                    shared = true;
                    values.push(cached);
                    continue;
                }
                charge_term_budget(budget)?;
                match node {
                    CanonicalTerm::Bound(index) => (ptr, Some(*index)),
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => (ptr, None),
                    CanonicalTerm::Not(p) => {
                        stack.push(Task::FinishUnary(ptr));
                        stack.push(Task::Enter(p.as_ref()));
                        continue;
                    }
                    CanonicalTerm::App(l, r)
                    | CanonicalTerm::And(l, r)
                    | CanonicalTerm::Or(l, r)
                    | CanonicalTerm::Imp(l, r)
                    | CanonicalTerm::Eq(_, l, r) => {
                        stack.push(Task::FinishBinary(ptr));
                        stack.push(Task::Enter(r.as_ref()));
                        stack.push(Task::Enter(l.as_ref()));
                        continue;
                    }
                    CanonicalTerm::Lam(_, b)
                    | CanonicalTerm::Forall(_, b)
                    | CanonicalTerm::Exists(_, b) => {
                        stack.push(Task::FinishBinder(ptr));
                        stack.push(Task::Enter(b.as_ref()));
                        continue;
                    }
                }
            }
            Task::FinishUnary(ptr) => (ptr, values.pop().expect("unary child")),
            Task::FinishBinary(ptr) => {
                let r = values.pop().expect("right child");
                let l = values.pop().expect("left child");
                (ptr, l.max(r))
            }
            Task::FinishBinder(ptr) => {
                let body = values.pop().expect("binder body");
                (ptr, body.and_then(|m| m.checked_sub(1)))
            }
        };
        max_free.insert(ptr, value);
        values.push(value);
    }
    Ok(FreeIndex { max_free, shared })
}

pub(crate) enum TermNodeRef<'a, G> {
    Root(&'a CanonicalTerm<G>),
    Shared(&'a Arc<CanonicalTerm<G>>),
}

impl<'a, G: Clone> TermNodeRef<'a, G> {
    #[inline]
    pub(crate) fn as_ref(&self) -> &'a CanonicalTerm<G> {
        match *self {
            TermNodeRef::Root(t) => t,
            TermNodeRef::Shared(a) => a.as_ref(),
        }
    }

    #[inline]
    pub(crate) fn to_arc(&self) -> Arc<CanonicalTerm<G>> {
        match self {
            TermNodeRef::Root(t) => Arc::new((*t).clone()),
            TermNodeRef::Shared(a) => Arc::clone(a),
        }
    }
}

fn shift_canonical_dag_with_max_free<G: Clone>(
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
    index: &FreeIndex,
    budget: &mut Option<&mut u64>,
) -> Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>> {
    let max_free = &index.max_free;
    let root_ptr = term as *const CanonicalTerm<G> as usize;
    if amount == 0
        || max_free
            .get(&root_ptr)
            .copied()
            .flatten()
            .is_none_or(|m| (m as u128) < cutoff as u128)
    {
        return Ok(term.clone());
    }

    enum Step<'a, G> {
        Visit(TermNodeRef<'a, G>, u128),
        FinishApp(usize, u128),
        FinishLam(usize, u128, CoreType),
        FinishNot(usize, u128),
        FinishAnd(usize, u128),
        FinishOr(usize, u128),
        FinishImp(usize, u128),
        FinishEq(usize, u128, CoreType),
        FinishForall(usize, u128, CoreType),
        FinishExists(usize, u128, CoreType),
    }

    let mut memo: HashMap<(usize, u128), Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut steps = vec![Step::Visit(TermNodeRef::Root(term), cutoff as u128)];
    let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
    while let Some(step) = steps.pop() {
        let (ptr, depth, result) = match step {
            Step::Visit(node_ref, d) => {
                charge_term_budget(budget)?;
                let node = node_ref.as_ref();
                let ptr = node as *const CanonicalTerm<G> as usize;
                // O(1) closed/below-cutoff subterm short-circuit preserving full Arc sharing!
                if max_free
                    .get(&ptr)
                    .copied()
                    .flatten()
                    .is_none_or(|m| (m as u128) < d)
                {
                    values.push(node_ref.to_arc());
                    continue;
                }
                // The free-index scan visits every input edge. Without a
                // repeated node, no (address, depth) lookup can ever hit.
                // References held by an outer normalizer are irrelevant.
                if index.shared {
                    if let Some(cached) = memo.get(&(ptr, d)) {
                        values.push(Arc::clone(cached));
                        continue;
                    }
                }
                match node {
                    CanonicalTerm::Bound(index) => {
                        let shifted = if (*index as u128) >= d {
                            index.saturating_add(amount)
                        } else {
                            *index
                        };
                        (ptr, d, Arc::new(CanonicalTerm::Bound(shifted)))
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => (ptr, d, node_ref.to_arc()),
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::FinishApp(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                        continue;
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::FinishLam(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                        continue;
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(p), d));
                        continue;
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                        continue;
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                        continue;
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                        continue;
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                        continue;
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::FinishForall(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                        continue;
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::FinishExists(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                        continue;
                    }
                }
            }
            Step::FinishApp(ptr, d) => {
                let r = values.pop().expect("app rhs");
                let l = values.pop().expect("app lhs");
                (ptr, d, Arc::new(CanonicalTerm::App(l, r)))
            }
            Step::FinishLam(ptr, d, ty) => {
                let b = values.pop().expect("lam body");
                (ptr, d, Arc::new(CanonicalTerm::Lam(ty, b)))
            }
            Step::FinishNot(ptr, d) => {
                let p = values.pop().expect("not body");
                (ptr, d, Arc::new(CanonicalTerm::Not(p)))
            }
            Step::FinishAnd(ptr, d) => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                (ptr, d, Arc::new(CanonicalTerm::And(l, r)))
            }
            Step::FinishOr(ptr, d) => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                (ptr, d, Arc::new(CanonicalTerm::Or(l, r)))
            }
            Step::FinishImp(ptr, d) => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                (ptr, d, Arc::new(CanonicalTerm::Imp(l, r)))
            }
            Step::FinishEq(ptr, d, ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                (ptr, d, Arc::new(CanonicalTerm::Eq(ty, l, r)))
            }
            Step::FinishForall(ptr, d, ty) => {
                let b = values.pop().expect("forall body");
                (ptr, d, Arc::new(CanonicalTerm::Forall(ty, b)))
            }
            Step::FinishExists(ptr, d, ty) => {
                let b = values.pop().expect("exists body");
                (ptr, d, Arc::new(CanonicalTerm::Exists(ty, b)))
            }
        };
        if index.shared {
            memo.insert((ptr, depth), Arc::clone(&result));
        }
        values.push(result);
    }
    let root = values.pop().expect("shifted root");
    drop(memo);
    Ok(Arc::try_unwrap(root).unwrap_or_else(|a| (*a).clone()))
}

/// Bounded small-tree fast path for uncounted `shift_canonical` (`R16-G7-P1-3`):
/// returns `Some((changed, result))` without allocating any `HashMap` or worklist
/// when the tree has `<= 32` visited nodes, or `None` to fall back to the O(V) DAG path.
fn try_shift_small_arc<G: Clone>(
    amount: usize,
    cutoff: u128,
    node: &Arc<CanonicalTerm<G>>,
    rem: &mut usize,
) -> Option<(bool, Arc<CanonicalTerm<G>>)> {
    if *rem == 0 {
        return None;
    }
    *rem -= 1;
    match node.as_ref() {
        CanonicalTerm::Bound(index) => {
            if (*index as u128) >= cutoff {
                let shifted = index.saturating_add(amount);
                if shifted == *index {
                    Some((false, Arc::clone(node)))
                } else {
                    Some((true, Arc::new(CanonicalTerm::Bound(shifted))))
                }
            } else {
                Some((false, Arc::clone(node)))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => Some((false, Arc::clone(node))),
        CanonicalTerm::App(l, r) => {
            let (cl, nl) = try_shift_small_arc(amount, cutoff, l, rem)?;
            let (cr, nr) = try_shift_small_arc(amount, cutoff, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::App(nl, nr))))
            }
        }
        CanonicalTerm::Lam(ty, b) => {
            let (cb, nb) = try_shift_small_arc(amount, cutoff + 1, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Lam(ty.clone(), nb))))
            }
        }
        CanonicalTerm::Not(p) => {
            let (cp, np) = try_shift_small_arc(amount, cutoff, p, rem)?;
            if !cp {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Not(np))))
            }
        }
        CanonicalTerm::And(l, r) => {
            let (cl, nl) = try_shift_small_arc(amount, cutoff, l, rem)?;
            let (cr, nr) = try_shift_small_arc(amount, cutoff, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::And(nl, nr))))
            }
        }
        CanonicalTerm::Or(l, r) => {
            let (cl, nl) = try_shift_small_arc(amount, cutoff, l, rem)?;
            let (cr, nr) = try_shift_small_arc(amount, cutoff, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Or(nl, nr))))
            }
        }
        CanonicalTerm::Imp(l, r) => {
            let (cl, nl) = try_shift_small_arc(amount, cutoff, l, rem)?;
            let (cr, nr) = try_shift_small_arc(amount, cutoff, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Imp(nl, nr))))
            }
        }
        CanonicalTerm::Eq(ty, l, r) => {
            let (cl, nl) = try_shift_small_arc(amount, cutoff, l, rem)?;
            let (cr, nr) = try_shift_small_arc(amount, cutoff, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Eq(ty.clone(), nl, nr))))
            }
        }
        CanonicalTerm::Forall(ty, b) => {
            let (cb, nb) = try_shift_small_arc(amount, cutoff + 1, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Forall(ty.clone(), nb))))
            }
        }
        CanonicalTerm::Exists(ty, b) => {
            let (cb, nb) = try_shift_small_arc(amount, cutoff + 1, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Exists(ty.clone(), nb))))
            }
        }
    }
}

fn try_shift_small_root<G: Clone>(
    amount: usize,
    cutoff: u128,
    term: &CanonicalTerm<G>,
) -> Option<CanonicalTerm<G>> {
    let mut rem = 32usize;
    match term {
        CanonicalTerm::Bound(index) => {
            let shifted = if (*index as u128) >= cutoff {
                index.saturating_add(amount)
            } else {
                *index
            };
            Some(CanonicalTerm::Bound(shifted))
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => Some(term.clone()),
        CanonicalTerm::App(l, r) => {
            let (_, nl) = try_shift_small_arc(amount, cutoff, l, &mut rem)?;
            let (_, nr) = try_shift_small_arc(amount, cutoff, r, &mut rem)?;
            Some(CanonicalTerm::App(nl, nr))
        }
        CanonicalTerm::Lam(ty, b) => {
            let (_, nb) = try_shift_small_arc(amount, cutoff + 1, b, &mut rem)?;
            Some(CanonicalTerm::Lam(ty.clone(), nb))
        }
        CanonicalTerm::Not(p) => {
            let (_, np) = try_shift_small_arc(amount, cutoff, p, &mut rem)?;
            Some(CanonicalTerm::Not(np))
        }
        CanonicalTerm::And(l, r) => {
            let (_, nl) = try_shift_small_arc(amount, cutoff, l, &mut rem)?;
            let (_, nr) = try_shift_small_arc(amount, cutoff, r, &mut rem)?;
            Some(CanonicalTerm::And(nl, nr))
        }
        CanonicalTerm::Or(l, r) => {
            let (_, nl) = try_shift_small_arc(amount, cutoff, l, &mut rem)?;
            let (_, nr) = try_shift_small_arc(amount, cutoff, r, &mut rem)?;
            Some(CanonicalTerm::Or(nl, nr))
        }
        CanonicalTerm::Imp(l, r) => {
            let (_, nl) = try_shift_small_arc(amount, cutoff, l, &mut rem)?;
            let (_, nr) = try_shift_small_arc(amount, cutoff, r, &mut rem)?;
            Some(CanonicalTerm::Imp(nl, nr))
        }
        CanonicalTerm::Eq(ty, l, r) => {
            let (_, nl) = try_shift_small_arc(amount, cutoff, l, &mut rem)?;
            let (_, nr) = try_shift_small_arc(amount, cutoff, r, &mut rem)?;
            Some(CanonicalTerm::Eq(ty.clone(), nl, nr))
        }
        CanonicalTerm::Forall(ty, b) => {
            let (_, nb) = try_shift_small_arc(amount, cutoff + 1, b, &mut rem)?;
            Some(CanonicalTerm::Forall(ty.clone(), nb))
        }
        CanonicalTerm::Exists(ty, b) => {
            let (_, nb) = try_shift_small_arc(amount, cutoff + 1, b, &mut rem)?;
            Some(CanonicalTerm::Exists(ty.clone(), nb))
        }
    }
}

fn shift_canonical_dag_inner<G: Clone>(
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
    mut budget: Option<&mut u64>,
) -> Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>> {
    if amount == 0 {
        charge_term_budget(&mut budget)?;
        return Ok(term.clone());
    }
    if budget.is_none() {
        if let Some(fast) = try_shift_small_root(amount, cutoff as u128, term) {
            return Ok(fast);
        }
    }
    let max_free = index_free_variables(term, &mut budget)?;
    shift_canonical_dag_with_max_free(amount, cutoff, term, &max_free, &mut budget)
}

/// Iterative, `Arc`-sharing DAG-memoized uncounted shift with O(1) closed-subterm
/// short-circuiting so shared diamond DAGs stay linear instead of expanding.
pub fn shift_canonical<G: Clone>(
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
) -> CanonicalTerm<G> {
    shift_canonical_dag_inner(amount, cutoff, term, None)
        .expect("unbudgeted shift_canonical cannot exhaust work")
}

/// Iterative, `Arc`-sharing DAG-memoized conversion from `CanonicalTerm<Infallible>`
/// to any global namespace `G` without expanding shared DAGs.
pub(crate) fn eliminate_void_term<G>(term: &CanonicalTerm<Infallible>) -> CanonicalTerm<G> {
    enum Step<'a> {
        Visit(&'a CanonicalTerm<Infallible>),
        FinishApp(usize),
        FinishLam(usize, CoreType),
        FinishNot(usize),
        FinishAnd(usize),
        FinishOr(usize),
        FinishImp(usize),
        FinishEq(usize, CoreType),
        FinishForall(usize, CoreType),
        FinishExists(usize, CoreType),
    }

    let mut memo: HashMap<usize, Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut steps = vec![Step::Visit(term)];
    let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node) => {
                let ptr = node as *const CanonicalTerm<Infallible> as usize;
                if let Some(cached) = memo.get(&ptr) {
                    values.push(Arc::clone(cached));
                    continue;
                }
                match node {
                    CanonicalTerm::Bound(i) => {
                        let res = Arc::new(CanonicalTerm::Bound(*i));
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::Global(never) => match *never {},
                    CanonicalTerm::Intrinsic(tag) => {
                        let res = Arc::new(CanonicalTerm::Intrinsic(*tag));
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::LogicalSelect(ty) => {
                        let res = Arc::new(CanonicalTerm::LogicalSelect(ty.clone()));
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::OpaqueInteger(n) => {
                        let res = Arc::new(CanonicalTerm::OpaqueInteger(n.clone()));
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::Falsum => {
                        let res = Arc::new(CanonicalTerm::Falsum);
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::Truth => {
                        let res = Arc::new(CanonicalTerm::Truth);
                        memo.insert(ptr, Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::FinishApp(ptr));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::FinishLam(ptr, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(ptr));
                        steps.push(Step::Visit(p.as_ref()));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(ptr));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(ptr));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(ptr));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(ptr, ty.clone()));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::FinishForall(ptr, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::FinishExists(ptr, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                }
            }
            Step::FinishApp(ptr) => {
                let r = values.pop().expect("app rhs");
                let l = values.pop().expect("app lhs");
                let res = Arc::new(CanonicalTerm::App(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishLam(ptr, ty) => {
                let b = values.pop().expect("lam body");
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishNot(ptr) => {
                let p = values.pop().expect("not body");
                let res = Arc::new(CanonicalTerm::Not(p));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishAnd(ptr) => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                let res = Arc::new(CanonicalTerm::And(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishOr(ptr) => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                let res = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishImp(ptr) => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                let res = Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishEq(ptr, ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishForall(ptr, ty) => {
                let b = values.pop().expect("forall body");
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishExists(ptr, ty) => {
                let b = values.pop().expect("exists body");
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
        }
    }
    let root = values.pop().expect("void-eliminated root");
    drop(memo);
    Arc::try_unwrap(root).unwrap_or_else(|_| unreachable!("root arc is uniquely owned"))
}

pub fn counted_shift_canonical<G: Clone>(
    available: u64,
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
) -> (
    Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let mut rem = available;
    let res = shift_canonical_dag_inner(amount, cutoff, term, Some(&mut rem));
    (res, rem)
}

pub fn instantiate_canonical_with<G: Clone, E, FVisit>(
    visit: &mut FVisit,
    initial_depth: usize,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> Result<CanonicalTerm<G>, E>
where
    FVisit: FnMut() -> Result<(), E>,
{
    traverse_canonical_scope(
        visit,
        &mut |g: &G| Ok(CanonicalTerm::Global(g.clone())),
        &mut |v, depth, index| {
            if index == depth {
                shift_canonical_with(v, depth, 0, argument)
            } else if index > depth {
                Ok(CanonicalTerm::Bound(index - 1))
            } else {
                Ok(CanonicalTerm::Bound(index))
            }
        },
        initial_depth,
        body,
    )
}

pub fn instantiate_canonical<G: Clone>(
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> CanonicalTerm<G> {
    instantiate_canonical_at(0, argument, body)
}

fn instantiate_canonical_dag_inner<G: Clone>(
    initial_depth: usize,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
    mut budget: Option<&mut u64>,
) -> Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>> {
    let body_max_free = compute_max_free_index_dag(body, &mut budget)?;
    let root_ptr = body as *const CanonicalTerm<G> as usize;
    if body_max_free
        .get(&root_ptr)
        .copied()
        .flatten()
        .is_none_or(|m| (m as u128) < initial_depth as u128)
    {
        return Ok(body.clone());
    }

    enum Step<'a, G> {
        Visit(TermNodeRef<'a, G>, u128),
        FinishApp(usize, u128),
        FinishLam(usize, u128, CoreType),
        FinishNot(usize, u128),
        FinishAnd(usize, u128),
        FinishOr(usize, u128),
        FinishImp(usize, u128),
        FinishEq(usize, u128, CoreType),
        FinishForall(usize, u128, CoreType),
        FinishExists(usize, u128, CoreType),
    }

    let mut arg_max_free: Option<FreeIndex> = None;
    let mut arg_base_arc: Option<Arc<CanonicalTerm<G>>> = None;
    let mut shifted_args: HashMap<usize, Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut memo: HashMap<(usize, u128), Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut steps = vec![Step::Visit(TermNodeRef::Root(body), initial_depth as u128)];
    let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node_ref, d) => {
                charge_term_budget(&mut budget)?;
                let node = node_ref.as_ref();
                let ptr = node as *const CanonicalTerm<G> as usize;
                // O(1) short-circuit when no free index in `node` is `>= d`.
                if body_max_free
                    .get(&ptr)
                    .copied()
                    .flatten()
                    .is_none_or(|m| (m as u128) < d)
                {
                    values.push(node_ref.to_arc());
                    continue;
                }
                if let Some(cached) = memo.get(&(ptr, d)) {
                    values.push(Arc::clone(cached));
                    continue;
                }
                match node {
                    CanonicalTerm::Bound(index) => {
                        let idx_u128 = *index as u128;
                        let res = if idx_u128 == d {
                            let d_usize =
                                usize::try_from(d).expect("index == d implies d <= usize::MAX");
                            if d_usize == 0 {
                                Arc::clone(
                                    arg_base_arc.get_or_insert_with(|| Arc::new(argument.clone())),
                                )
                            } else {
                                if arg_max_free.is_none() {
                                    arg_max_free =
                                        Some(index_free_variables(argument, &mut budget)?);
                                }
                                let amf = arg_max_free.as_ref().expect("computed arg_max_free");
                                let arg_ptr = argument as *const CanonicalTerm<G> as usize;
                                if amf.max_free.get(&arg_ptr).copied().flatten().is_none() {
                                    // Argument is closed: reuse one shared Arc at every depth!
                                    Arc::clone(
                                        arg_base_arc
                                            .get_or_insert_with(|| Arc::new(argument.clone())),
                                    )
                                } else if let Some(cached_arg) = shifted_args.get(&d_usize) {
                                    Arc::clone(cached_arg)
                                } else {
                                    let shifted = Arc::new(shift_canonical_dag_with_max_free(
                                        d_usize,
                                        0,
                                        argument,
                                        amf,
                                        &mut budget,
                                    )?);
                                    shifted_args.insert(d_usize, Arc::clone(&shifted));
                                    shifted
                                }
                            }
                        } else if idx_u128 > d {
                            Arc::new(CanonicalTerm::Bound(*index - 1))
                        } else {
                            Arc::new(CanonicalTerm::Bound(*index))
                        };
                        memo.insert((ptr, d), Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let res = node_ref.to_arc();
                        memo.insert((ptr, d), Arc::clone(&res));
                        values.push(res);
                    }
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::FinishApp(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::FinishLam(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(p), d));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(ptr, d));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), d));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), d));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::FinishForall(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::FinishExists(ptr, d, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), d + 1));
                    }
                }
            }
            Step::FinishApp(ptr, d) => {
                let r = values.pop().expect("app rhs");
                let l = values.pop().expect("app lhs");
                let res = Arc::new(CanonicalTerm::App(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishLam(ptr, d, ty) => {
                let b = values.pop().expect("lam body");
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishNot(ptr, d) => {
                let p = values.pop().expect("not body");
                let res = Arc::new(CanonicalTerm::Not(p));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishAnd(ptr, d) => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                let res = Arc::new(CanonicalTerm::And(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishOr(ptr, d) => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                let res = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishImp(ptr, d) => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                let res = Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishEq(ptr, d, ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishForall(ptr, d, ty) => {
                let b = values.pop().expect("forall body");
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
            Step::FinishExists(ptr, d, ty) => {
                let b = values.pop().expect("exists body");
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                values.push(res);
            }
        }
    }
    let root = values.pop().expect("instantiated root");
    drop(memo);
    Ok(Arc::try_unwrap(root).unwrap_or_else(|a| (*a).clone()))
}

/// Bounded small-tree fast path for uncounted `instantiate_canonical_at` (`R16-G7-P1-3`):
/// handles leaves and small trees (`<= 32` visited nodes, at most one shifted-arg copy per
/// hit) with zero `HashMap`/worklist allocations, falling back to the O(V) DAG path otherwise.
fn try_instantiate_small_arc<G: Clone>(
    depth: u128,
    argument: &CanonicalTerm<G>,
    node: &Arc<CanonicalTerm<G>>,
    rem: &mut usize,
) -> Option<(bool, Arc<CanonicalTerm<G>>)> {
    if *rem == 0 {
        return None;
    }
    *rem -= 1;
    match node.as_ref() {
        CanonicalTerm::Bound(index) => {
            let idx_u128 = *index as u128;
            if idx_u128 == depth {
                let d_usize = usize::try_from(depth).ok()?;
                let inst = if d_usize == 0 {
                    argument.clone()
                } else {
                    try_shift_small_root(d_usize, 0, argument)?
                };
                Some((true, Arc::new(inst)))
            } else if idx_u128 > depth {
                Some((true, Arc::new(CanonicalTerm::Bound(index - 1))))
            } else {
                Some((false, Arc::clone(node)))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => Some((false, Arc::clone(node))),
        CanonicalTerm::App(l, r) => {
            let (cl, nl) = try_instantiate_small_arc(depth, argument, l, rem)?;
            let (cr, nr) = try_instantiate_small_arc(depth, argument, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::App(nl, nr))))
            }
        }
        CanonicalTerm::Lam(ty, b) => {
            let (cb, nb) = try_instantiate_small_arc(depth + 1, argument, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Lam(ty.clone(), nb))))
            }
        }
        CanonicalTerm::Not(p) => {
            let (cp, np) = try_instantiate_small_arc(depth, argument, p, rem)?;
            if !cp {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Not(np))))
            }
        }
        CanonicalTerm::And(l, r) => {
            let (cl, nl) = try_instantiate_small_arc(depth, argument, l, rem)?;
            let (cr, nr) = try_instantiate_small_arc(depth, argument, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::And(nl, nr))))
            }
        }
        CanonicalTerm::Or(l, r) => {
            let (cl, nl) = try_instantiate_small_arc(depth, argument, l, rem)?;
            let (cr, nr) = try_instantiate_small_arc(depth, argument, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Or(nl, nr))))
            }
        }
        CanonicalTerm::Imp(l, r) => {
            let (cl, nl) = try_instantiate_small_arc(depth, argument, l, rem)?;
            let (cr, nr) = try_instantiate_small_arc(depth, argument, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Imp(nl, nr))))
            }
        }
        CanonicalTerm::Eq(ty, l, r) => {
            let (cl, nl) = try_instantiate_small_arc(depth, argument, l, rem)?;
            let (cr, nr) = try_instantiate_small_arc(depth, argument, r, rem)?;
            if !cl && !cr {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Eq(ty.clone(), nl, nr))))
            }
        }
        CanonicalTerm::Forall(ty, b) => {
            let (cb, nb) = try_instantiate_small_arc(depth + 1, argument, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Forall(ty.clone(), nb))))
            }
        }
        CanonicalTerm::Exists(ty, b) => {
            let (cb, nb) = try_instantiate_small_arc(depth + 1, argument, b, rem)?;
            if !cb {
                Some((false, Arc::clone(node)))
            } else {
                Some((true, Arc::new(CanonicalTerm::Exists(ty.clone(), nb))))
            }
        }
    }
}

fn try_instantiate_small_root<G: Clone>(
    depth: u128,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> Option<CanonicalTerm<G>> {
    let mut rem = 32usize;
    match body {
        CanonicalTerm::Bound(index) => {
            let idx_u128 = *index as u128;
            if idx_u128 == depth {
                let d_usize = usize::try_from(depth).ok()?;
                if d_usize == 0 {
                    Some(argument.clone())
                } else {
                    try_shift_small_root(d_usize, 0, argument)
                }
            } else if idx_u128 > depth {
                Some(CanonicalTerm::Bound(index - 1))
            } else {
                Some(CanonicalTerm::Bound(*index))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => Some(body.clone()),
        CanonicalTerm::App(l, r) => {
            let (_, nl) = try_instantiate_small_arc(depth, argument, l, &mut rem)?;
            let (_, nr) = try_instantiate_small_arc(depth, argument, r, &mut rem)?;
            Some(CanonicalTerm::App(nl, nr))
        }
        CanonicalTerm::Lam(ty, b) => {
            let (_, nb) = try_instantiate_small_arc(depth + 1, argument, b, &mut rem)?;
            Some(CanonicalTerm::Lam(ty.clone(), nb))
        }
        CanonicalTerm::Not(p) => {
            let (_, np) = try_instantiate_small_arc(depth, argument, p, &mut rem)?;
            Some(CanonicalTerm::Not(np))
        }
        CanonicalTerm::And(l, r) => {
            let (_, nl) = try_instantiate_small_arc(depth, argument, l, &mut rem)?;
            let (_, nr) = try_instantiate_small_arc(depth, argument, r, &mut rem)?;
            Some(CanonicalTerm::And(nl, nr))
        }
        CanonicalTerm::Or(l, r) => {
            let (_, nl) = try_instantiate_small_arc(depth, argument, l, &mut rem)?;
            let (_, nr) = try_instantiate_small_arc(depth, argument, r, &mut rem)?;
            Some(CanonicalTerm::Or(nl, nr))
        }
        CanonicalTerm::Imp(l, r) => {
            let (_, nl) = try_instantiate_small_arc(depth, argument, l, &mut rem)?;
            let (_, nr) = try_instantiate_small_arc(depth, argument, r, &mut rem)?;
            Some(CanonicalTerm::Imp(nl, nr))
        }
        CanonicalTerm::Eq(ty, l, r) => {
            let (_, nl) = try_instantiate_small_arc(depth, argument, l, &mut rem)?;
            let (_, nr) = try_instantiate_small_arc(depth, argument, r, &mut rem)?;
            Some(CanonicalTerm::Eq(ty.clone(), nl, nr))
        }
        CanonicalTerm::Forall(ty, b) => {
            let (_, nb) = try_instantiate_small_arc(depth + 1, argument, b, &mut rem)?;
            Some(CanonicalTerm::Forall(ty.clone(), nb))
        }
        CanonicalTerm::Exists(ty, b) => {
            let (_, nb) = try_instantiate_small_arc(depth + 1, argument, b, &mut rem)?;
            Some(CanonicalTerm::Exists(ty.clone(), nb))
        }
    }
}

/// Iterative, `Arc`-sharing DAG-memoized uncounted instantiation preserving
/// structural sharing across both shared body DAGs and repeated/closed argument occurrences.
pub fn instantiate_canonical_at<G: Clone>(
    initial_depth: usize,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> CanonicalTerm<G> {
    if let Some(fast) = try_instantiate_small_root(initial_depth as u128, argument, body) {
        return fast;
    }
    instantiate_canonical_dag_inner(initial_depth, argument, body, None)
        .expect("unbudgeted instantiate_canonical_at cannot exhaust work")
}

pub fn counted_instantiate_canonical<G: Clone>(
    available: u64,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> (
    Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>>,
    u64,
) {
    counted_instantiate_canonical_at(available, 0, argument, body)
}

pub fn counted_instantiate_canonical_at<G: Clone>(
    available: u64,
    initial_depth: usize,
    argument: &CanonicalTerm<G>,
    body: &CanonicalTerm<G>,
) -> (
    Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>>,
    u64,
) {
    let mut rem = available;
    let res = instantiate_canonical_dag_inner(initial_depth, argument, body, Some(&mut rem));
    (res, rem)
}

pub fn counted_instantiate_canonical_prefix<G: Clone>(
    available: u64,
    arguments: &[CanonicalTerm<G>],
    body: &CanonicalTerm<G>,
) -> (
    Result<CanonicalTerm<G>, CountedCoreFailure<Infallible>>,
    u64,
) {
    counted_instantiate_canonical_parameters(
        available,
        arguments.len(),
        &|slot| Ok(arguments[slot].clone()),
        body,
    )
}

pub fn counted_instantiate_canonical_slots<G: Clone>(
    available: u64,
    arity: usize,
    arguments: &BTreeMap<usize, CanonicalTerm<G>>,
    body: &CanonicalTerm<G>,
) -> (Result<CanonicalTerm<G>, CountedCoreFailure<usize>>, u64) {
    counted_instantiate_canonical_parameters(
        available,
        arity,
        &|slot| arguments.get(&slot).cloned().ok_or(slot),
        body,
    )
}

fn counted_instantiate_canonical_parameters<G: Clone, E>(
    available: u64,
    arity: usize,
    argument_at: &dyn Fn(usize) -> Result<CanonicalTerm<G>, E>,
    body: &CanonicalTerm<G>,
) -> (Result<CanonicalTerm<G>, CountedCoreFailure<E>>, u64) {
    let mut rem = available;
    let mut memo: BTreeMap<(usize, usize), CanonicalTerm<G>> = BTreeMap::new();
    let res = traverse_canonical_scope(
        &mut || {
            rem = consume_core_structural_work(rem)?;
            Ok(())
        },
        &mut |g: &G| Ok(CanonicalTerm::Global(g.clone())),
        &mut |visit, depth, index| {
            if index < depth {
                Ok(CanonicalTerm::Bound(index))
            } else if index - depth >= arity {
                Ok(CanonicalTerm::Bound(index - arity))
            } else {
                let formal = index - depth;
                visit()?;
                if let Some(cached) = memo.get(&(formal, depth)) {
                    return Ok(cached.clone());
                }
                let arg = argument_at(formal).map_err(CountedCoreFailure::OperationFailed)?;
                let shifted = if depth == 0 {
                    arg
                } else {
                    shift_canonical_with(visit, depth, 0, &arg)?
                };
                visit()?;
                memo.insert((formal, depth), shifted.clone());
                Ok(shifted)
            }
        },
        0,
        body,
    );
    (res, rem)
}

pub fn canonical_free_indices_with<G, E, FVisit>(
    visit: &mut FVisit,
    term: &CanonicalTerm<G>,
) -> Result<BTreeSet<usize>, E>
where
    G: Clone,
    FVisit: FnMut() -> Result<(), E>,
{
    let mut free = BTreeSet::new();
    let _ = traverse_canonical_scope(
        visit,
        &mut |g: &G| Ok(CanonicalTerm::Global(g.clone())),
        &mut |_v, depth, index| {
            if index >= depth {
                free.insert(index - depth);
            }
            Ok(CanonicalTerm::Bound(index))
        },
        0,
        term,
    )?;
    Ok(free)
}

pub fn canonical_closed_with<G, E, FCharge>(
    charge: &mut FCharge,
    term: &CanonicalTerm<G>,
) -> Result<bool, E>
where
    FCharge: FnMut() -> Result<(), E>,
{
    let mut stack: Vec<(&CanonicalTerm<G>, u128)> = vec![(term, 0)];
    while let Some((value, depth)) = stack.pop() {
        charge()?;
        match value {
            CanonicalTerm::Bound(index) => {
                if (*index as u128) >= depth {
                    return Ok(false);
                }
            }
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push((b.as_ref(), depth + 1));
            }
            CanonicalTerm::Not(b) => {
                stack.push((b.as_ref(), depth));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    Ok(true)
}

pub fn compare_canonical_with<G: Ord, E, FCharge>(
    charge: &mut FCharge,
    left: &CanonicalTerm<G>,
    right: &CanonicalTerm<G>,
) -> Result<Ordering, E>
where
    FCharge: FnMut() -> Result<(), E>,
{
    enum CmpTask<'a, G> {
        Type(&'a CoreType, &'a CoreType),
        Term(&'a CanonicalTerm<G>, &'a CanonicalTerm<G>),
    }

    let mut stack = vec![CmpTask::Term(left, right)];
    while let Some(task) = stack.pop() {
        charge()?;
        match task {
            CmpTask::Type(lhs, rhs) => match (lhs, rhs) {
                (CoreType::Arrow(a, b), CoreType::Arrow(c, d)) => {
                    stack.push(CmpTask::Type(b.as_ref(), d.as_ref()));
                    stack.push(CmpTask::Type(a.as_ref(), c.as_ref()));
                }
                _ => {
                    let ord = lhs.tag().cmp(&rhs.tag());
                    if ord != Ordering::Equal {
                        return Ok(ord);
                    }
                }
            },
            CmpTask::Term(lhs, rhs) => {
                let ord = match (lhs, rhs) {
                    (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) => a.cmp(b),
                    (CanonicalTerm::Global(a), CanonicalTerm::Global(b)) => a.cmp(b),
                    (CanonicalTerm::Intrinsic(a), CanonicalTerm::Intrinsic(b)) => a.cmp(b),
                    (CanonicalTerm::LogicalSelect(a), CanonicalTerm::LogicalSelect(b)) => {
                        stack.push(CmpTask::Type(a, b));
                        Ordering::Equal
                    }
                    (CanonicalTerm::OpaqueInteger(a), CanonicalTerm::OpaqueInteger(b)) => a.cmp(b),
                    (CanonicalTerm::App(a, b), CanonicalTerm::App(c, d))
                    | (CanonicalTerm::And(a, b), CanonicalTerm::And(c, d))
                    | (CanonicalTerm::Or(a, b), CanonicalTerm::Or(c, d))
                    | (CanonicalTerm::Imp(a, b), CanonicalTerm::Imp(c, d)) => {
                        stack.push(CmpTask::Term(b.as_ref(), d.as_ref()));
                        stack.push(CmpTask::Term(a.as_ref(), c.as_ref()));
                        Ordering::Equal
                    }
                    (CanonicalTerm::Lam(a, b), CanonicalTerm::Lam(c, d))
                    | (CanonicalTerm::Forall(a, b), CanonicalTerm::Forall(c, d))
                    | (CanonicalTerm::Exists(a, b), CanonicalTerm::Exists(c, d)) => {
                        stack.push(CmpTask::Term(b.as_ref(), d.as_ref()));
                        stack.push(CmpTask::Type(a, c));
                        Ordering::Equal
                    }
                    (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                    | (CanonicalTerm::Truth, CanonicalTerm::Truth) => Ordering::Equal,
                    (CanonicalTerm::Not(a), CanonicalTerm::Not(b)) => {
                        stack.push(CmpTask::Term(a.as_ref(), b.as_ref()));
                        Ordering::Equal
                    }
                    (CanonicalTerm::Eq(a, b, c), CanonicalTerm::Eq(d, e, f)) => {
                        stack.push(CmpTask::Term(c.as_ref(), f.as_ref()));
                        stack.push(CmpTask::Term(b.as_ref(), e.as_ref()));
                        stack.push(CmpTask::Type(a, d));
                        Ordering::Equal
                    }
                    _ => lhs.tag().cmp(&rhs.tag()),
                };
                if ord != Ordering::Equal {
                    return Ok(ord);
                }
            }
        }
    }
    Ok(Ordering::Equal)
}

pub fn beta_normalize_canonical<G: Clone>(term: &CanonicalTerm<G>) -> CanonicalTerm<G> {
    const MAX_BETA_STEPS: usize = 200_000;
    // Shared structural/instantiation work cap aligned with Haskell `productionConversionOperationLimit`
    // so open-argument duplication at distinct binder depths (`3 * 2^k - 2` shifted nodes in `k`
    // contractions) cannot cause exponential allocation/OOM (`R12-G1-1`).
    const MAX_BETA_WORK: u64 = 2_000_000;
    enum Step<G> {
        Eval(Arc<CanonicalTerm<G>>),
        FinishApp(usize),
        BuildLam(usize, CoreType),
        BuildNot(usize),
        BuildAnd(usize),
        BuildOr(usize),
        BuildImp(usize),
        BuildEq(usize, CoreType),
        BuildForall(usize, CoreType),
        BuildExists(usize, CoreType),
        FinishRedex(usize),
    }

    let root = Arc::new(term.clone());
    // Retain every memoized key Arc alive for the duration of normalization so
    // pointer keys in `memo` can never be freed and reused by another node.
    let mut arena: Vec<Arc<CanonicalTerm<G>>> = vec![Arc::clone(&root)];
    let mut memo: HashMap<usize, Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut steps = vec![Step::Eval(root)];
    let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
    let mut beta_steps: usize = 0;
    let mut work_remaining: u64 = MAX_BETA_WORK;

    while let Some(step) = steps.pop() {
        match step {
            Step::Eval(node) => {
                let ptr = Arc::as_ptr(&node) as usize;
                if let Some(cached) = memo.get(&ptr) {
                    values.push(Arc::clone(cached));
                    continue;
                }
                if work_remaining == 0 {
                    values.push(node);
                    continue;
                }
                work_remaining -= 1;
                arena.push(Arc::clone(&node));
                match node.as_ref() {
                    CanonicalTerm::App(f, a) => {
                        steps.push(Step::FinishApp(ptr));
                        steps.push(Step::Eval(Arc::clone(a)));
                        steps.push(Step::Eval(Arc::clone(f)));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::BuildLam(ptr, ty.clone()));
                        steps.push(Step::Eval(Arc::clone(b)));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::BuildNot(ptr));
                        steps.push(Step::Eval(Arc::clone(p)));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::BuildAnd(ptr));
                        steps.push(Step::Eval(Arc::clone(r)));
                        steps.push(Step::Eval(Arc::clone(l)));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::BuildOr(ptr));
                        steps.push(Step::Eval(Arc::clone(r)));
                        steps.push(Step::Eval(Arc::clone(l)));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::BuildImp(ptr));
                        steps.push(Step::Eval(Arc::clone(r)));
                        steps.push(Step::Eval(Arc::clone(l)));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::BuildEq(ptr, ty.clone()));
                        steps.push(Step::Eval(Arc::clone(r)));
                        steps.push(Step::Eval(Arc::clone(l)));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::BuildForall(ptr, ty.clone()));
                        steps.push(Step::Eval(Arc::clone(b)));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::BuildExists(ptr, ty.clone()));
                        steps.push(Step::Eval(Arc::clone(b)));
                    }
                    _ => {
                        memo.insert(ptr, Arc::clone(&node));
                        values.push(node);
                    }
                }
            }
            Step::FinishApp(ptr) => {
                let norm_arg = values.pop().expect("norm arg");
                let norm_f = values.pop().expect("norm fn");
                if beta_steps < MAX_BETA_STEPS && work_remaining > 0 {
                    if let CanonicalTerm::Lam(_, body) = norm_f.as_ref() {
                        let (inst_res, rem) =
                            counted_instantiate_canonical(work_remaining, &norm_arg, body);
                        work_remaining = rem;
                        if let Ok(inst) = inst_res {
                            beta_steps += 1;
                            let instantiated = Arc::new(inst);
                            steps.push(Step::FinishRedex(ptr));
                            steps.push(Step::Eval(instantiated));
                            continue;
                        }
                        work_remaining = 0;
                    }
                }
                let res = Arc::new(CanonicalTerm::App(norm_f, norm_arg));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishRedex(ptr) => {
                let res = values.last().expect("redex result");
                memo.insert(ptr, Arc::clone(res));
            }
            Step::BuildLam(ptr, ty) => {
                let b = values.pop().expect("lam body");
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildNot(ptr) => {
                let p = values.pop().expect("not body");
                let res = Arc::new(CanonicalTerm::Not(p));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildAnd(ptr) => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                let res = Arc::new(CanonicalTerm::And(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildOr(ptr) => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                let res = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildImp(ptr) => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                let res = Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildEq(ptr, ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildForall(ptr, ty) => {
                let b = values.pop().expect("forall body");
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
            Step::BuildExists(ptr, ty) => {
                let b = values.pop().expect("exists body");
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                values.push(res);
            }
        }
    }
    let out = values.pop().expect("normalized root term");
    drop(memo);
    drop(arena);
    (*out).clone()
}

/// Insert one fresh outer binder and capture every occurrence equal to `target`
/// at the current depth. Short-circuits closed subterms that cannot match
/// `target` in O(1) via precomputed `max_free` (and `has_target` for closed
/// targets), keeping shared closed DAGs strictly O(V).
pub(crate) fn abstract_canonical_occurrence<G: Clone + Eq>(
    target: &CanonicalTerm<G>,
    initial_depth: usize,
    root: &CanonicalTerm<G>,
) -> (bool, CanonicalTerm<G>) {
    enum Step<'a, G> {
        Visit(TermNodeRef<'a, G>, u128),
        FinishApp(usize, u128),
        FinishLam(usize, u128, CoreType),
        FinishNot(usize, u128),
        FinishAnd(usize, u128),
        FinishOr(usize, u128),
        FinishImp(usize, u128),
        FinishEq(usize, u128, CoreType),
        FinishForall(usize, u128, CoreType),
        FinishExists(usize, u128, CoreType),
    }

    let max_free = compute_max_free_index_dag(root, &mut None)
        .expect("unbudgeted compute_max_free_index_dag cannot fail");
    let target_max_free = compute_max_free_index_dag(target, &mut None)
        .expect("unbudgeted compute_max_free_index_dag cannot fail")
        .get(&(target as *const CanonicalTerm<G> as usize))
        .copied()
        .flatten();
    // When `target` is closed, `shift_canonical(d, 0, target) == target` for all `d`,
    // so a single O(V) pass tells us which subterms can ever match `target`.
    let closed_target_contains: Option<HashMap<usize, bool>> = if target_max_free.is_none() {
        let mut contains: HashMap<usize, bool> = HashMap::new();
        let mut stack: Vec<(&CanonicalTerm<G>, bool)> = vec![(root, false)];
        while let Some((node, finish)) = stack.pop() {
            let ptr = node as *const CanonicalTerm<G> as usize;
            if contains.contains_key(&ptr) {
                continue;
            }
            if !finish && node == target {
                contains.insert(ptr, true);
                continue;
            }
            match node {
                CanonicalTerm::Bound(_)
                | CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => {
                    contains.insert(ptr, false);
                }
                CanonicalTerm::Not(p)
                | CanonicalTerm::Lam(_, p)
                | CanonicalTerm::Forall(_, p)
                | CanonicalTerm::Exists(_, p) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((p.as_ref(), false));
                    } else {
                        let cp = p.as_ref() as *const CanonicalTerm<G> as usize;
                        contains.insert(ptr, contains[&cp]);
                    }
                }
                CanonicalTerm::App(l, r)
                | CanonicalTerm::And(l, r)
                | CanonicalTerm::Or(l, r)
                | CanonicalTerm::Imp(l, r)
                | CanonicalTerm::Eq(_, l, r) => {
                    if !finish {
                        stack.push((node, true));
                        stack.push((r.as_ref(), false));
                        stack.push((l.as_ref(), false));
                    } else {
                        let lp = l.as_ref() as *const CanonicalTerm<G> as usize;
                        let rp = r.as_ref() as *const CanonicalTerm<G> as usize;
                        contains.insert(ptr, contains[&lp] || contains[&rp]);
                    }
                }
            }
        }
        Some(contains)
    } else {
        None
    };

    type AbstractMemoEntry<G> = (bool, Arc<CanonicalTerm<G>>);
    let mut shifted_targets: HashMap<usize, CanonicalTerm<G>> = HashMap::new();
    let mut memo: HashMap<(usize, u128), AbstractMemoEntry<G>> = HashMap::new();
    let mut steps = vec![Step::Visit(TermNodeRef::Root(root), initial_depth as u128)];
    let mut values: Vec<AbstractMemoEntry<G>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node_ref, depth) => {
                let term = node_ref.as_ref();
                let ptr = term as *const CanonicalTerm<G> as usize;
                if let Some((found, cached)) = memo.get(&(ptr, depth)) {
                    values.push((*found, Arc::clone(cached)));
                    continue;
                }
                // Closed/below-depth short-circuit: if `term` has no free index >= depth
                // AND cannot contain `shift_canonical(depth, 0, target)`, reuse `node_ref`
                // directly in O(1) without descending!
                let no_free_at_or_above_depth = max_free
                    .get(&ptr)
                    .copied()
                    .flatten()
                    .is_none_or(|m| (m as u128) < depth);
                let cannot_match_target = match &closed_target_contains {
                    Some(map) => !map.get(&ptr).copied().unwrap_or(true),
                    // Open `target` shifted by `depth` has max free index `>= depth`,
                    // so a subterm with no free index `>= depth` can never match it.
                    None => no_free_at_or_above_depth,
                };
                if no_free_at_or_above_depth && cannot_match_target {
                    values.push((false, node_ref.to_arc()));
                    continue;
                }
                if !cannot_match_target {
                    if let Ok(d_usize) = usize::try_from(depth) {
                        let matches_target = if target_max_free.is_none() {
                            term == target
                        } else {
                            let shifted_target = shifted_targets
                                .entry(d_usize)
                                .or_insert_with(|| shift_canonical(d_usize, 0, target));
                            term == shifted_target
                        };
                        if matches_target {
                            let res = Arc::new(CanonicalTerm::Bound(d_usize));
                            memo.insert((ptr, depth), (true, Arc::clone(&res)));
                            values.push((true, res));
                            continue;
                        }
                    }
                }
                match term {
                    CanonicalTerm::Bound(index) => {
                        let new_ix = if (*index as u128) < depth {
                            *index
                        } else {
                            index.saturating_add(1)
                        };
                        let res = Arc::new(CanonicalTerm::Bound(new_ix));
                        memo.insert((ptr, depth), (false, Arc::clone(&res)));
                        values.push((false, res));
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let res = node_ref.to_arc();
                        memo.insert((ptr, depth), (false, Arc::clone(&res)));
                        values.push((false, res));
                    }
                    CanonicalTerm::App(l, r) => {
                        steps.push(Step::FinishApp(ptr, depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::FinishLam(ptr, depth, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot(ptr, depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(p), depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(ptr, depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(ptr, depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(ptr, depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(ptr, depth, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(r), depth));
                        steps.push(Step::Visit(TermNodeRef::Shared(l), depth));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::FinishForall(ptr, depth, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::FinishExists(ptr, depth, ty.clone()));
                        steps.push(Step::Visit(TermNodeRef::Shared(b), depth + 1));
                    }
                }
            }
            Step::FinishApp(ptr, depth) => {
                let (rf, rt) = values.pop().expect("app rhs");
                let (lf, lt) = values.pop().expect("app lhs");
                let found = lf || rf;
                let res = Arc::new(CanonicalTerm::App(lt, rt));
                memo.insert((ptr, depth), (found, Arc::clone(&res)));
                values.push((found, res));
            }
            Step::FinishLam(ptr, depth, ty) => {
                let (f, bt) = values.pop().expect("lam body");
                let res = Arc::new(CanonicalTerm::Lam(ty, bt));
                memo.insert((ptr, depth), (f, Arc::clone(&res)));
                values.push((f, res));
            }
            Step::FinishNot(ptr, depth) => {
                let (f, pt) = values.pop().expect("not body");
                let res = Arc::new(CanonicalTerm::Not(pt));
                memo.insert((ptr, depth), (f, Arc::clone(&res)));
                values.push((f, res));
            }
            Step::FinishAnd(ptr, depth) => {
                let (rf, rt) = values.pop().expect("and rhs");
                let (lf, lt) = values.pop().expect("and lhs");
                let found = lf || rf;
                let res = Arc::new(CanonicalTerm::And(lt, rt));
                memo.insert((ptr, depth), (found, Arc::clone(&res)));
                values.push((found, res));
            }
            Step::FinishOr(ptr, depth) => {
                let (rf, rt) = values.pop().expect("or rhs");
                let (lf, lt) = values.pop().expect("or lhs");
                let found = lf || rf;
                let res = Arc::new(CanonicalTerm::Or(lt, rt));
                memo.insert((ptr, depth), (found, Arc::clone(&res)));
                values.push((found, res));
            }
            Step::FinishImp(ptr, depth) => {
                let (rf, rt) = values.pop().expect("imp rhs");
                let (lf, lt) = values.pop().expect("imp lhs");
                let found = lf || rf;
                let res = Arc::new(CanonicalTerm::Imp(lt, rt));
                memo.insert((ptr, depth), (found, Arc::clone(&res)));
                values.push((found, res));
            }
            Step::FinishEq(ptr, depth, ty) => {
                let (rf, rt) = values.pop().expect("eq rhs");
                let (lf, lt) = values.pop().expect("eq lhs");
                let found = lf || rf;
                let res = Arc::new(CanonicalTerm::Eq(ty, lt, rt));
                memo.insert((ptr, depth), (found, Arc::clone(&res)));
                values.push((found, res));
            }
            Step::FinishForall(ptr, depth, ty) => {
                let (f, bt) = values.pop().expect("forall body");
                let res = Arc::new(CanonicalTerm::Forall(ty, bt));
                memo.insert((ptr, depth), (f, Arc::clone(&res)));
                values.push((f, res));
            }
            Step::FinishExists(ptr, depth, ty) => {
                let (f, bt) = values.pop().expect("exists body");
                let res = Arc::new(CanonicalTerm::Exists(ty, bt));
                memo.insert((ptr, depth), (f, Arc::clone(&res)));
                values.push((f, res));
            }
        }
    }
    let (found, res) = values.pop().expect("abstracted root");
    (found, (*res).clone())
}

#[cfg(test)]
mod hash_tests {
    use super::*;
    use CanonicalTerm::*;

    fn check(term: &CanonicalTerm<u32>, inline: bool) {
        let mut reference = DefaultHasher::new();
        term.hash_dag(&mut reference);
        assert_eq!(try_hash_small_term(term).is_some(), inline);
        assert_eq!(hash_one_deterministic(term), reference.finish());
    }

    #[test]
    fn inline_hash_agrees_with_dag_hash_for_all_constructors() {
        let ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let f = Arc::new(Lam(ty.clone(), Arc::new(Bound(0))));
        let g = Arc::new(App(
            Arc::new(Global(53)),
            Arc::new(Intrinsic(CoreIntrinsicTag::Empty)),
        ));
        let eq = Arc::new(Eq(ty.clone(), f, g));
        let p = Arc::new(Forall(ty.clone(), Arc::new(Not(eq.clone()))));
        let q = Arc::new(Exists(CoreType::Set, eq));
        let body = Imp(Arc::new(And(p.clone(), q.clone())), Arc::new(Or(q, p)));
        check(&body, true);
        check(
            &App(
                Arc::new(LogicalSelect(ty)),
                Arc::new(OpaqueInteger(OpaqueInt(-9))),
            ),
            true,
        );
        check(&Or(Arc::new(Truth), Arc::new(Falsum)), true);
    }

    #[test]
    fn deep_and_shared_terms_fall_back_to_memoized_hashing() {
        let mut t = Arc::new(Global(1));
        for i in 1..=64 {
            t = Arc::new(App(t.clone(), t));
            if matches!(i, 6 | 7 | 64) {
                check(&t, i == 6);
            }
        }
        let mut t = Not(Arc::new(Truth));
        for _ in 1..10_000 {
            t = Not(Arc::new(t));
        }
        check(&t, false);
        let ty = (0..128).fold(CoreType::Set, |codomain, _| {
            CoreType::arrow(CoreType::Set, codomain)
        });
        check(&LogicalSelect(ty), false);
    }
}
