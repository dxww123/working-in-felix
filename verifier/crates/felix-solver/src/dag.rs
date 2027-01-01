//! Traversals over the borrowed physical graph. Addresses are used only for
//! identity while the roots are alive. They never determine iteration order.
use felix_core::CanonicalTerm;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

// Only for physical DAG keys (live addresses, address pairs and binder
// depths). The traversal order never depends on the table. Keep the usual
// keyed tables for symbols, terms, and any other user-controlled data.
#[derive(Default)]
pub(crate) struct AddressHash(u64);

impl Hasher for AddressHash {
    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.0 = (self.0.rotate_left(19) ^ n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_usize(usize::from(b));
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }
}

pub(crate) fn visited<K>() -> HashSet<K, BuildHasherDefault<AddressHash>> {
    HashSet::with_capacity_and_hasher(16, BuildHasherDefault::default())
}

/// Top-down, capture-aware replacement. A hit is terminal: never rewrite
/// inside the replacement. Unchanged edges retain the original Arc.
pub(crate) fn scoped_replace<G: Clone>(
    root: &CanonicalTerm<G>,
    depth: usize,
    mut edit: impl FnMut(&CanonicalTerm<G>, usize) -> Result<Option<CanonicalTerm<G>>, ()>,
) -> Option<CanonicalTerm<G>> {
    use CanonicalTerm::*;
    let mut memo =
        HashMap::with_capacity_and_hasher(16, BuildHasherDefault::<AddressHash>::default());
    let mut todo = vec![(root, depth, false)];
    while let Some((node, d, finish)) = todo.pop() {
        let key = (std::ptr::from_ref(node), d);
        if !finish {
            if memo.contains_key(&key) {
                continue;
            }
            if let Some(replacement) = edit(node, d).ok()? {
                memo.insert(key, Some(Arc::new(replacement)));
                continue;
            }
            let next = d.checked_add(usize::from(binds(node)))?;
            todo.push((node, d, true));
            todo.extend(children(node).rev().map(|child| (child, next, false)));
            continue;
        }
        let next = d + usize::from(binds(node));
        let changed = |t: &CanonicalTerm<G>| memo[&(std::ptr::from_ref(t), next)].as_ref();
        if !children(node).any(|t| changed(t).is_some()) {
            memo.insert(key, None);
            continue;
        }
        let edge = |x: &Arc<CanonicalTerm<G>>| changed(x).unwrap_or(x).clone();
        let term = match node {
            App(a, b) => App(edge(a), edge(b)),
            Not(a) => Not(edge(a)),
            And(a, b) => And(edge(a), edge(b)),
            Or(a, b) => Or(edge(a), edge(b)),
            Imp(a, b) => Imp(edge(a), edge(b)),
            Eq(ty, a, b) => Eq(ty.clone(), edge(a), edge(b)),
            Lam(ty, a) => Lam(ty.clone(), edge(a)),
            Forall(ty, a) => Forall(ty.clone(), edge(a)),
            Exists(ty, a) => Exists(ty.clone(), edge(a)),
            _ => unreachable!("a leaf has no changed edges"),
        };
        memo.insert(key, Some(Arc::new(term)));
    }
    Some(match memo.remove(&(std::ptr::from_ref(root), depth))? {
        Some(term) => Arc::unwrap_or_clone(term),
        None => root.clone(),
    })
}

/// Prepay the edges and vertices of the view before running strategies
/// that may examine the entire input. A partial traversal has no answer.
pub(crate) fn classify<G: Clone + Ord>(
    p: &crate::SolverProblem<'_, G>,
    budget: &mut crate::engines::BudgetTracker,
) -> Option<bool> {
    let mut credit = 0;
    let mut higher = false;
    for ty in p.ctx.types().iter() {
        budget.prepay(1, &mut credit).then_some(())?;
        higher |= *ty != felix_core::CoreType::Set;
    }
    let mut seen = visited();
    let mut todo = Vec::new();
    for root in roots(p) {
        budget.prepay(1, &mut credit).then_some(())?;
        todo.push(root);
        while let Some(node) = todo.pop() {
            if !seen.insert(std::ptr::from_ref(node)) {
                continue;
            }
            if !higher {
                higher = crate::engines::ho_reduce::higher_order(p.ctx, node);
            }
            for child in children(node) {
                budget.prepay(1, &mut credit).then_some(())?;
                todo.push(child);
            }
        }
    }
    Some(higher)
}

/// Metered DAG check whether a single term contains any higher-order construct
/// (`Lam`, non-`Set` quantifier/equality, or HO-typed `Global`).
/// Returns `None` if `budget` runs out during traversal.
pub(crate) fn term_is_higher_order<G: Clone + Ord>(
    ctx: &felix_kernel::ProofContext<G>,
    root: &CanonicalTerm<G>,
    budget: &mut crate::engines::BudgetTracker,
    credit: &mut usize,
) -> Option<bool> {
    let mut seen = visited();
    let mut todo = vec![root];
    while let Some(node) = todo.pop() {
        if !seen.insert(std::ptr::from_ref(node)) {
            continue;
        }
        budget.prepay(1, credit).then_some(())?;
        if crate::engines::ho_reduce::higher_order(ctx, node) {
            return Some(true);
        }
        for child in children(node) {
            todo.push(child);
        }
    }
    Some(false)
}

pub(crate) fn binds<G>(node: &CanonicalTerm<G>) -> bool {
    matches!(
        node,
        CanonicalTerm::Lam(..) | CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..)
    )
}

/// A de Bruijn index may be free at one occurrence and bound at another.
/// Only for operations determined by depth, not by the types of local binders.
pub(crate) fn scoped<'a, G>(
    root: &'a CanonicalTerm<G>,
    depth: usize,
    mut visit: impl FnMut(&'a CanonicalTerm<G>, usize) -> Option<()>,
) -> Option<()> {
    let mut seen = visited();
    let mut todo = vec![(root, depth)];
    while let Some((t, d)) = todo.pop() {
        if !seen.insert((std::ptr::from_ref(t), d)) {
            continue;
        }
        visit(t, d)?;
        let next = d.checked_add(usize::from(binds(t)))?;
        todo.extend(children(t).rev().map(|child| (child, next)));
    }
    Some(())
}

/// Short-circuit search with the ambient depth in the visitation key.
pub(crate) fn scoped_any<G>(
    root: &CanonicalTerm<G>,
    depth: usize,
    mut predicate: impl FnMut(&CanonicalTerm<G>, usize) -> bool,
) -> bool {
    let mut matched = false;
    let _ = scoped(root, depth, |node, d| {
        matched = predicate(node, d);
        (!matched).then_some(())
    });
    matched
}

pub(crate) fn children<G>(
    node: &CanonicalTerm<G>,
) -> impl DoubleEndedIterator<Item = &CanonicalTerm<G>> {
    use CanonicalTerm::*;
    let edges = match node {
        App(a, b) | And(a, b) | Or(a, b) | Imp(a, b) | Eq(_, a, b) => {
            [Some(a.as_ref()), Some(b.as_ref())]
        }
        Lam(_, a) | Forall(_, a) | Exists(_, a) | Not(a) => [Some(a.as_ref()), None],
        Global(_) | Bound(_) | LogicalSelect(_) | Intrinsic(_) | OpaqueInteger(_) | Truth
        | Falsum => [None, None],
    };
    edges.into_iter().flatten()
}

/// Short-circuiting, depth-first scan for context-independent properties.
/// For binder-sensitive traversals the environment must be part of the key.
pub(crate) fn any<'a, G: 'a>(
    roots: impl IntoIterator<Item = &'a CanonicalTerm<G>>,
    mut test: impl FnMut(&'a CanonicalTerm<G>) -> bool,
) -> bool {
    let mut seen = visited();
    let mut todo = Vec::new();
    for root in roots {
        todo.push(root);
        while let Some(t) = todo.pop() {
            if !seen.insert(std::ptr::from_ref(t)) {
                continue;
            }
            if test(t) {
                return true;
            }
            todo.extend(children(t).rev());
        }
    }
    false
}

pub(crate) fn roots<'a, G: Clone + Ord>(
    p: &'a crate::SolverProblem<'_, G>,
) -> impl Iterator<Item = &'a CanonicalTerm<G>> {
    std::iter::once(p.goal.term())
        .chain(p.ctx.hypotheses().iter().map(|h| h.term()))
        .chain(p.premises.iter().map(|f| f.fact.term()))
}
