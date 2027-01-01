//! Definition matching on shared application graphs. The pattern binder
//! count is fixed for a match. We never descend under binders here.
use super::CanonicalTerm;
use std::collections::{HashMap, HashSet};
use std::ptr::from_ref;

/// Once matched, a pair remains valid as later visits can only fill
/// unbound slots. A repeated pattern at a different target must still
/// check every affected binding.
pub(super) fn match_pred_def_pattern<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    m: usize,
    bindings: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    use CanonicalTerm::*;
    let mut stack = Vec::new();
    let mut seen = HashSet::new();
    let mut pair = (pattern, target);
    loop {
        match pair {
            (Bound(i), t) if *i < m => {
                let Some(slot) = bindings.get_mut(m - 1 - *i) else {
                    return false;
                };
                if let Some(prev) = slot {
                    if prev != t {
                        return false;
                    }
                } else {
                    *slot = Some(t.clone());
                }
            }
            (Bound(i), Bound(j)) if *i >= m && i - m == *j => (),
            (Global(x), Global(y)) if x == y => (),
            (Intrinsic(x), Intrinsic(y)) if x == y => (),
            (OpaqueInteger(x), OpaqueInteger(y)) if x == y => (),
            (App(pa, pb), App(ta, tb)) => {
                if seen.insert((from_ref(pair.0), from_ref(pair.1))) {
                    stack.push((pb.as_ref(), tb.as_ref()));
                    pair = (pa, ta);
                    continue;
                }
            }
            _ => return false,
        }
        let Some(next) = stack.pop() else { return true };
        pair = next;
    }
}

/// Specificity counts occurrences, including shared subpatterns. Compute
/// their contributions once and saturate rather than wrapping at word size.
pub(super) fn pattern_nonvar_size<G>(term: &CanonicalTerm<G>, m: usize) -> usize {
    use CanonicalTerm::*;
    let mut work = vec![(term, false)];
    let mut sizes = HashMap::<_, usize>::new();
    while let Some((node, expanded)) = work.pop() {
        let key = from_ref(node);
        if sizes.contains_key(&key) {
            continue;
        }
        let size = match node {
            Bound(i) if *i < m => 0,
            App(a, b) if !expanded => {
                work.push((node, true));
                work.push((b, false));
                work.push((a, false));
                continue;
            }
            App(a, b) => sizes[&from_ref(a.as_ref())].saturating_add(sizes[&from_ref(b.as_ref())]),
            _ => 1,
        };
        sizes.insert(key, size);
    }
    sizes[&from_ref(term)]
}

/// Match a term from the outer context at an inner point. Closed heads
/// require no shift. A compound witness may refer to ambient variables.
pub(super) fn same_under<G: Clone + Eq>(
    node: &CanonicalTerm<G>,
    outer: &CanonicalTerm<G>,
    depth: usize,
) -> bool {
    use CanonicalTerm::*;
    if depth == 0 {
        return node == outer;
    }
    match outer {
        Bound(index) => matches!(node, Bound(i) if index.checked_add(depth)==Some(*i)),
        _ if node.tag() != outer.tag() => false,
        _ if crate::dag::children(outer).next().is_none() => node == outer,
        _ => node == &felix_core::shift_canonical(depth, 0, outer),
    }
}

pub(super) fn contains_head_sym<G: Clone + Eq>(
    term: &CanonicalTerm<G>,
    head: &CanonicalTerm<G>,
    depth: usize,
) -> bool {
    crate::dag::scoped_any(term, depth, |node, d| same_under(node, head, d))
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::CoreType;
    use std::sync::Arc;
    use CanonicalTerm::*;

    fn duplicate(mut term: CanonicalTerm<u32>, depth: u32) -> CanonicalTerm<u32> {
        for _ in 0..depth {
            let shared = Arc::new(term);
            term = App(shared.clone(), shared);
        }
        term
    }
    #[test]
    fn repeated_edges_keep_multiplicity_and_target_identity() {
        let deep = duplicate(Global(5), 128);
        assert_eq!(pattern_nonvar_size(&deep, 0), usize::MAX);
        assert_eq!(pattern_nonvar_size(&duplicate(Global(1), 12), 0), 4096);
        let variable = duplicate(Bound(0), 128);
        assert_eq!(pattern_nonvar_size(&variable, 1), 0);
        assert!(!contains_head_sym(&deep, &Global(7), 0));
        let mut bindings = [None];
        assert!(match_pred_def_pattern(&variable, &deep, 1, &mut bindings));
        assert_eq!(bindings, [Some(Global(5))]);
        let shared = Arc::new(variable);
        let pair = App(shared.clone(), shared);
        let different = App(deep.into(), duplicate(Global(7), 128).into());
        assert!(!match_pred_def_pattern(&pair, &different, 1, &mut [None]));
    }

    #[test]
    fn occurrence_under_a_binder_is_scoped() {
        let node = Arc::new(Bound::<u32>(1));
        let t = And(node.clone(), Forall(CoreType::Set, node).into());
        assert!(contains_head_sym(&t, &Bound(0), 0));
        assert!(contains_head_sym(&t, &Bound(1), 0));
        assert!(!contains_head_sym(&t, &Bound(2), 0));
    }
}
