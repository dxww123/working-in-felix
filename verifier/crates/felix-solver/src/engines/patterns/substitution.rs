//! Capture-avoiding replacement shared by higher-order unfolding and rule guards.
use felix_core::CanonicalTerm;
use std::collections::HashMap;

/// Replace every free occurrence of `target` (shifted when crossing binders!)
/// inside `term` with `replacement`. Returns `(new_term, changed)`.
pub(in crate::engines) fn replace_subterm<G: Clone + Eq>(
    term: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    replacement: &CanonicalTerm<G>,
    depth: usize,
) -> (CanonicalTerm<G>, bool) {
    let mut shifted = HashMap::new();
    let mut changed = false;
    let result = crate::dag::scoped_replace(term, depth, |t, d| {
        let (needle, replacement) = shifted.entry(d).or_insert_with(|| {
            (
                felix_core::shift_canonical(d, 0, target),
                felix_core::shift_canonical(d, 0, replacement),
            )
        });
        if t == needle {
            changed = true;
            Ok(Some(replacement.clone()))
        } else {
            Ok(None)
        }
    });
    result.map_or_else(|| (term.clone(), false), |new| (new, changed))
}

/// Build the Leibniz predicate body `P[Bound(0)]` (shifted +1) replacing every
/// free occurrence of `target` in `formula` with `Bound(0)`.
pub(in crate::engines) fn build_leibniz_pred<G: Clone + Eq>(
    formula: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
) -> Option<CanonicalTerm<G>> {
    let formula_s1 = felix_core::shift_canonical(1, 0, formula);
    let target_s1 = felix_core::shift_canonical(1, 0, target);
    let (pred_body, changed) =
        replace_subterm(&formula_s1, &target_s1, &CanonicalTerm::Bound(0), 0);
    changed.then_some(pred_body)
}
