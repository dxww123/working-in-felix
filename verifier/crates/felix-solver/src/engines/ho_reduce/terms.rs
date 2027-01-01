use super::*;

/// Remove ambient binders without capturing a local variable. A shared
/// occurrence below a different number of binders has a different meaning.
pub(super) fn unshift_canonical<G: Clone>(
    term: &CanonicalTerm<G>,
    amount: usize,
    cutoff: usize,
) -> Option<CanonicalTerm<G>> {
    if amount == 0 {
        return Some(term.clone());
    }
    crate::dag::scoped_replace(term, cutoff, |t, d| {
        if let CanonicalTerm::Bound(i) = t {
            if *i >= d {
                // Subtraction also handles the case where d+amount overflows.
                if *i - d < amount {
                    return Err(());
                }
                return Ok(Some(CanonicalTerm::Bound(*i - amount)));
            }
        }
        Ok(None)
    })
}

pub(super) fn contains_term<G: Clone + Eq>(
    haystack: &CanonicalTerm<G>,
    needle: &CanonicalTerm<G>,
    depth: usize,
) -> bool {
    let mut shifted = BTreeMap::new();
    let mut found = false;
    crate::dag::scoped(haystack, depth, |t, d| {
        let n = if d == 0 {
            needle
        } else {
            shifted
                .entry(d)
                .or_insert_with(|| felix_core::shift_canonical(d, 0, needle))
        };
        found = t == n;
        (!found).then_some(())
    });
    found
}

pub(super) fn term_size_bounded<G>(term: &CanonicalTerm<G>, cap: usize) -> usize {
    let mut size = 0usize;
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        size += 1;
        if size > cap {
            return size;
        }
        match t {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a),
            _ => {}
        }
    }
    size
}

pub(super) fn term_size<G>(term: &CanonicalTerm<G>) -> usize {
    term_size_bounded(term, 512)
}
