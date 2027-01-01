//! Capture-avoiding matching and substitution under local binders.
use super::*;
#[cfg(test)]
mod tests;

/// Strip leading `Forall` binders, returning `(binder_types_outer_to_inner, body)`.
pub(super) fn strip_foralls<G>(mut term: &CanonicalTerm<G>) -> (Vec<CoreType>, &CanonicalTerm<G>) {
    let mut tys = Vec::new();
    while let CanonicalTerm::Forall(ty, body) = term {
        tys.push(ty.clone());
        term = body.as_ref();
    }
    (tys, term)
}

/// A bound variable below an inner binder is not free at the root.
pub(super) fn contains_bound_below<G>(term: &CanonicalTerm<G>, min_allowed: usize) -> bool {
    min_allowed != 0
        && crate::dag::scoped_any(
            term,
            0,
            |node, depth| matches!(node, CanonicalTerm::Bound(i) if *i >= depth && *i - depth < min_allowed),
        )
}

/// Remove a block of binders. A capture check and the actual substitution
/// share a single traversal. References bound inside the term stay intact.
fn lower<G: Clone>(
    term: &CanonicalTerm<G>,
    amount: usize,
    cutoff: usize,
    reject_capture: bool,
    visit: &mut impl FnMut() -> bool,
) -> Option<CanonicalTerm<G>> {
    if amount == 0 {
        return Some(term.clone());
    }
    let mut edit = |node: &CanonicalTerm<G>, depth| {
        visit().then_some(()).ok_or(())?;
        if let CanonicalTerm::Bound(i) = node {
            if let Some(relative) = i.checked_sub(depth).and_then(|n| n.checked_sub(cutoff)) {
                if relative >= amount {
                    return Ok(Some(CanonicalTerm::Bound(i - amount)));
                }
                if reject_capture {
                    return Err(());
                }
            }
        }
        Ok(None)
    };
    if crate::dag::children(term).next().is_none() {
        return Some(edit(term, 0).ok()?.unwrap_or_else(|| term.clone()));
    }
    crate::dag::scoped_replace(term, 0, edit)
}

/// Shift ambient indices down, preserving references inside the block.
/// Callers that need to rule out capture first use contains_bound_below.
pub(super) fn unshift_canonical<G: Clone>(
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<G>,
) -> CanonicalTerm<G> {
    lower(term, amount, cutoff, false, &mut || true)
        .expect("unconditional lowering starts at depth zero")
}

/// One pattern, target and binder depth. Keep short application spines
/// on the stack. Overflow goes into a reusable LIFO for this match.
type Task<'a, G> = (&'a CanonicalTerm<G>, &'a CanonicalTerm<G>, usize);

struct Pending<'a, G> {
    inline: [Option<Task<'a, G>>; 8],
    len: usize,
    spill: Vec<Task<'a, G>>,
}

impl<'a, G> Pending<'a, G> {
    fn push(&mut self, task: Task<'a, G>) {
        if self.len < self.inline.len() {
            self.inline[self.len] = Some(task);
            self.len += 1;
        } else {
            self.spill.push(task);
        }
    }
    fn pop(&mut self) -> Option<Task<'a, G>> {
        if let Some(last) = self.spill.pop() {
            return Some(last);
        }
        self.len = self.len.checked_sub(1)?;
        self.inline[self.len].take()
    }
}

const SHORT_MATCH: usize = 16;

/// Callers supply independent bindings for each attempted rule. The
/// outermost universal occupies slot zero. Earlier bindings, including
/// those supplied by the caller, must agree with every occurrence.
pub(crate) fn match_pattern<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    inner: usize,
    slots: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    matches((pattern, target, inner), k, slots, &mut || true)
}

/// The ordinary trigger pairing charge covers short matches. Charge each
/// additional block before examining the first node in that block. An
/// interrupted match must abort the wave, not commit partial bindings.
pub(super) fn match_trigger<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    slots: &mut [Option<CanonicalTerm<G>>],
    budget: &mut BudgetTracker,
) -> Option<bool> {
    let mut credit = SHORT_MATCH;
    let mut paid = true;
    let matched = matches((pattern, target, 0), slots.len(), slots, &mut || {
        paid = budget.prepay(1, &mut credit);
        paid
    });
    paid.then_some(matched)
}

fn same_type(a: &CoreType, b: &CoreType, visit: &mut impl FnMut() -> bool) -> bool {
    a.counted_eq_with(b, &mut || visit().then_some(()).ok_or(()))
        .unwrap_or(false)
}

/// A successful visit only fills previously empty slots. Later visits
/// to the same node pair at the same depth therefore cannot change the
/// result. A shared node at a different depth can bind a different slot.
fn matches<G: Clone + Eq>(
    first: Task<'_, G>,
    k: usize,
    slots: &mut [Option<CanonicalTerm<G>>],
    visit: &mut impl FnMut() -> bool,
) -> bool {
    use std::ptr::from_ref;
    use CanonicalTerm::*;
    let mut pending = Pending {
        inline: [None; 8],
        len: 0,
        spill: Vec::new(),
    };
    let mut seen = None;
    let mut small = SHORT_MATCH;
    let mut next = Some(first);
    while let Some((pattern, target, depth)) = next.take().or_else(|| pending.pop()) {
        if !visit() {
            return false;
        }
        if k == 0 && std::ptr::eq(pattern, target) {
            continue;
        }
        if small != 0 {
            small -= 1;
        } else if !seen
            .get_or_insert_with(std::collections::HashSet::new)
            .insert((from_ref(pattern), from_ref(target), depth))
        {
            continue;
        }
        match (pattern, target) {
            (Bound(i), Bound(j)) if *i < depth && i == j => (),
            (Bound(i), _) if *i >= depth && *i - depth < k => {
                let Some(slot) = slots.get_mut(k - 1 - (*i - depth)) else {
                    return false;
                };
                let Some(value) = lower(target, depth, 0, true, visit) else {
                    return false;
                };
                if let Some(prev) = slot {
                    // A repeated variable may stand for an entire graph.
                    // Compare it rigidly, charging for the visited pairs.
                    if !matches((prev, &value, 0), 0, &mut [], visit) {
                        return false;
                    }
                } else {
                    *slot = Some(value);
                }
            }
            (Bound(i), Bound(j)) if *i >= depth && *i - depth >= k && i - k == *j => (),
            (Global(a), Global(b)) if a == b => (),
            (Intrinsic(a), Intrinsic(b)) if a == b => (),
            (LogicalSelect(a), LogicalSelect(b)) if same_type(a, b, visit) => (),
            (OpaqueInteger(a), OpaqueInteger(b)) if a == b => (),
            (Falsum, Falsum) | (Truth, Truth) => (),
            (Eq(t, ..), Eq(u, ..)) if !same_type(t, u, visit) => return false,
            (App(a, b), App(c, d))
            | (And(a, b), And(c, d))
            | (Or(a, b), Or(c, d))
            | (Imp(a, b), Imp(c, d))
            | (Eq(_, a, b), Eq(_, c, d)) => {
                pending.push((b, d, depth));
                next = Some((a, c, depth));
            }
            (Not(a), Not(b)) => next = Some((a, b, depth)),
            (Lam(t, a), Lam(u, b))
            | (Forall(t, a), Forall(u, b))
            | (Exists(t, a), Exists(u, b))
                if same_type(t, u, visit) =>
            {
                let Some(inner) = depth.checked_add(1) else {
                    return false;
                };
                next = Some((a, b, inner));
            }
            _ => return false,
        }
    }
    true
}

/// Instantiate `k` universal binders (`args[0]` outermost .. `args[k-1]` innermost) in `body`.
pub(crate) fn instantiate_many<G: Clone>(
    body: &CanonicalTerm<G>,
    args: &[CanonicalTerm<G>],
) -> CanonicalTerm<G> {
    let mut cur = body.clone();
    // Substitute outer arguments first. The innermost binder is index zero.
    let mut rem = args.len();
    for arg in args {
        rem -= 1;
        cur = felix_core::instantiate_canonical_at(rem, arg, &cur);
    }
    cur
}

pub(super) fn prop_term_size_bounded<G>(term: &CanonicalTerm<G>, cap: usize) -> usize {
    let mut stack = vec![term];
    let mut sz = 0usize;
    while let Some(t) = stack.pop() {
        sz += 1;
        if sz >= cap {
            return sz;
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
    sz
}
