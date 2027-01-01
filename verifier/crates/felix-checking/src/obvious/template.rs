//! Compiled matcher templates, outer binder environments, counted shifted structural
//! equality, eta-spine slot matching, and stack-safe unshifting (`Felix.Checking.Obvious.Template`).

use std::collections::HashSet;

use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};

use crate::identity::GlobalId;

use super::{ObviousError, ObviousLimit};

/// Outer-first binder slot index (`0` = outermost `Forall` in a theorem spine).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct MatcherSlot(pub usize);

/// Types of all removable binder slots owned by a compiled template.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BinderEnvironment {
    pub slot_types: Vec<CoreType>,
}

impl BinderEnvironment {
    pub fn new(slot_types: Vec<CoreType>) -> Self {
        Self { slot_types }
    }

    #[inline]
    pub fn count(&self) -> usize {
        self.slot_types.len()
    }

    #[inline]
    pub fn slot_type(&self, slot: MatcherSlot) -> Option<&CoreType> {
        self.slot_types.get(slot.0)
    }

    pub fn extend(&self, ty: CoreType) -> Self {
        let mut next = self.slot_types.clone();
        next.push(ty);
        Self { slot_types: next }
    }
}

/// Checked proposition/term retaining its enclosing `BinderEnvironment`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledTemplate {
    pub binders: BinderEnvironment,
    pub term: ScopedCheckedCore<GlobalId>,
}

impl CompiledTemplate {
    pub fn root(term: ScopedCheckedCore<GlobalId>) -> Self {
        Self {
            binders: BinderEnvironment::default(),
            term,
        }
    }

    pub fn with_binders(binders: BinderEnvironment, term: ScopedCheckedCore<GlobalId>) -> Self {
        Self { binders, term }
    }
}

/// Partial or complete assignment of `MatcherSlot`s to terms in the target `ProofContext`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemplateSubstitution {
    pub slots: Vec<Option<CanonicalTerm<GlobalId>>>,
}

impl TemplateSubstitution {
    pub fn empty(arity: usize) -> Self {
        Self {
            slots: vec![None; arity],
        }
    }

    #[inline]
    pub fn is_complete(&self) -> bool {
        self.slots.iter().all(Option::is_some)
    }

    pub fn into_complete(self) -> Option<Vec<CanonicalTerm<GlobalId>>> {
        self.slots.into_iter().collect()
    }
}

/// Iteratively unshift `term` down by `drop_binders` iff no free `Bound(i)` satisfies
/// `i < drop_binders` (Windows 512 KiB stack-safe, DAG-memoized).
#[inline]
pub(crate) fn unshift_if_closed_under(
    drop_binders: usize,
    term: &CanonicalTerm<GlobalId>,
) -> Option<CanonicalTerm<GlobalId>> {
    crate::elaboration::unshift_canonical_dag(term, drop_binders, 0, None)
}

/// Iterative DAG-memoized equality check comparing `shift(shift_amt, 0, a)` against `b`,
/// charging 1 structural work unit per visited unique pair (never hangs on shared diamond DAGs!).
pub fn terms_equal_shifted_charged(
    a: &CanonicalTerm<GlobalId>,
    shift_amt: usize,
    b: &CanonicalTerm<GlobalId>,
    work: &mut usize,
    limit_kind: ObviousLimit,
) -> Result<bool, ObviousError> {
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> =
        vec![(a, b, 0)];
    let mut seen: Option<HashSet<(usize, usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((x, y, depth)) = stack.pop() {
        if shift_amt == 0 && std::ptr::eq(x, y) {
            continue;
        }
        steps += 1;
        if steps > 16 {
            let key = (
                x as *const CanonicalTerm<GlobalId> as usize,
                y as *const CanonicalTerm<GlobalId> as usize,
                depth,
            );
            if !seen.get_or_insert_with(HashSet::new).insert(key) {
                continue;
            }
        }
        if *work == 0 {
            return Err(ObviousError::ResourceExhausted(limit_kind));
        }
        *work -= 1;
        match (x, y) {
            (CanonicalTerm::Bound(i), CanonicalTerm::Bound(j)) => {
                let expected = if *i < depth { *i } else { *i + shift_amt };
                if expected != *j {
                    return Ok(false);
                }
            }
            (CanonicalTerm::Global(g1), CanonicalTerm::Global(g2)) => {
                if g1 != g2 {
                    return Ok(false);
                }
            }
            (CanonicalTerm::Intrinsic(t1), CanonicalTerm::Intrinsic(t2)) => {
                if t1 != t2 {
                    return Ok(false);
                }
            }
            (CanonicalTerm::LogicalSelect(t1), CanonicalTerm::LogicalSelect(t2)) => {
                if t1 != t2 {
                    return Ok(false);
                }
            }
            (CanonicalTerm::OpaqueInteger(n1), CanonicalTerm::OpaqueInteger(n2)) => {
                if n1 != n2 {
                    return Ok(false);
                }
            }
            (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
            (CanonicalTerm::Not(p1), CanonicalTerm::Not(p2)) => {
                stack.push((p1.as_ref(), p2.as_ref(), depth));
            }
            (CanonicalTerm::App(f1, a1), CanonicalTerm::App(f2, a2))
            | (CanonicalTerm::And(f1, a1), CanonicalTerm::And(f2, a2))
            | (CanonicalTerm::Or(f1, a1), CanonicalTerm::Or(f2, a2))
            | (CanonicalTerm::Imp(f1, a1), CanonicalTerm::Imp(f2, a2)) => {
                stack.push((a1.as_ref(), a2.as_ref(), depth));
                stack.push((f1.as_ref(), f2.as_ref(), depth));
            }
            (CanonicalTerm::Eq(ty1, l1, r1), CanonicalTerm::Eq(ty2, l2, r2)) => {
                if ty1 != ty2 {
                    return Ok(false);
                }
                stack.push((r1.as_ref(), r2.as_ref(), depth));
                stack.push((l1.as_ref(), l2.as_ref(), depth));
            }
            (CanonicalTerm::Lam(ty1, b1), CanonicalTerm::Lam(ty2, b2))
            | (CanonicalTerm::Forall(ty1, b1), CanonicalTerm::Forall(ty2, b2))
            | (CanonicalTerm::Exists(ty1, b1), CanonicalTerm::Exists(ty2, b2)) => {
                if ty1 != ty2 {
                    return Ok(false);
                }
                stack.push((b1.as_ref(), b2.as_ref(), depth + 1));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Detect whether `pat` under `depth` local binders is an eta-expanded bare slot application
/// `slot (Bound(k-1)) ... (Bound(0))` (matching `Driver.hs:11026-11044` `EtaSpine`) or
/// higher-order pattern `(λx1..xk. slot x1..xk)` matched against `target`.
fn match_eta_slot_app(
    pat: &CanonicalTerm<GlobalId>,
    depth: usize,
    arity: usize,
) -> Option<(usize, usize)> {
    let (head, args) = pat.application_spine();
    let k = args.len();
    if k == 0 || k > depth {
        return None;
    }
    let CanonicalTerm::Bound(h_ix) = head else {
        return None;
    };
    if *h_ix < depth {
        return None;
    }
    let rel = *h_ix - depth;
    if rel >= arity {
        return None;
    }
    // Check arguments are strictly `Bound(k-1), Bound(k-2), ..., Bound(0)`.
    for (pos, arg) in args.iter().enumerate() {
        let expected = k - 1 - pos;
        if **arg != CanonicalTerm::Bound(expected) {
            return None;
        }
    }
    Some((arity - 1 - rel, k))
}

/// Iterative exact + eta-spine template matcher (`Obvious/Template.hs`).
///
/// `pat` lives under `arity` removable binder slots (outer-first slot `s` = de Bruijn
/// `arity - 1 - s` at `depth == 0`) above `ambient_depth` shared target binders.
/// Also handles simple higher-order `slot(b_{k-1}, ..., b_0)` pattern matches against `body`
/// by constructing `λx_1..x_k. body` when `slot_types[slot]` is an arrow type!
pub fn match_template_exactly(
    pat: &CanonicalTerm<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    slot_types: &[CoreType],
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
    work: &mut usize,
    limit_kind: ObviousLimit,
) -> Result<bool, ObviousError> {
    let arity = slot_types.len();
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> =
        vec![(pat, target, 0)];
    let mut seen: Option<HashSet<(usize, usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((p, t, depth)) = stack.pop() {
        if *work == 0 {
            return Err(ObviousError::ResourceExhausted(limit_kind));
        }
        *work -= 1;
        steps += 1;
        match p {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    if t != p {
                        return Ok(false);
                    }
                } else {
                    let rel = *ix - depth;
                    if rel < arity {
                        let slot = arity - 1 - rel;
                        let Some(candidate) = unshift_if_closed_under(depth, t) else {
                            return Ok(false);
                        };
                        match &subst[slot] {
                            Some(existing) => {
                                if !terms_equal_shifted_charged(
                                    existing, 0, &candidate, work, limit_kind,
                                )? {
                                    return Ok(false);
                                }
                            }
                            None => subst[slot] = Some(candidate),
                        }
                    } else if let CanonicalTerm::Bound(t_ix) = t {
                        // Ambient shared variable (`ix - arity == t_ix`).
                        if *t_ix != *ix - arity {
                            return Ok(false);
                        }
                    } else {
                        return Ok(false);
                    }
                }
            }
            CanonicalTerm::App(pf, pa) => {
                // Eta-spine pattern matching for higher-order predicate/function slots `P(b_{k-1}..b_0)`.
                if let Some((slot, k)) = match_eta_slot_app(p, depth, arity) {
                    let mut dom_tys = Vec::with_capacity(k);
                    let mut ty_cur = &slot_types[slot];
                    let mut ok_ty = true;
                    for _ in 0..k {
                        if let CoreType::Arrow(d, r) = ty_cur {
                            dom_tys.push(d.as_ref().clone());
                            ty_cur = r.as_ref();
                        } else {
                            ok_ty = false;
                            break;
                        }
                    }
                    if ok_ty {
                        // Wrap `t` in `k` lambdas and unshift remaining `depth - k` binders.
                        let mut wrapped = t.clone();
                        for d_ty in dom_tys.into_iter().rev() {
                            wrapped = CanonicalTerm::lam(d_ty, wrapped);
                        }
                        if let Some(candidate) = unshift_if_closed_under(depth - k, &wrapped) {
                            match &subst[slot] {
                                Some(existing) => {
                                    if terms_equal_shifted_charged(
                                        existing, 0, &candidate, work, limit_kind,
                                    )? {
                                        continue;
                                    }
                                    // Otherwise fall through to structural App match (e.g. `t = F(b)` vs `λx. F(x)`).
                                }
                                None => {
                                    // Prefer bare `f` over `λx. f x` when `t` is literally `f(b_{k-1}..b_0)`!
                                    let eta_contracted = {
                                        let (th, targs) = t.application_spine();
                                        if targs.len() == k
                                            && targs.iter().enumerate().all(|(i, a)| {
                                                **a == CanonicalTerm::Bound(k - 1 - i)
                                            })
                                        {
                                            unshift_if_closed_under(depth, th)
                                        } else {
                                            None
                                        }
                                    };
                                    subst[slot] = Some(eta_contracted.unwrap_or(candidate));
                                    continue;
                                }
                            }
                        }
                    }
                }
                let CanonicalTerm::App(tf, ta) = t else {
                    return Ok(false);
                };
                let visit = steps <= 16
                    || seen.get_or_insert_with(HashSet::new).insert((
                        p as *const CanonicalTerm<GlobalId> as usize,
                        t as *const CanonicalTerm<GlobalId> as usize,
                        depth,
                    ));
                if visit {
                    stack.push((pa.as_ref(), ta.as_ref(), depth));
                    stack.push((pf.as_ref(), tf.as_ref(), depth));
                }
            }
            CanonicalTerm::Not(pp) => {
                let CanonicalTerm::Not(tp) = t else {
                    return Ok(false);
                };
                stack.push((pp.as_ref(), tp.as_ref(), depth));
            }
            CanonicalTerm::And(pl, pr) => {
                let CanonicalTerm::And(tl, tr) = t else {
                    return Ok(false);
                };
                let visit = steps <= 16
                    || seen.get_or_insert_with(HashSet::new).insert((
                        p as *const CanonicalTerm<GlobalId> as usize,
                        t as *const CanonicalTerm<GlobalId> as usize,
                        depth,
                    ));
                if visit {
                    stack.push((pr.as_ref(), tr.as_ref(), depth));
                    stack.push((pl.as_ref(), tl.as_ref(), depth));
                }
            }
            CanonicalTerm::Or(pl, pr) => {
                let CanonicalTerm::Or(tl, tr) = t else {
                    return Ok(false);
                };
                let visit = steps <= 16
                    || seen.get_or_insert_with(HashSet::new).insert((
                        p as *const CanonicalTerm<GlobalId> as usize,
                        t as *const CanonicalTerm<GlobalId> as usize,
                        depth,
                    ));
                if visit {
                    stack.push((pr.as_ref(), tr.as_ref(), depth));
                    stack.push((pl.as_ref(), tl.as_ref(), depth));
                }
            }
            CanonicalTerm::Imp(pl, pr) => {
                let CanonicalTerm::Imp(tl, tr) = t else {
                    return Ok(false);
                };
                let visit = steps <= 16
                    || seen.get_or_insert_with(HashSet::new).insert((
                        p as *const CanonicalTerm<GlobalId> as usize,
                        t as *const CanonicalTerm<GlobalId> as usize,
                        depth,
                    ));
                if visit {
                    stack.push((pr.as_ref(), tr.as_ref(), depth));
                    stack.push((pl.as_ref(), tl.as_ref(), depth));
                }
            }
            CanonicalTerm::Eq(pty, pl, pr) => {
                let CanonicalTerm::Eq(tty, tl, tr) = t else {
                    return Ok(false);
                };
                if pty != tty {
                    return Ok(false);
                }
                let visit = steps <= 16
                    || seen.get_or_insert_with(HashSet::new).insert((
                        p as *const CanonicalTerm<GlobalId> as usize,
                        t as *const CanonicalTerm<GlobalId> as usize,
                        depth,
                    ));
                if visit {
                    stack.push((pr.as_ref(), tr.as_ref(), depth));
                    stack.push((pl.as_ref(), tl.as_ref(), depth));
                }
            }
            CanonicalTerm::Lam(pty, pb) => {
                let CanonicalTerm::Lam(tty, tb) = t else {
                    return Ok(false);
                };
                if pty != tty {
                    return Ok(false);
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Forall(pty, pb) => {
                let CanonicalTerm::Forall(tty, tb) = t else {
                    return Ok(false);
                };
                if pty != tty {
                    return Ok(false);
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Exists(pty, pb) => {
                let CanonicalTerm::Exists(tty, tb) = t else {
                    return Ok(false);
                };
                if pty != tty {
                    return Ok(false);
                }
                stack.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {
                if p != t {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Iterative simultaneous substitution of outer-first binder slots `[0..arity]` with `subst`.
pub fn instantiate_slots(
    root: &CanonicalTerm<GlobalId>,
    subst: &[CanonicalTerm<GlobalId>],
) -> CanonicalTerm<GlobalId> {
    crate::notion::formula_index::substitute_slots(root, subst)
}
