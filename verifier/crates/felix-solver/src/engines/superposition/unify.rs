//! First-order Robinson unification and one-way matching (adapted from `mrs-unify`).

use super::term::{term_sort, FoAtom, FoSubst, FoTerm, VarId, MAX_SUBSTITUTION_DEPTH};

#[cfg(test)]
mod tests;

/// Only an actually unbound variable can be assigned. A cycle or an
/// exhausted path cannot stand in for the terminal node.
fn deref<'a>(mut t: &'a FoTerm, subst: &'a FoSubst) -> Option<&'a FoTerm> {
    let mut remaining = subst.bindings.len().min(MAX_SUBSTITUTION_DEPTH);
    while let FoTerm::Var(v) = t {
        let Some(next) = subst.get(*v) else { break };
        remaining = remaining.checked_sub(1)?;
        t = next;
    }
    Some(t)
}

/// A failed traversal is not evidence that the variable is absent. In
/// particular, substitutions can share or cycle through applications.
fn occurs_under(
    var: VarId,
    term: &FoTerm,
    subst: &FoSubst,
    depth: usize,
    remaining: &mut usize,
) -> Option<bool> {
    if term.is_ground() {
        return Some(false);
    }
    *remaining = remaining.checked_sub(1)?;
    match deref(term, subst)? {
        FoTerm::Var(v) => Some(*v == var),
        FoTerm::App(_, args) => {
            if args.is_ground() {
                return Some(false);
            }
            for arg in args {
                if occurs_under(var, arg, subst, depth.checked_sub(1)?, remaining)? {
                    return Some(true);
                }
            }
            Some(false)
        }
    }
}

/// Robinson unification with occurs check and sort discipline. Returns a normalized MGU on success.
pub(super) fn unify(s: &FoTerm, t: &FoTerm, sym_sorts: &[u16]) -> Option<FoSubst> {
    let mut subst = FoSubst::new();
    unify_into(s, t, sym_sorts, &mut subst)
        .then_some(subst)?
        .normalized()
}

pub(super) fn unify_into(
    s: &FoTerm,
    t: &FoTerm,
    sym_sorts: &[u16],
    subst: &mut FoSubst,
) -> bool {
    let checkpoint = subst.bindings.len();
    let mut remaining = crate::SolverBudget::default().max_work;
    if unify_pair(
        s,
        t,
        sym_sorts,
        subst,
        MAX_SUBSTITUTION_DEPTH,
        &mut remaining,
    )
    .is_none()
    {
        // Dereferencing only returns unbound variables, so all bindings
        // introduced by this attempt are in the suffix.
        subst.bindings.truncate(checkpoint);
        return false;
    }
    true
}

fn unify_pair(
    s: &FoTerm,
    t: &FoTerm,
    sym_sorts: &[u16],
    subst: &mut FoSubst,
    depth: usize,
    remaining: &mut usize,
) -> Option<()> {
    *remaining = remaining.checked_sub(1)?;
    let a = deref(s, subst)?;
    let b = deref(t, subst)?;
    if std::ptr::eq(a, b) {
        return Some(());
    }
    match (a, b) {
        (FoTerm::App(f, args), FoTerm::App(g, other)) => {
            if f != g || args.len() != other.len() {
                return None;
            }
            if args.is_empty() || args.ptr_eq(other) {
                return Some(());
            }
            if args.is_ground() && other.is_ground() {
                return (args == other).then_some(());
            }
            // O(arity) shallow sibling head fast-reject: catches mismatches on later arguments
            // (e.g. HOL4/CakeML `s(GiantType, Expr)` or CoqHammer `app(Type, Fun, Arg)`) in
            // nanoseconds before descending into giant leading type-tag subtrees!
            if args.len() >= 2 {
                for (x, y) in args.iter().zip(other.iter()) {
                    if let (FoTerm::App(fx, ax), FoTerm::App(fy, ay)) = (x, y) {
                        if fx != fy || ax.len() != ay.len() {
                            return None;
                        }
                    }
                }
            }
            let next = depth.checked_sub(1)?;
            // Borrow the source terms directly unless an application was
            // obtained by following a binding in the mutable substitution.
            if let (FoTerm::App(_, xs), FoTerm::App(_, ys)) = (s, t) {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    unify_pair(x, y, sym_sorts, subst, next, remaining)?;
                }
            } else {
                let (xs, ys) = (args.clone(), other.clone());
                for (x, y) in xs.iter().zip(ys.iter()).rev() {
                    unify_pair(x, y, sym_sorts, subst, next, remaining)?;
                }
            }
        }
        (FoTerm::Var(v), FoTerm::Var(w)) => {
            if v == w {
                return Some(());
            }
            if v.sort() != w.sort() {
                return None;
            }
            subst.bind(*v, FoTerm::Var(*w));
        }
        (FoTerm::Var(v), rhs) | (rhs, FoTerm::Var(v)) => {
            if !sym_sorts.is_empty() && v.sort() != term_sort(rhs, sym_sorts) {
                return None;
            }
            if occurs_under(*v, rhs, subst, depth, remaining)? {
                return None;
            }
            subst.bind(*v, rhs.clone());
        }
    }
    Some(())
}

/// Unify two atoms with many-sorted equality check.
/// For `Eq`, returns all distinct MGUs (both normal and swapped orientation).
pub(super) fn unify_atoms(a1: &FoAtom, a2: &FoAtom, sym_sorts: &[u16]) -> Vec<(FoSubst, bool)> {
    match (a1, a2) {
        (FoAtom::Pred(p1, args1), FoAtom::Pred(p2, args2)) => {
            if p1 != p2 || args1.len() != args2.len() {
                return Vec::new();
            }
            if args1.len() >= 2 {
                for (x, y) in args1.iter().zip(args2.iter()) {
                    if let (FoTerm::App(fx, ax), FoTerm::App(fy, ay)) = (x, y) {
                        if fx != fy || ax.len() != ay.len() {
                            return Vec::new();
                        }
                    }
                }
            }
            let mut subst = FoSubst::new();
            for (x, y) in args1.iter().zip(args2.iter()) {
                if !unify_into(x, y, sym_sorts, &mut subst) {
                    return Vec::new();
                }
            }
            subst.normalized().map(|s| (s, false)).into_iter().collect()
        }
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
            if !sym_sorts.is_empty() && term_sort(l1, sym_sorts) != term_sort(l2, sym_sorts) {
                return Vec::new();
            }
            let mut out = Vec::new();
            for (left, right, flipped) in [(l2, r2, false), (r2, l2, true)] {
                let mut subst = FoSubst::new();
                if !unify_into(l1, left, sym_sorts, &mut subst)
                    || !unify_into(r1, right, sym_sorts, &mut subst)
                {
                    continue;
                }
                let Some(mgu) = subst.normalized() else {
                    continue;
                };
                if out.first().is_none_or(|(prev, _)| *prev != mgu) {
                    out.push((mgu, flipped));
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

/// Zero-clone borrowed substitution for one-way matching (subsumption, demodulation,
/// condensation, unit/binary cutting). Stores up to 8 bindings inline on the stack with
/// zero heap allocation and zero `FoTerm::clone()` on failed matches!
pub(super) struct BorrowedSubst<'a> {
    inline: [Option<(VarId, &'a FoTerm)>; 8],
    inline_len: usize,
    extra: Vec<(VarId, &'a FoTerm)>,
}

impl<'a> BorrowedSubst<'a> {
    #[inline]
    pub(super) fn new() -> Self {
        Self {
            inline: [None; 8],
            inline_len: 0,
            extra: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.inline_len + self.extra.len()
    }

    #[inline]
    pub(super) fn truncate(&mut self, saved: usize) {
        if saved <= 8 {
            for slot in &mut self.inline[saved..self.inline_len] {
                *slot = None;
            }
            self.inline_len = saved;
            self.extra.clear();
        } else {
            self.extra.truncate(saved - 8);
        }
    }

    #[inline]
    pub(super) fn get(&self, v: VarId) -> Option<&'a FoTerm> {
        for slot in &self.inline[..self.inline_len] {
            if let Some((k, t)) = *slot {
                if k == v {
                    return Some(t);
                }
            }
        }
        for &(k, t) in &self.extra {
            if k == v {
                return Some(t);
            }
        }
        None
    }

    #[inline]
    pub(super) fn push(&mut self, v: VarId, t: &'a FoTerm) {
        if self.inline_len < 8 {
            self.inline[self.inline_len] = Some((v, t));
            self.inline_len += 1;
        } else {
            self.extra.push((v, t));
        }
    }

    pub(super) fn to_owned_subst(&self) -> FoSubst {
        let mut bindings = Vec::with_capacity(self.len());
        for slot in &self.inline[..self.inline_len] {
            if let Some((k, t)) = *slot {
                bindings.push((k, t.clone()));
            }
        }
        for &(k, t) in &self.extra {
            bindings.push((k, t.clone()));
        }
        FoSubst { bindings }
    }

    pub(super) fn apply_term(&self, term: &FoTerm) -> FoTerm {
        if self.len() == 0 || term.is_ground() {
            return term.clone();
        }
        match term {
            FoTerm::Var(v) => self.get(*v).cloned().unwrap_or(FoTerm::Var(*v)),
            FoTerm::App(f, args) => {
                let next = args.map_terms_cow(|a| self.apply_term(a));
                if next.ptr_eq(args) {
                    term.clone()
                } else {
                    FoTerm::App(*f, next)
                }
            }
        }
    }

    pub(super) fn apply_lit(&self, lit: &super::term::FoLit) -> super::term::FoLit {
        let atom = match &lit.atom {
            FoAtom::Pred(p, args) => FoAtom::Pred(*p, args.map_terms_cow(|a| self.apply_term(a))),
            FoAtom::Eq(l, r) => FoAtom::Eq(self.apply_term(l), self.apply_term(r)),
        };
        super::term::FoLit {
            positive: lit.positive,
            atom,
        }
    }

    pub(super) fn term_vars_bound(&self, term: &FoTerm) -> bool {
        if term.is_ground() {
            return true;
        }
        match term {
            FoTerm::Var(v) => self.get(*v).is_some(),
            FoTerm::App(_, args) => args.iter().all(|a| self.term_vars_bound(a)),
        }
    }

    pub(super) fn atom_vars_bound(&self, atom: &FoAtom) -> bool {
        match atom {
            FoAtom::Pred(_, args) => args.iter().all(|a| self.term_vars_bound(a)),
            FoAtom::Eq(l, r) => self.term_vars_bound(l) && self.term_vars_bound(r),
        }
    }
}

/// Zero-clone one-way matching into `BorrowedSubst<'a>` with recursion depth and sort guards.
#[inline]
pub(super) fn match_borrowed<'a>(
    pattern: &FoTerm,
    target: &'a FoTerm,
    sym_sorts: &[u16],
    subst: &mut BorrowedSubst<'a>,
) -> bool {
    match_borrowed_depth(pattern, target, sym_sorts, subst, MAX_SUBSTITUTION_DEPTH)
}

#[inline]
fn match_borrowed_depth<'a>(
    pattern: &FoTerm,
    target: &'a FoTerm,
    sym_sorts: &[u16],
    subst: &mut BorrowedSubst<'a>,
    depth: usize,
) -> bool {
    match (pattern, target) {
        (FoTerm::Var(v), _) => {
            match target {
                FoTerm::Var(w) => {
                    if v.sort() != w.sort() {
                        return false;
                    }
                }
                FoTerm::App(_, _) => {
                    if !sym_sorts.is_empty() && v.sort() != term_sort(target, sym_sorts) {
                        return false;
                    }
                }
            }
            match subst.get(*v) {
                Some(prev) => prev == target,
                None => {
                    subst.push(*v, target);
                    true
                }
            }
        }
        (FoTerm::App(f1, a1), FoTerm::App(f2, a2)) => {
            if f1 != f2
                || a1.len() != a2.len()
                || a1.cached_weight() > a2.cached_weight()
                || depth == 0
            {
                return false;
            }
            if a1.is_ground() {
                return a1 == a2;
            }
            if a1.len() >= 2 {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    if let (FoTerm::App(fx, ax), FoTerm::App(fy, ay)) = (x, y) {
                        if fx != fy || ax.len() != ay.len() {
                            return false;
                        }
                    } else if matches!(x, FoTerm::App(..)) && matches!(y, FoTerm::Var(_)) {
                        return false;
                    }
                }
            }
            let next = depth - 1;
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_borrowed_depth(x, y, sym_sorts, subst, next) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

/// Zero-clone backtrackable atom matching into `BorrowedSubst<'a>` (for `subsumes_lits` &
/// `condense_clause`). On `false`, `subst` is truncated back to its original length.
#[inline]
pub(super) fn match_atom_borrowed_bt<'a>(
    pattern: &FoAtom,
    target: &'a FoAtom,
    sym_sorts: &[u16],
    subst: &mut BorrowedSubst<'a>,
) -> bool {
    let saved = subst.len();
    match (pattern, target) {
        (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) => {
            if p1 != p2 || a1.len() != a2.len() {
                return false;
            }
            if a1.len() >= 2 {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    if let (FoTerm::App(fx, ax), FoTerm::App(fy, ay)) = (x, y) {
                        if fx != fy || ax.len() != ay.len() {
                            return false;
                        }
                    } else if matches!(x, FoTerm::App(..)) && matches!(y, FoTerm::Var(_)) {
                        return false;
                    }
                }
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_borrowed(x, y, sym_sorts, subst) {
                    subst.truncate(saved);
                    return false;
                }
            }
            true
        }
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
            if !sym_sorts.is_empty() && term_sort(l1, sym_sorts) != term_sort(l2, sym_sorts) {
                return false;
            }
            if match_borrowed(l1, l2, sym_sorts, subst) && match_borrowed(r1, r2, sym_sorts, subst)
            {
                return true;
            }
            subst.truncate(saved);
            if match_borrowed(l1, r2, sym_sorts, subst) && match_borrowed(r1, l2, sym_sorts, subst)
            {
                return true;
            }
            subst.truncate(saved);
            false
        }
        _ => false,
    }
}

/// Zero-clone atom matching returning `Some(eq_flipped)` on success.
#[inline]
pub(super) fn match_atom_borrowed_orient<'a>(
    pattern: &FoAtom,
    target: &'a FoAtom,
    sym_sorts: &[u16],
    subst: &mut BorrowedSubst<'a>,
) -> Option<bool> {
    let saved = subst.len();
    match (pattern, target) {
        (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) => {
            if p1 != p2 || a1.len() != a2.len() {
                return None;
            }
            if a1.len() >= 2 {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    if let (FoTerm::App(fx, ax), FoTerm::App(fy, ay)) = (x, y) {
                        if fx != fy || ax.len() != ay.len() {
                            return None;
                        }
                    } else if matches!(x, FoTerm::App(..)) && matches!(y, FoTerm::Var(_)) {
                        return None;
                    }
                }
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_borrowed(x, y, sym_sorts, subst) {
                    subst.truncate(saved);
                    return None;
                }
            }
            Some(false)
        }
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
            if !sym_sorts.is_empty() && term_sort(l1, sym_sorts) != term_sort(l2, sym_sorts) {
                return None;
            }
            if match_borrowed(l1, l2, sym_sorts, subst) && match_borrowed(r1, r2, sym_sorts, subst)
            {
                return Some(false);
            }
            subst.truncate(saved);
            if match_borrowed(l1, r2, sym_sorts, subst) && match_borrowed(r1, l2, sym_sorts, subst)
            {
                return Some(true);
            }
            subst.truncate(saved);
            None
        }
        _ => None,
    }
}

/// One-way matching into an existing owned `FoSubst` (used by Horn guard pre-seeding).
pub(super) fn match_into(
    pattern: &FoTerm,
    target: &FoTerm,
    sym_sorts: &[u16],
    subst: &mut FoSubst,
) -> bool {
    match_into_depth(pattern, target, sym_sorts, subst, MAX_SUBSTITUTION_DEPTH)
}

fn match_into_depth(
    pattern: &FoTerm,
    target: &FoTerm,
    sym_sorts: &[u16],
    subst: &mut FoSubst,
    depth: usize,
) -> bool {
    match (pattern, target) {
        (FoTerm::Var(v), _) => {
            match target {
                FoTerm::Var(w) => {
                    if v.sort() != w.sort() {
                        return false;
                    }
                }
                FoTerm::App(_, _) => {
                    if !sym_sorts.is_empty() && v.sort() != term_sort(target, sym_sorts) {
                        return false;
                    }
                }
            }
            match subst.get(*v) {
                Some(prev) => prev == target,
                None => {
                    subst.bind(*v, target.clone());
                    true
                }
            }
        }
        (FoTerm::App(f1, a1), FoTerm::App(f2, a2)) => {
            if f1 != f2 || a1.len() != a2.len() || depth == 0 {
                return false;
            }
            let next = depth - 1;
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !match_into_depth(x, y, sym_sorts, subst, next) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

/// One-way matching: find substitution `σ` such that `σ(pattern) == target`.
/// Uses `BorrowedSubst` internally so failed matches perform zero `FoTerm` clones!
pub(super) fn match_term(pattern: &FoTerm, target: &FoTerm, sym_sorts: &[u16]) -> Option<FoSubst> {
    let mut subst = BorrowedSubst::new();
    if match_borrowed(pattern, target, sym_sorts, &mut subst) {
        Some(subst.to_owned_subst())
    } else {
        None
    }
}

/// One-way matching of atoms (`σ(pattern) == target`, respecting equality symmetry).
/// Returns `(matcher, eq_flipped)`. Uses `BorrowedSubst` internally (zero clones on failure).
pub(super) fn match_atom_orient(
    pattern: &FoAtom,
    target: &FoAtom,
    sym_sorts: &[u16],
) -> Option<(FoSubst, bool)> {
    let mut subst = BorrowedSubst::new();
    let flipped = match_atom_borrowed_orient(pattern, target, sym_sorts, &mut subst)?;
    Some((subst.to_owned_subst(), flipped))
}

/// One-way matching of atoms extending an existing substitution, returning `(subst, eq_flipped)`.
pub(super) fn match_atom_extending_orient(
    pattern: &FoAtom,
    target: &FoAtom,
    sym_sorts: &[u16],
    base: &FoSubst,
) -> Option<(FoSubst, bool)> {
    let mut subst = BorrowedSubst::new();
    for (v, t) in &base.bindings {
        subst.push(*v, t);
    }
    let flipped = match_atom_borrowed_orient(pattern, target, sym_sorts, &mut subst)?;
    Some((subst.to_owned_subst(), flipped))
}
