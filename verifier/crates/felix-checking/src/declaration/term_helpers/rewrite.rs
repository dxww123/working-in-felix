//! Bounded, speculative equality matching. A failed match (including exhausted
//! fuel) produces no proof. The kernel still checks every successful rewrite.
use super::*;
use CanonicalTerm::*;

type Term = CanonicalTerm<GlobalId>;
type Pair = (Term, Term);

pub(super) struct Rewrite {
    remaining: u64,
}

impl Rewrite {
    pub(super) fn new() -> Self {
        Self { remaining: 1 << 20 }
    }

    fn charge(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(())
    }

    fn equal(&mut self, a: &Term, b: &Term) -> Option<bool> {
        a.counted_eq_with(b, &mut || self.charge().ok_or(())).ok()
    }

    fn spine<'a>(&mut self, mut term: &'a Term) -> Option<(&'a Term, Vec<&'a Term>)> {
        let mut args = Vec::new();
        while let App(f, a) = term {
            self.charge()?;
            args.push(a.as_ref());
            term = f;
        }
        Some((term, args))
    }

    fn shift(&mut self, amount: usize, cutoff: usize, t: &Term) -> Option<Term> {
        let (result, left) = felix_core::counted_shift_canonical(self.remaining, amount, cutoff, t);
        self.remaining = left;
        result.ok()
    }

    // Prefer argument differences, but if one fails, roll back *all* of that
    // application's tentative pairs and try the application as a single set.
    pub(super) fn differences(&mut self, h: &Term, t: &Term) -> Option<Vec<Pair>> {
        enum Frame<'a> {
            Visit(&'a Term, &'a Term, usize, bool),
            Alternative(&'a Term, &'a Term, usize, usize),
        }
        let mut stack = vec![Frame::Visit(h, t, 0, false)];
        let mut pairs = Vec::new();
        let mut matched = true;
        while let Some(frame) = stack.pop() {
            self.charge()?;
            let (h, t, d, set, whole) = match frame {
                Frame::Visit(h, t, d, set) if matched => (h, t, d, set, false),
                Frame::Alternative(h, t, d, len) if !matched => {
                    pairs.truncate(len);
                    (h, t, d, true, true)
                }
                _ => continue,
            };
            if !whole {
                if std::ptr::eq(h, t) {
                    continue;
                }
                match (h, t) {
                    (Forall(x, a), Forall(y, b)) | (Exists(x, a), Exists(y, b))
                        if !set && x == y =>
                    {
                        stack.push(Frame::Visit(a, b, d + 1, false));
                        continue;
                    }
                    (Lam(x, a), Lam(y, b)) if set && x == y => {
                        stack.push(Frame::Visit(a, b, d + 1, true));
                        continue;
                    }
                    (Not(a), Not(b)) if !set => {
                        stack.push(Frame::Visit(a, b, d, false));
                        continue;
                    }
                    (And(a, b), And(c, e)) | (Or(a, b), Or(c, e)) | (Imp(a, b), Imp(c, e))
                        if !set =>
                    {
                        stack.push(Frame::Visit(b, e, d, false));
                        stack.push(Frame::Visit(a, c, d, false));
                        continue;
                    }
                    (Eq(x, a, b), Eq(y, c, e)) if !set && x == y => {
                        let child_set = *x == CoreType::Set;
                        stack.push(Frame::Visit(b, e, d, child_set));
                        stack.push(Frame::Visit(a, c, d, child_set));
                        continue;
                    }
                    (App(_, _), App(_, _)) => {
                        // Spines are collected right-to-left, matching stack push order.
                        let (lh, la) = self.spine(h)?;
                        let (rh, ra) = self.spine(t)?;
                        if la.len() == ra.len() && self.equal(lh, rh)? {
                            if set {
                                stack.push(Frame::Alternative(h, t, d, pairs.len()));
                            }
                            for (a, b) in la.into_iter().zip(ra) {
                                stack.push(Frame::Visit(a, b, d, true));
                            }
                            continue;
                        }
                    }
                    _ => {
                        if self.equal(h, t)? {
                            continue;
                        }
                    }
                }
            }
            matched = false;
            let eligible = |v: &Term| {
                matches!(
                    v,
                    Bound(_) | Global(_) | Intrinsic(_) | OpaqueInteger(_) | App(_, _)
                )
            };
            if set && eligible(h) && eligible(t) {
                let mut unshift = |v: &Term| {
                    crate::elaboration::unshift_with_budget(v, d, 0, &mut self.remaining)
                };
                if let (Some(a), Some(b)) = (unshift(h), unshift(t)) {
                    let mut duplicate = false;
                    for (x, y) in &pairs {
                        if self.equal(&a, x)? && self.equal(&b, y)? {
                            duplicate = true;
                            break;
                        }
                    }
                    if !duplicate {
                        pairs.push((a, b));
                    }
                    matched = pairs.len() <= 8;
                }
            }
        }
        matched.then_some(pairs)
    }

    /// Simultaneously rebuild the predicate body and the rewritten term.
    /// Binder depth is independent of the traversal stack.
    pub(super) fn predicate(
        &mut self,
        cur: &Term,
        target: &Term,
        a: &Term,
        b: &Term,
    ) -> Option<Pair> {
        enum Frame<'a> {
            Visit(&'a Term, &'a Term, usize),
            Unary(&'a Term),
            Binary(&'a Term),
        }
        let mut stack = vec![Frame::Visit(cur, target, 0)];
        let mut values: Vec<Pair> = Vec::new();
        while let Some(frame) = stack.pop() {
            self.charge()?;
            match frame {
                Frame::Visit(c, t, d) => {
                    if std::mem::discriminant(c) == std::mem::discriminant(a) {
                        let from = self.shift(d, 0, a)?;
                        if self.equal(c, &from)? {
                            let to = self.shift(d, 0, b)?;
                            if self.equal(t, &to)? {
                                values.push((Bound(d), to));
                                continue;
                            }
                        }
                    }
                    match (c, t) {
                        (Not(x), Not(y))
                        | (Lam(_, x), Lam(_, y))
                        | (Forall(_, x), Forall(_, y))
                        | (Exists(_, x), Exists(_, y)) => {
                            stack.push(Frame::Unary(c));
                            stack.push(Frame::Visit(x, y, d + usize::from(!matches!(c, Not(_)))));
                        }
                        (And(x, y), And(u, v))
                        | (Or(x, y), Or(u, v))
                        | (Imp(x, y), Imp(u, v))
                        | (App(x, y), App(u, v))
                        | (Eq(_, x, y), Eq(_, u, v)) => {
                            stack.push(Frame::Binary(c));
                            stack.push(Frame::Visit(y, v, d));
                            stack.push(Frame::Visit(x, u, d));
                        }
                        _ => values.push((self.shift(1, d, c)?, c.clone())),
                    }
                }
                Frame::Unary(node) => {
                    let build = |x| match node {
                        Not(_) => Term::not(x),
                        Lam(ty, _) => Term::lam(ty.clone(), x),
                        Forall(ty, _) => Term::forall(ty.clone(), x),
                        Exists(ty, _) => Term::exists(ty.clone(), x),
                        _ => unreachable!(),
                    };
                    let (p, n) = values.pop()?;
                    values.push((build(p), build(n)));
                }
                Frame::Binary(node) => {
                    let build = |x, y| match node {
                        And(..) => Term::and(x, y),
                        Or(..) => Term::or(x, y),
                        Imp(..) => Term::imp(x, y),
                        App(..) => Term::app(x, y),
                        Eq(ty, ..) => Term::eq_term(ty.clone(), x, y),
                        _ => unreachable!(),
                    };
                    let (q, m) = values.pop()?;
                    let (p, n) = values.pop()?;
                    values.push((build(p, q), build(n, m)));
                }
            }
        }
        values.pop()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_quantified_rewrite_preserves_bound_and_free_indices() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 4096;
                let wrap = |mut t| {
                    for _ in 0..depth {
                        t = Term::forall(CoreType::Set, t);
                    }
                    t
                };
                let h = wrap(Term::eq_term(CoreType::Set, Bound(depth), Bound(0)));
                let t = wrap(Term::eq_term(CoreType::Set, Global(GlobalId(42)), Bound(0)));
                let mut rw = Rewrite::new();
                let pairs = rw.differences(&h, &t).unwrap();
                assert_eq!(pairs, [(Bound(0), Global(GlobalId(42)))]);
                let (body, next) = rw.predicate(&h, &t, &pairs[0].0, &pairs[0].1).unwrap();
                assert_eq!(body, h);
                assert_eq!(next, t);
                assert!(Rewrite { remaining: 8 }.differences(&h, &t).is_none());
                assert!(Rewrite { remaining: 8 }
                    .predicate(&h, &t, &pairs[0].0, &pairs[0].1)
                    .is_none());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn application_fallback_discards_partial_matches_and_respects_exact_budget() {
        // The first argument admits a rewrite. The second would capture a
        // bound variable, so only the enclosing set application is eligible.
        let app = |arg, body| {
            Term::app(
                Term::app(Global(GlobalId(1)), arg),
                Term::lam(CoreType::Set, body),
            )
        };
        let left = app(Global(GlobalId(2)), Bound(0));
        let right = app(Global(GlobalId(3)), Global(GlobalId(4)));
        let eq = |t| Term::eq_term(CoreType::Set, t, Global(GlobalId(5)));
        let (h, t) = (eq(left.clone()), eq(right.clone()));
        let mut rw = Rewrite::new();
        let pairs = rw.differences(&h, &t).unwrap();
        assert_eq!(pairs, [(left.clone(), right.clone())]);
        let start = rw.remaining;
        let result = rw.predicate(&h, &t, &left, &right).unwrap();
        assert_eq!(result, (eq(Bound(0)), t.clone()));
        let cost = start - rw.remaining;
        assert_eq!(
            Rewrite { remaining: cost }.predicate(&h, &t, &left, &right),
            Some(result)
        );
        assert!(Rewrite {
            remaining: cost - 1
        }
        .predicate(&h, &t, &left, &right)
        .is_none());
    }

    #[test]
    fn rewrite_rejects_capture_and_shifts_untouched_free_variables() {
        let wrap = |x| Term::exists(CoreType::Set, Term::eq_term(CoreType::Set, x, Bound(2)));
        let mut rw = Rewrite::new();
        assert!(rw.differences(&wrap(Bound(0)), &wrap(Bound(1))).is_none());
        let (p, n) = rw
            .predicate(
                &wrap(Bound(1)),
                &wrap(Global(GlobalId(42))),
                &Bound(0),
                &Global(GlobalId(42)),
            )
            .unwrap();
        assert_eq!(
            p,
            Term::exists(
                CoreType::Set,
                Term::eq_term(CoreType::Set, Bound(1), Bound(3))
            )
        );
        assert_eq!(n, wrap(Global(GlobalId(42))));
    }
}
