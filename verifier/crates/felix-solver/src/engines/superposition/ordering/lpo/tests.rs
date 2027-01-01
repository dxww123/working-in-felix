use super::super::{atom_strictly_greater, orient_eq, FoAtom, OrderingKind, VarId};
use super::*;

fn precedence() -> SymPrecedence {
    SymPrecedence {
        ranks: (0..8).collect(),
        weights: vec![1; 8],
        uniform_weights: true,
        split_preds: vec![false; 8],
        ho_structural: Vec::new(),
        fool_const_count: 0,
    }
}

fn app(head: u32, args: Vec<FoTerm>) -> FoTerm {
    FoTerm::app(SymId(head), args)
}

fn tower(head: u32, leaf: u32, depth: usize, reserve: usize) -> FoTerm {
    (0..depth).fold(app(leaf, vec![]), |term, _| {
        let mut args = Vec::with_capacity(reserve);
        args.push(term);
        app(head, args)
    })
}

/// The first child produces many overlapping negative comparisons. Only
/// the second child establishes that the right term is a proper subterm.
fn shared_comparisons(depth: usize, reserve: usize) -> (FoTerm, FoTerm) {
    let t = tower(2, 4, depth, reserve);
    let s = app(
        1,
        vec![tower(3, 0, depth, reserve), app(5, vec![t.clone()])],
    );
    (s, t)
}

fn observed<const N: usize>(
    left: &FoTerm,
    right: &FoTerm,
    prec: &SymPrecedence,
) -> (Option<bool>, usize) {
    let mut cmp = Comparison::<N>::new(prec, STEP_LIMIT);
    let answer = cmp.greater(Node::Term(left), Node::Term(right));
    (answer, cmp.remaining)
}

#[test]
fn collisions_and_allocator_layout_cannot_change_order_or_work() {
    let prec = precedence();
    for depth in [9, 19, 20, 21, 28, 40] {
        let (s, t) = shared_comparisons(depth, 1);
        let expected = observed::<INLINE_PAIRS>(&s, &t, &prec);
        if depth <= 28 {
            assert_eq!(expected.0, Some(true));
            assert_eq!(compare(&s, &t, &prec), TermCmp::Greater);
            assert_eq!(compare(&t, &s, &prec), TermCmp::Less);
        }
        for reserve in [1, 2, 7, 19, 37] {
            let (lhs, rhs) = shared_comparisons(depth, reserve);
            assert_eq!((&lhs, &rhs), (&s, &t));
            // A single inline slot forces every distinct subsequent pair
            // into the spill table, independent of allocator behavior.
            assert_eq!(observed::<1>(&lhs, &rhs, &prec), expected);
            assert_eq!(observed::<INLINE_PAIRS>(&lhs, &rhs, &prec), expected);
        }
    }
}

#[test]
fn incomplete_directions_cannot_orient_a_rewrite_or_cache_a_negative() {
    let prec = precedence();
    let (s, t) = shared_comparisons(40, 1);
    assert_eq!(observed::<1>(&s, &t, &prec), (None, 0));
    assert_eq!(compare(&s, &t, &prec), TermCmp::BudgetExhausted);
    assert_eq!(orient_eq(OrderingKind::Lpo, &s, &t, &prec), None);
    let mut cmp = Comparison::<1>::new(&prec, 2);
    assert_eq!(cmp.greater(Node::Term(&s), Node::Term(&t)), None);
    assert_eq!(cmp.memo.get((&s, &t)), None);
}

// Small, exhaustive oracle for the subterm and lexicographic cases. The
// test signature uses distinct symbols for constants and binary functions.
fn reference(s: &FoTerm, t: &FoTerm, prec: &SymPrecedence) -> bool {
    let FoTerm::App(f, lhs) = s else { return false };
    let FoTerm::App(g, rhs) = t else {
        return lhs.iter().any(|a| a == t || reference(a, t, prec));
    };
    let dominates_children = rhs.iter().all(|b| reference(s, b, prec));
    let larger_head = prec.rank(*f) > prec.rank(*g);
    let lex = f == g
        && lhs
            .iter()
            .zip(rhs)
            .find(|(a, b)| a != b)
            .is_some_and(|(a, b)| reference(a, b, prec));
    lhs.iter().any(|a| a == t || reference(a, t, prec))
        || (dominates_children && (larger_head || lex))
}

#[test]
fn terms_and_virtual_predicates_obey_the_same_strict_order() {
    let prec = precedence();
    let leaves = [
        app(0, vec![]),
        app(4, vec![]),
        FoTerm::Var(VarId(0)),
        FoTerm::Var(VarId(1)),
    ];
    let mut terms = leaves.to_vec();
    for f in [2, 3] {
        for a in &leaves {
            for b in &leaves {
                terms.push(app(f, vec![a.clone(), b.clone()]));
            }
        }
    }
    for s in &terms {
        for t in &terms {
            let gt = reference(s, t, &prec);
            let expected = if gt {
                TermCmp::Greater
            } else if reference(t, s, &prec) {
                TermCmp::Less
            } else if s == t {
                TermCmp::Equal
            } else {
                TermCmp::Incomparable
            };
            assert_eq!(compare(s, t, &prec), expected, "{s:?} vs {t:?}");
            if let FoTerm::App(f, lhs) = s {
                let pred = FoAtom::Pred(*f, lhs.clone());
                let eq = FoAtom::Eq(t.clone(), t.clone());
                let greater = |x, y| atom_strictly_greater(OrderingKind::Lpo, x, y, &prec);
                assert_eq!(greater(&pred, &eq), gt);
                assert_eq!(greater(&eq, &pred), expected == TermCmp::Less);
                if let FoTerm::App(g, rhs) = t {
                    let other = FoAtom::Pred(*g, rhs.clone());
                    assert_eq!(greater(&pred, &other), gt);
                }
            }
        }
    }
}
