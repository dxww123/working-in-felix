use super::super::term::SymId;
use super::*;

fn var(n: usize) -> FoTerm {
    FoTerm::Var(VarId(n as u32))
}

fn f(args: Vec<FoTerm>) -> FoTerm {
    FoTerm::app(SymId(0), args)
}

fn chain(n: usize) -> FoSubst {
    FoSubst {
        bindings: (0..n).map(|i| (VarId(i as u32), var(i + 1))).collect(),
    }
}

#[test]
fn dereference_never_treats_a_partial_path_as_a_fresh_variable() {
    let limit = MAX_SUBSTITUTION_DEPTH;
    let boundary = chain(limit);
    assert_eq!(deref(&var(0), &boundary), Some(&var(limit)));
    let normalized = boundary.normalized().unwrap();
    assert_eq!(normalized.apply_term(&var(0)), var(limit));

    let mut long = chain(limit + 2);
    let original = long.clone();
    assert_eq!(deref(&var(0), &long), None);
    assert!(!unify_into(&var(0), &f(vec![]), &[], &mut long));
    assert_eq!(long, original);
    assert!(long.normalized().is_none());

    // The reverse numbering resolves suffixes first. Memo hits must not
    // shorten the measured path.
    for n in [limit, limit + 1] {
        let backward = FoSubst {
            bindings: (1..=n).map(|i| (VarId(i as u32), var(i - 1))).collect(),
        };
        assert_eq!(backward.normalized().is_some(), n == limit);
    }
}

#[test]
fn exhausted_occurs_check_discards_all_tentative_bindings() {
    let limit = MAX_SUBSTITUTION_DEPTH + 1;
    let mut subst = chain(limit);
    let original = subst.clone();
    let left = f(vec![var(limit + 1), var(limit)]);
    let right = f(vec![f(vec![]), f(vec![var(0)])]);
    assert!(!unify_into(&left, &right, &[], &mut subst));
    assert_eq!(subst, original);
}

#[test]
fn cycles_abort_normalization_for_small_and_sparse_variables() {
    for v in [0, 500] {
        let mut cycle = FoSubst::new();
        cycle.bind(VarId(v), FoTerm::Var(VarId(v + 1)));
        cycle.bind(VarId(v + 1), FoTerm::Var(VarId(v)));
        assert_eq!(deref(&FoTerm::Var(VarId(v)), &cycle), None);
        assert!(cycle.clone().normalized().is_none());
        cycle.bind(VarId(v + 1), f(vec![FoTerm::Var(VarId(v))]));
        assert!(cycle.normalized().is_none());
    }
    let mut single = FoSubst::new();
    single.bind(VarId(4), f(vec![var(4)]));
    assert!(single.normalized().is_none());
}

#[test]
fn expansion_is_bounded_and_small_mgus_really_unify() {
    let mut repeated = FoSubst::new();
    for i in 0..32 {
        repeated.bind(VarId(i), f(vec![var(i as usize + 1); 2]));
    }
    assert!(repeated.normalized().is_none());
    let left = f(vec![var(0), var(1), var(2)]);
    let right = f(vec![var(1), f(vec![var(2), var(2)]), f(vec![])]);
    let mgu = unify(&left, &right, &[]).unwrap();
    let common = mgu.apply_term(&left);
    assert_eq!(common, mgu.apply_term(&right));
    assert_eq!(common, mgu.apply_term(&common));
}

#[test]
fn var_and_app_with_distinct_sorts_never_unify_or_match() {
    let v_set = FoTerm::Var(VarId::new(0, 0));
    let v_prop = FoTerm::Var(VarId::new(1, 1));
    let c_prop = FoTerm::constant(SymId(1));
    let sym_sorts = [0u16, 1u16];
    assert!(unify(&v_set, &c_prop, &sym_sorts).is_none());
    assert!(unify(&c_prop, &v_set, &sym_sorts).is_none());
    assert!(match_term(&v_set, &c_prop, &sym_sorts).is_none());
    let mut owned = FoSubst::new();
    assert!(!match_into(&v_set, &c_prop, &sym_sorts, &mut owned));
    // Matching sort succeeds cleanly.
    assert!(unify(&v_prop, &c_prop, &sym_sorts).is_some());
    assert!(match_term(&v_prop, &c_prop, &sym_sorts).is_some());
}

#[test]
fn self_var_unify_and_sibling_fast_reject_stay_exact() {
    // Unifying a variable with itself produces no self-cycle binding.
    let mgu_self = unify(&var(3), &var(3), &[]).unwrap();
    assert!(mgu_self.bindings.is_empty());

    // Sibling fast-reject must NOT fire falsely when a sibling is a bound variable in `subst`.
    let g = |args: Vec<FoTerm>| FoTerm::app(SymId(1), args);
    let h = |args: Vec<FoTerm>| FoTerm::app(SymId(2), args);
    let mut subst = FoSubst::new();
    subst.bind(VarId(0), g(vec![]));
    let t1 = f(vec![var(0), h(vec![])]);
    let t2 = f(vec![g(vec![]), h(vec![])]);
    assert!(unify_into(&t1, &t2, &[], &mut subst));

    // Genuine sibling head mismatch rejects cleanly even with deep leading sibling.
    let t3 = f(vec![var(1), g(vec![])]);
    let t4 = f(vec![var(1), h(vec![])]);
    assert!(unify(&t3, &t4, &[]).is_none());

    // `match_borrowed` `(App, Var)` sibling fast-reject.
    let mut bsubst = BorrowedSubst::new();
    let pat = f(vec![var(0), g(vec![])]);
    let tgt = f(vec![h(vec![]), var(1)]);
    assert!(!match_borrowed(&pat, &tgt, &[], &mut bsubst));
}
