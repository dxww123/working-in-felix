use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;

#[test]
fn reassociation_discharges_guards_before_rewriting() {
    use CanonicalTerm::{Bound, Global};
    use CoreType::{Prop, Set};
    type T = CanonicalTerm<u32>;
    let typing = GlobalTyping::from_lookup(|id| match id {
        0 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
        1 => Some(CoreType::arrow(Set, Prop)),
        _ => Some(Set),
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let op = |a, b| T::app(T::app(Global(0), a), b);
    let guard = |x| T::app(Global(1), x);
    let law = |x: T, y: T, z: T| {
        T::Eq(
            Set,
            Arc::new(op(op(x.clone(), y.clone()), z.clone())),
            Arc::new(op(x, op(y, z))),
        )
    };
    let rule = T::forall(
        Set,
        T::imp(
            guard(Bound(0)),
            T::forall(Set, T::forall(Set, law(Bound(2), Bound(1), Bound(0)))),
        ),
    );
    let fact = root.scoped_term(&rule).unwrap().close().unwrap();
    let premises = [SolverPremise {
        name: "assoc",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    let run = |ctx: &ProofContext<u32>| {
        let goal = ctx
            .scoped_term(&law(Global(2), Global(3), Global(4)))
            .unwrap();
        let problem = SolverProblem {
            ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(ctx, &premises, 0, 128);
        let mut budget = BudgetTracker::new(SolverBudget::default());
        let mut work = 0;
        let proof = try_prove(&problem, &mut budget, &mut rec, &mut work);
        assert_eq!(
            work,
            SolverBudget::default().max_work - budget.remaining_work()
        );
        if let Some(pf) = proof {
            assert_eq!(rec.into_used_premises(), vec![0]);
            let replayed = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                std::slice::from_ref(&fact),
                ctx.types(),
                ctx.hypotheses(),
                pf.derivation(),
            )
            .unwrap();
            assert_eq!(goal.term(), replayed.term());
            true
        } else {
            assert_eq!(rec.proof_nodes(), 0);
            false
        }
    };
    assert!(!run(&root));
    let ctx = root.extend_hypothesis(root.scoped_term(&guard(Global(2))).unwrap());
    assert!(run(&ctx));
}

type T = CanonicalTerm<u32>;
fn eq(l: T, r: T) -> T {
    T::Eq(CoreType::Set, l.into(), r.into())
}

use super::super::test_support::check;

#[test]
fn guarded_iteration_survives_renaming_and_irrelevant_premises() {
    use CanonicalTerm::{Bound, Global};
    use CoreType::{Prop, Set};
    for offset in [12, 511] {
        let typing = GlobalTyping::from_lookup(move |id: &u32| match id.checked_sub(offset)? {
            0 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
            1 => Some(CoreType::arrow(Set, Set)),
            2 => Some(CoreType::arrow(Set, Prop)),
            _ => Some(Set),
        });
        let root = ProofContext::root(checked_foundation().unwrap(), typing);
        let step = |x| T::app(Global(offset + 1), x);
        let domain = |x| T::app(Global(offset + 2), x);
        let iter = |a, b| T::app(T::app(Global(offset), a), b);
        let seed = Global(offset + 3);
        let elem = Global(offset + 4);
        let base = T::forall(Set, eq(iter(Bound(0), seed.clone()), Bound(0)));
        let law = T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    domain(Bound(0)),
                    eq(
                        iter(Bound(1), step(Bound(0))),
                        step(iter(Bound(1), Bound(0))),
                    ),
                ),
            ),
        );
        let closure = T::forall(Set, T::imp(domain(Bound(0)), domain(step(Bound(0)))));
        let chain = |term| (0..10).fold(term, |v, _| step(v));
        let goal = eq(iter(elem.clone(), chain(seed.clone())), chain(elem));
        let mut laws = vec![("base", base), ("closure", closure), ("iterate", law)];
        assert!(!check(&root, &laws, &goal, 2048));
        laws.push(("witness", domain(seed)));
        assert!(check(&root, &laws, &goal, 2048));
        laws.reverse();
        for (name, _) in &mut laws {
            *name = "renamed";
        }
        laws.insert(0, ("unrelated", domain(Global(offset + 17))));
        assert!(check(&root, &laws, &goal, 2048));
        assert!(!check(&root, &laws, &goal, 2));
    }
}

#[test]
fn commutative_factorization_checks_the_guard_and_local_equation() {
    use CanonicalTerm::{Bound, Global, Intrinsic};
    use CoreType::{Prop, Set};
    let typing = GlobalTyping::from_lookup(|id: &u32| match id {
        0 => Some(CoreType::arrow(Set, Set)),
        1 => Some(Prop),
        _ => Some(Set),
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing).extend_binder(Set);
    let combine = |x, y| {
        T::app(
            Global(0),
            T::app(T::app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y),
        )
    };
    let assoc = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    Global(1),
                    eq(
                        combine(combine(Bound(2), Bound(1)), Bound(0)),
                        combine(Bound(2), combine(Bound(1), Bound(0))),
                    ),
                ),
            ),
        ),
    );
    let comm = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                Global(1),
                eq(combine(Bound(1), Bound(0)), combine(Bound(0), Bound(1))),
            ),
        ),
    );
    let laws = [("one", comm), ("two", assoc)];
    let local = eq(combine(Global(2), Global(5)), combine(Global(6), Global(7)));
    let target = eq(
        combine(combine(Global(4), Global(5)), combine(Global(3), Global(2))),
        combine(combine(Global(6), Global(3)), combine(Global(7), Global(4))),
    );
    let partial = root.extend_hypothesis(root.scoped_term(&local).unwrap());
    let guard = root.scoped_term(&Global(1)).unwrap();
    assert!(!check(&partial, &laws, &target, 2048));
    assert!(!check(
        &root.extend_hypothesis(guard.clone()),
        &laws,
        &target,
        2048
    ));
    assert!(check(
        &partial.extend_hypothesis(guard),
        &laws,
        &target,
        2048
    ));
}

fn all(n: usize, t: T) -> T {
    (0..n).fold(t, |u, _| T::forall(CoreType::Set, u))
}

#[test]
fn guarded_permutation_needs_each_domain_witness() {
    use CanonicalTerm::{Bound, Global};
    use CoreType::{Prop, Set};
    let types = GlobalTyping::from_lookup(|id: &u32| match id {
        7 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
        8 => Some(CoreType::arrow(Set, Prop)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types).extend_binder(Set);
    let op = |x, y| T::app(T::app(Global(7), x), y);
    let valid = |x| T::app(Global(8), x);
    let law = |n, t| all(n, (0..n).fold(t, |b, i| T::imp(valid(Bound(i)), b)));
    let assoc = law(
        3,
        eq(
            op(op(Bound(2), Bound(1)), Bound(0)),
            op(Bound(2), op(Bound(1), Bound(0))),
        ),
    );
    let comm = law(2, eq(op(Bound(1), Bound(0)), op(Bound(0), Bound(1))));
    let laws = [
        ("unrelated", valid(Global(13))),
        ("combine", assoc),
        ("exchange", comm),
    ];
    let goal = eq(
        op(op(Bound(0), Global(2)), Global(3)),
        op(Global(4), Bound(0)),
    );
    let local = eq(op(Global(3), Global(2)), Global(4));
    for fact in [local, valid(Bound(0)), valid(Global(2)), valid(Global(4))] {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&fact).unwrap());
    }
    assert!(!check(&ctx, &laws, &goal, 2048));
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&valid(Global(3))).unwrap());
    assert!(!check(&ctx, &laws[..2], &goal, 2048));
    assert!(!check(&ctx, &laws, &goal, 4));
    assert!(check(&ctx, &laws, &goal, 2048));
}

#[test]
fn translating_a_relation_requires_both_directions_and_the_transport_law() {
    use CanonicalTerm::{Bound, Global};
    use CoreType::{Prop, Set};
    let types = GlobalTyping::from_lookup(|id: &u32| match id {
        7 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
        9 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        _ => Some(Set),
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), types).extend_binder(Set);
    let op = |x, y| T::app(T::app(Global(7), x), y);
    let rel = |x, y| T::app(T::app(Global(9), x), y);
    let assoc = all(
        3,
        eq(
            op(op(Bound(2), Bound(1)), Bound(0)),
            op(Bound(2), op(Bound(1), Bound(0))),
        ),
    );
    let comm = all(2, eq(op(Bound(1), Bound(0)), op(Bound(0), Bound(1))));
    let left = all(1, eq(op(Global(0), Bound(0)), Bound(0)));
    let cancel = |a, b| eq(op(Global(a), Global(b)), Global(0));
    let move_both = all(
        3,
        T::imp(
            rel(Bound(2), Bound(1)),
            rel(op(Bound(2), Bound(0)), op(Bound(1), Bound(0))),
        ),
    );
    let shifted = |u, v| rel(op(Global(10), Global(u)), op(Global(11), Global(v)));
    let goal = T::Eq(Prop, shifted(1, 2).into(), shifted(3, 4).into());
    let mut laws = vec![
        ("left", left),
        ("comm", comm),
        ("assoc", assoc),
        ("a", cancel(1, 4)),
        ("b", cancel(2, 3)),
        ("c", cancel(3, 2)),
        ("d", cancel(4, 1)),
        (
            "cancel common terms",
            all(
                3,
                T::imp(
                    rel(op(Bound(2), Bound(0)), op(Bound(1), Bound(0))),
                    rel(Bound(2), Bound(1)),
                ),
            ),
        ),
    ];
    assert!(!check(&ctx, &laws, &goal, 2048));
    laws.push(("transport", move_both));
    assert!(check(&ctx, &laws, &goal, 2048));
    laws.remove(6);
    assert!(!check(&ctx, &laws, &goal, 2048));
}
