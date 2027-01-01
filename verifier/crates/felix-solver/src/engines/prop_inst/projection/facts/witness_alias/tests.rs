use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use CoreType::Prop;
use Term::{Global, Truth};
type T = Term<u32>;
fn rel(k: u32, x: T, y: T) -> T {
    T::app(T::app(Global(k), x), y)
}
fn graph(x: T, z: T) -> T {
    rel(0, x, Lam(Set, z.into()))
}
fn output(x: T) -> T {
    Exists(
        Set,
        And(
            rel(1, x, Bound(0)).into(),
            T::app(Global(2), Bound(0)).into(),
        )
        .into(),
    )
}
fn input(g: T) -> T {
    T::forall(Set, T::imp(T::app(Global(2), Bound(0)), g))
}
fn verify(skip: usize, capture: bool, reverse: bool, cap: usize) -> bool {
    let ty = GlobalTyping::from_lookup(|id| {
        let arr = CoreType::arrow;
        Some(match id {
            0 => arr(Set, arr(arr(Set, Set), Set)),
            2 => arr(Set, Prop),
            _ => arr(Set, arr(Set, Prop)),
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), ty);
    for _ in 0..3 {
        ctx = ctx.extend_binder(Set)
    }
    let mut name = Bound(1);
    let mut value = graph(Bound(0), if capture { Bound(1) } else { Bound(0) });
    if reverse {
        std::mem::swap(&mut name, &mut value);
    }
    let hs = [
        Eq(Set, name.into(), value.into()),
        rel(4, Bound(0), Bound(2)),
        input(And(rel(3, Bound(1), Bound(0)).into(), Truth.into())),
    ];
    for (i, h) in hs.iter().enumerate() {
        if skip != i {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
        }
    }
    let rule = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                input(rel(3, Bound(2), Bound(0))),
                T::imp(
                    rel(4, Bound(1), Bound(0)),
                    output(graph(Bound(2), Bound(0))),
                ),
            ),
        ),
    );
    let laws = [("transport", rule)];
    check_using(
        &ctx,
        &laws,
        &output(Bound(2)),
        cap,
        super::super::super::via_witness_alias,
    )
}
#[test]
fn recover_hidden_input_and_project_under_the_guard() {
    for reverse in [false, true] {
        assert!(verify(99, false, reverse, 768));
    }
}
#[test]
fn missing_inputs_and_capture_are_not_proofs() {
    for skip in 0..3 {
        assert!(!verify(skip, false, false, 768));
    }
    assert!(!verify(99, true, false, 768));
    assert!(!verify(99, false, false, 1));
}
