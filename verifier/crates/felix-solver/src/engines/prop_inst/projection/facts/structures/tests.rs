use super::super::super::super::test_support::check;
use super::*;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;
type T = Term<u32>;
type C = ProofContext<u32>;
fn context() -> C {
    let arrow = CoreType::arrow;
    let names = GlobalTyping::from_lookup(move |i: &u32| {
        Some(match i {
            11..=17 => arrow(Set, Set),
            18 | 20..=23 => arrow(Set, arrow(Set, Set)),
            19 => arrow(Set, Prop),
            _ => Set,
        })
    });
    ProofContext::root(checked_foundation().unwrap(), names)
}
fn given(ctx: &C, term: T) -> C {
    ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap())
}
fn app(op: u32, x: T) -> T {
    T::app(Global(op), x)
}
fn bin(op: u32, x: T, y: T) -> T {
    T::app(app(op, x), y)
}
fn member(x: T, y: T) -> T {
    T::app(T::app(Intrinsic(CoreIntrinsicTag::Member), x), y)
}
use Term::Intrinsic;
fn all(t: T) -> T {
    T::forall(Set, t)
}
fn eq(x: T, y: T) -> T {
    T::eq_term(Set, x, y)
}
fn iff(x: T, y: T) -> T {
    T::eq_term(Prop, x, y)
}
fn fields(output: T) -> T {
    all(all(T::imp(
        app(19, Bound(1)),
        T::imp(eq(Bound(0), app(11, Bound(1))), output),
    )))
}
fn defined() -> C {
    given(&context(), eq(Global(9), app(11, Global(10))))
}
#[test]
fn mapping_a_computed_difference_needs_all_type_and_map_laws() {
    let add = |x, y| app(12, bin(18, x, y));
    let neg = |x| app(13, x);
    let map = |x| app(14, x);
    let plus = |x, y| app(15, bin(18, x, y));
    let minus = |x| app(16, x);
    let small = |x| member(x, Global(1));
    let large = |x| member(x, Global(2));
    let input = |x, y| member(x, y);
    let and = T::and;
    let imp = T::imp;
    let law = fields(and(
        app(19, Global(8)),
        all(imp(
            large(Bound(0)),
            and(
                small(Global(4)),
                all(imp(input(Bound(0), Bound(1)), small(Bound(0)))),
            ),
        )),
    ));
    let relation = all(all(imp(
        and(small(Bound(1)), large(Bound(0))),
        iff(input(Bound(1), Bound(0)), eq(map(Bound(1)), Bound(0))),
    )));
    let add_type = all(all(imp(
        small(Bound(1)),
        imp(small(Bound(0)), small(add(Bound(1), Bound(0)))),
    )));
    let neg_type = all(imp(small(Bound(0)), small(neg(Bound(0)))));
    let preserve = all(all(imp(
        small(Bound(1)),
        imp(
            small(Bound(0)),
            eq(
                map(add(Bound(1), Bound(0))),
                plus(map(Bound(1)), map(Bound(0))),
            ),
        ),
    )));
    let invert = all(imp(
        small(Bound(0)),
        eq(map(neg(Bound(0))), minus(map(Bound(0)))),
    ));
    let cancel = all(imp(
        large(Bound(0)),
        eq(plus(Bound(0), minus(Bound(0))), Global(8)),
    ));
    let mut base = defined();
    for fact in [
        small(Global(3)),
        large(Global(6)),
        eq(map(Global(3)), Global(6)),
        input(Global(4), Global(6)),
        relation,
        eq(Global(5), add(Global(3), neg(Global(4)))),
    ] {
        base = given(&base, fact);
    }
    let full = given(&base, app(19, Global(10)));
    let goal = and(
        and(small(Global(4)), small(Global(5))),
        eq(map(Global(5)), Global(8)),
    );
    let laws = [
        ("fields", law),
        ("inverse", invert),
        ("add type", add_type),
        ("map", preserve),
        ("cancel", cancel),
        ("neg type", neg_type),
    ];
    assert!(check(&full, &laws, &goal, 2048));
    assert!(!check(&base, &laws, &goal, 2048));
    assert!(!check(&full, &laws[..5], &goal, 2048));
    assert!(!check(&full, &laws[1..], &goal, 2048));
    assert!(!check(&full, &laws, &goal, 2));
}

#[test]
fn function_agreement_checks_both_operand_orders_and_typed_extensionality() {
    let arg = |x| member(x, Global(1));
    let point = |x| member(x, Global(2));
    let op = |x, y| bin(20, x, y);
    let at = |x, i| bin(21, x, i);
    let mul = |x, y| bin(22, x, y);
    let ty = |x, d, c| member(x, bin(23, d, c));
    let and = T::and;
    let imp = T::imp;
    let agree = all(imp(
        member(Bound(0), Bound(4)),
        eq(at(Bound(5), Bound(0)), at(Bound(2), Bound(0))),
    ));
    let typed = imp(
        ty(Bound(4), Bound(3), Bound(2)),
        imp(
            ty(Bound(1), Bound(3), Bound(0)),
            imp(agree, eq(Bound(4), Bound(1))),
        ),
    );
    let ext = all(all(all(all(all(typed)))));
    let definition = all(iff(
        member(Bound(0), Global(3)),
        and(ty(Bound(0), Global(2), Global(8)), app(19, Bound(0))),
    ));
    let product = all(all(imp(
        arg(Bound(1)),
        imp(arg(Bound(0)), arg(op(Bound(1), Bound(0)))),
    )));
    let bridge = all(all(all(imp(
        and(and(arg(Bound(2)), arg(Bound(1))), point(Bound(0))),
        and(
            eq(
                at(op(Bound(2), Bound(1)), Bound(0)),
                mul(at(Bound(2), Bound(0)), at(Bound(1), Bound(0))),
            ),
            eq(at(Global(6), Bound(0)), Global(7)),
        ),
    ))));
    let law = fields(and(eq(Global(1), Global(3)), bridge));
    let value = |i| at(Global(i), Bound(0));
    let law_at = |i, j| eq(mul(value(i), value(j)), Global(7));
    let goal = and(
        and(arg(Global(4)), eq(op(Global(4), Global(5)), Global(6))),
        eq(op(Global(5), Global(4)), Global(6)),
    );
    let mut ctx = defined();
    for fact in [
        arg(Global(4)),
        arg(Global(5)),
        arg(Global(6)),
        app(19, Global(10)),
    ] {
        ctx = given(&ctx, fact);
    }
    let full = given(
        &ctx,
        all(imp(point(Bound(0)), and(law_at(4, 5), law_at(5, 4)))),
    );
    let missing = given(&ctx, all(imp(point(Bound(0)), law_at(4, 5))));
    let laws = [
        ("fields", law),
        ("member", definition),
        ("type", product),
        ("extensionality", ext),
    ];
    assert!(check(&full, &laws, &goal, 2048));
    assert!(!check(&missing, &laws, &goal, 2048));
    assert!(!check(&full, &laws[..3], &goal, 2048));
    assert!(!check(&full, &laws[1..], &goal, 2048));
    assert!(!check(&full, &laws, &goal, 2));
}
