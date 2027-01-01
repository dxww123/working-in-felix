use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Bound, Global, Intrinsic};

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Complete,
    NoCommute,
    NoDomain,
    NoAssociativity,
    WrongBase,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=3 => Some(Set),
        4 | 6 => Some(arrow(Set, arrow(Set, Set))),
        5 => Some(arrow(Set, arrow(arrow(Set, Set), Set))),
        7 | 8 => Some(arrow(Set, Set)),
        9 => Some(arrow(Set, arrow(Set, Prop))),
        10 => Some(arrow(Set, Prop)),
        11 => Some(arrow(Set, arrow(Set, arrow(Set, arrow(Set, Prop))))),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    let app = Term::app;
    let call = |f, x| app(app(Global(4), f), x);
    let graph = |d, f| app(app(Global(5), d), f);
    let fun = |d, c| app(app(Global(6), d), c);
    let pair = |x, y| app(app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y);
    let scale = |m, a, x| call(app(Global(7), m), pair(a, x));
    let mul = |r, x, y| call(app(Global(8), r), pair(x, y));
    let module = |m, r| app(app(Global(9), m), r);
    let comm = |r| app(Global(10), r);
    let hom = |f, m, n, r| app(app(app(app(Global(11), f), m), n), r);
    let mem = |x, d| app(app(Intrinsic(CoreIntrinsicTag::Member), x), d);
    let all = |t| Term::forall(Set, t);
    let fam = |t| Term::forall(arrow(Set, Set), t);
    let imp = Term::imp;
    let and = Term::and;
    let eq = |x, y| Term::eq_term(Set, x, y);
    let closure = all(imp(
        mem(Bound(0), Bound(3)),
        mem(app(Bound(1), Bound(0)), Bound(2)),
    ));
    let typed = all(all(fam(imp(
        closure,
        mem(graph(Bound(2), Bound(0)), fun(Bound(2), Bound(1))),
    ))));
    let eval = all(fam(all(imp(
        mem(Bound(0), Bound(2)),
        eq(
            call(graph(Bound(2), Bound(1)), Bound(0)),
            app(Bound(1), Bound(0)),
        ),
    ))));
    let action = all(all(all(all(imp(
        module(Bound(3), Bound(2)),
        imp(
            mem(Bound(1), Bound(2)),
            imp(
                mem(Bound(0), Bound(3)),
                mem(scale(Bound(3), Bound(1), Bound(0)), Bound(3)),
            ),
        ),
    )))));
    let guards = and(
        and(mem(Bound(2), Bound(3)), mem(Bound(1), Bound(3))),
        mem(Bound(0), Bound(4)),
    );
    let law = eq(
        scale(Bound(4), Bound(2), scale(Bound(4), Bound(1), Bound(0))),
        scale(Bound(4), mul(Bound(3), Bound(2), Bound(1)), Bound(0)),
    );
    let assoc = all(all(imp(
        module(Bound(1), Bound(0)),
        all(all(all(imp(guards, law)))),
    )));
    let swap = eq(
        mul(Bound(2), Bound(1), Bound(0)),
        mul(Bound(2), Bound(0), Bound(1)),
    );
    let commute = all(imp(
        comm(Bound(0)),
        all(imp(
            mem(Bound(0), Bound(1)),
            all(imp(mem(Bound(0), Bound(2)), swap)),
        )),
    ));
    let input = and(mem(Bound(1), Bound(2)), mem(Bound(0), Bound(4)));
    let preserve = eq(
        call(Bound(5), scale(Bound(4), Bound(1), Bound(0))),
        scale(Bound(3), Bound(1), call(Bound(5), Bound(0))),
    );
    let type_of = mem(Bound(3), fun(Bound(2), Bound(1)));
    let fields = and(
        and(module(Bound(2), Bound(0)), type_of),
        all(all(imp(input, preserve))),
    );
    let def = all(all(all(all(Term::eq_term(
        Prop,
        hom(Bound(3), Bound(2), Bound(1), Bound(0)),
        fields,
    )))));
    let mut rules = vec![typed, eval, action, commute, def];
    if case != Case::NoAssociativity {
        rules.push(assoc);
    }
    let checked: Vec<_> = rules
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = checked
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let graph_def = eq(
        Global(3),
        graph(
            Global(0),
            Term::lam(Set, scale(Global(0), Global(2), Bound(0))),
        ),
    );
    let mut hyps = vec![graph_def, module(Global(0), Global(1))];
    if case != Case::NoCommute {
        hyps.push(comm(Global(1)));
    }
    if case != Case::NoDomain {
        hyps.push(mem(Global(2), Global(1)));
    }
    if case == Case::WrongBase {
        hyps[1] = module(Global(0), Global(2));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let goal = ctx
        .scoped_term(&hom(Global(3), Global(0), Global(0), Global(1)))
        .unwrap();
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(relevant(&p));
    let mut b = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut r = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    let result = attempt(&mut b, &mut r, &mut work, |b, r| {
        derive(&ctx, goal.term(), b, r)
    });
    assert_eq!(work, max_work - b.remaining_work());
    assert!(r.rejection().is_none());
    let used = r.into_used_premises();
    let Some(pf) = result else {
        assert!(used.is_empty());
        return false;
    };
    let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(result.term(), goal.term());
    true
}
#[test]
fn scalar_endomorphism_replays() {
    assert!(check(Case::Complete, 768));
}
#[test]
fn scalar_endomorphism_requires_commuting_actions() {
    assert!(!check(Case::NoCommute, 768));
    assert!(!check(Case::NoAssociativity, 768));
}
#[test]
fn domain_and_hidden_ring_are_checked() {
    assert!(!check(Case::NoDomain, 768));
    assert!(!check(Case::WrongBase, 768));
}
#[test]
fn short_attempt_rolls_back() {
    assert!(!check(Case::Complete, 42));
}
