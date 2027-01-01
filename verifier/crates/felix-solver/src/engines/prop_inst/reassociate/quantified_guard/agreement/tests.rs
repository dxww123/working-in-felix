use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;

#[test]
fn projected_agreement_needs_both_types_and_the_same_domain() {
    type T = Term<u32>;
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match *id {
            1 | 2 => CoreType::arrow(Set, CoreType::arrow(Set, CoreType::Prop)),
            3 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
            4 | 5 => CoreType::arrow(Set, Set),
            _ => Set,
        })
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    let rel = |id, a, b| T::app(T::app(Global(id), a), b);
    let ty = |f, d| rel(1, f, d);
    let domain = |x, d| rel(2, x, d);
    let observe = |f, x| rel(3, f, x);
    let wrap = |x| T::app(Global(4), x);
    let unit = |x| T::app(Global(5), x);
    let agreement = |f, g, d| {
        T::forall(
            Set,
            T::imp(
                domain(Bound(0), d),
                T::eq_term(Set, observe(f, Bound(0)), observe(g, Bound(0))),
            ),
        )
    };
    let ext = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    ty(Bound(2), Bound(0)),
                    T::imp(
                        ty(Bound(1), Bound(0)),
                        T::imp(
                            agreement(Bound(3), Bound(2), Bound(1)),
                            T::eq_term(Set, Bound(2), Bound(1)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let lift = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(ty(Bound(1), Bound(0)), ty(wrap(Bound(1)), Bound(0))),
        ),
    );
    let base = T::forall(Set, ty(unit(Bound(0)), Bound(0)));
    let run = |point, typed, have_base| {
        let rules = [
            T::Truth,
            lift.clone(),
            ext.clone(),
            if have_base { base.clone() } else { T::Truth },
        ]
        .map(|t| ctx.scoped_term(&t).unwrap().close().unwrap());
        let premises: Vec<_> = rules
            .iter()
            .map(|fact| SolverPremise {
                fact,
                name: "new_symbol",
                source: PremiseSource::Imported,
            })
            .collect();
        let ctx = ctx.extend_binder(Set);
        let h = T::and(T::Truth, ty(Bound(0), Global(typed)));
        let p = agreement(wrap(Bound(1)), unit(Global(91)), Global(point));
        let ctx = ctx
            .extend_hypothesis(ctx.scoped_term(&h).unwrap())
            .extend_hypothesis(ctx.scoped_term(&p).unwrap());
        let goal = ctx
            .scoped_term(&T::eq_term(Set, wrap(Bound(0)), unit(Global(91))))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 1,
        };
        let mut budget = BudgetTracker::new(SolverBudget::default());
        let mut rec = ProofReconstructor::new(&ctx, &premises, 1, 1024);
        let mut work = 0;
        let result = attempt(&problem, &mut budget, &mut rec, &mut work);
        assert_eq!(
            work,
            SolverBudget::default().max_work - budget.remaining_work()
        );
        let Some(pf) = result else {
            assert_eq!(rec.proof_nodes(), 0);
            return false;
        };
        let mut imports = vec![rules[0].clone()];
        for ix in rec.into_used_premises() {
            imports.push(rules[ix].clone());
        }
        let checked = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .unwrap();
        assert_eq!(checked, goal);
        true
    };
    assert!(run(91, 91, true));
    assert!(!run(92, 91, true));
    assert!(!run(91, 93, true));
    assert!(!run(91, 91, false));
}
