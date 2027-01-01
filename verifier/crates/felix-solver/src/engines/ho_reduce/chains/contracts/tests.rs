use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use T::{Bound, Global};

#[test]
fn an_impossible_domain_still_needs_its_law_and_the_opposite_alias() {
    let typing = GlobalTyping::from_lookup(|id: &u32| {
        Some(match id {
            0..=2 => CoreType::arrow(Set, Prop),
            3 => CoreType::arrow(Set, Set),
            4 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
            5 => CoreType::arrow(Set, CoreType::arrow(CoreType::arrow(Set, Set), Set)),
            _ => Set,
        })
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let base = root.extend_binder(Set);
    let atom = |id, x| T::app(Global(id), x);
    let formula = |name, x| T::app(atom(5, name), T::lam(Set, T::app(atom(4, Bound(0)), x)));
    let guard = T::forall(Set, T::imp(atom(0, Bound(0)), atom(1, Bound(0))));
    let rule = T::forall(
        Set,
        T::imp(
            guard,
            T::eq_term(Set, atom(3, Bound(0)), formula(Global(20), Bound(1))),
        ),
    );
    let law = root.scoped_term(&rule).unwrap().close().unwrap();
    let goal = base
        .scoped_term(&T::eq_term(
            Set,
            atom(3, Global(22)),
            formula(Bound(0), Global(22)),
        ))
        .unwrap();
    let run = |alias, domain, cap| {
        let name = base
            .scoped_term(&T::eq_term(Set, Bound(0), Global(alias)))
            .unwrap();
        let ctx = base.extend_hypothesis(name);
        let input = T::forall(Set, T::eq_term(Prop, atom(domain, Bound(0)), Falsum));
        let empty = root.scoped_term(&input).unwrap().close().unwrap();
        let premises = [
            SolverPremise {
                name: "map",
                source: PremiseSource::Imported,
                fact: &law,
            },
            SolverPremise {
                name: "condition",
                source: PremiseSource::Imported,
                fact: &empty,
            },
        ];
        let p = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            import_base: 0,
            task_mode: SolverTaskMode::Theorem,
        };
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 256);
        let mut budget = BudgetTracker::new(SolverBudget {
            max_work: cap,
            ..SolverBudget::default()
        });
        let Some(pf) = super::super::try_prove(&p, &mut budget, &mut rec) else {
            assert_eq!(rec.proof_nodes(), 0);
            assert!(rec.into_used_premises().is_empty());
            return false;
        };
        let slots = rec.into_used_premises();
        assert_eq!(slots.len(), 2);
        let imports = slots
            .iter()
            .map(|&i| premises[i].fact.clone())
            .collect::<Vec<_>>();
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .unwrap();
        assert_eq!(replayed, goal);
        true
    };
    assert!(!run(20, 2, 512));
    assert!(!run(21, 0, 512));
    assert!(!run(20, 0, 1));
    assert!(run(20, 0, 512));
}
