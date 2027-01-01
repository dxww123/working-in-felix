use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{
    checked_foundation,
    CoreType::{Prop, Set},
    GlobalTyping,
};
use felix_kernel::replay_derivation;

type T = CanonicalTerm<u32>;

fn atom(symbol: u32, argument: T) -> T {
    T::app(T::Global(symbol), argument)
}

fn test(goal: T, hypothesis: T, rule: T, local: bool) -> bool {
    let typing = GlobalTyping::from_lookup(|id| {
        Some(if *id < 100 {
            CoreType::arrow(Set, Prop)
        } else {
            Set
        })
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let rule = root.scoped_term(&rule).unwrap().close().unwrap();
    let padding = root.scoped_term(&T::Truth).unwrap().close().unwrap();
    let root = root.extend_binder(Set);
    let ctx = root.extend_hypothesis(root.scoped_term(&hypothesis).unwrap());
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&T::Truth).unwrap());
    let goal = ctx.scoped_term(&goal).unwrap();
    let premises = [SolverPremise {
        name: "without_a_known_label",
        fact: &rule,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 1,
    };
    let mut rec = ProofReconstructor::new(&ctx, &premises, 1, 512);
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let result = if local {
        super::local(&problem, &mut budget, &mut rec)
    } else {
        crate::engines::prop_inst::definitions::try_prove(&problem, &mut budget, &mut rec, &mut 0)
    };
    let Some(pf) = result else {
        assert_eq!(rec.proof_nodes(), 0);
        return false;
    };
    assert_eq!(rec.into_used_premises(), vec![0]);
    let actual = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[padding, rule],
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(actual, goal);
    true
}

#[test]
fn remaining_conjunct_uses_only_the_proved_projection_and_current_imports() {
    let guard = |x| atom(9, x);
    let result = |x| atom(17, x);
    let property = |x| atom(3, x);
    let law = T::forall(Set, T::imp(guard(T::Bound(0)), result(T::Bound(0))));
    let goal = T::exists(Set, T::and(property(T::Bound(0)), result(T::Bound(0))));
    let source = |x| T::and(guard(x), property(T::Bound(0)));
    assert!(test(goal.clone(), source(T::Bound(0)), law.clone(), true));
    assert!(!test(goal.clone(), source(T::Global(101)), law, true));
    assert!(!test(goal, source(T::Bound(0)), T::Truth, true));
}

#[test]
fn guarded_existentials_keep_their_own_witness_and_ambient_parameter() {
    let prefix = atom(8, T::Bound(0));
    let body = T::exists(
        Set,
        T::and(
            atom(1, T::Bound(0)),
            T::exists(Set, T::and(atom(2, T::Bound(0)), atom(4, T::Bound(2)))),
        ),
    );
    let law = T::forall(
        Set,
        T::eq_term(Prop, prefix.clone(), T::and(T::Truth, body)),
    );
    let goal = |first, ambient| {
        T::exists(
            Set,
            T::exists(
                Set,
                T::and(
                    T::and(atom(2, T::Bound(0)), atom(1, T::Bound(first))),
                    atom(4, T::Bound(ambient)),
                ),
            ),
        )
    };
    assert!(test(goal(1, 2), prefix.clone(), law.clone(), false));
    assert!(!test(goal(0, 2), prefix.clone(), law.clone(), false));
    assert!(!test(goal(1, 1), prefix, law, false));
}
