//! The same proof should work under renamed symbols, swapped alternatives
//! and reversed equations. A missing guard or law must prevent admission.
use super::*;
use crate::{PremiseSource, SolverPremise};
use felix_core::{
    checked_foundation, logical_selection_witness,
    CoreType::{self, Prop, Set},
    GlobalTyping,
};
use felix_kernel::replay_derivation;

type T = Term<u32>;

fn exercise(
    reverse: bool,
    complementary: bool,
    both: bool,
    law: bool,
    charged: bool,
    limit: usize,
) -> bool {
    use Term::{Bound, Global, LogicalSelect};
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match *id {
            9 | 10 => Prop,
            23 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
            _ => Set,
        })
    });
    let root = Context::root(checked_foundation().unwrap(), typing);
    let ctx = root.extend_binder(Set);
    let condition = Global(9);
    let other = if complementary {
        condition.clone()
    } else {
        Global(10)
    };
    let positive = T::and(T::eq_term(Set, Global(33), Bound(0)), condition);
    let negative = T::and(T::not(other), T::eq_term(Set, Bound(0), Bound(1)));
    let body = if reverse {
        T::or(negative, positive)
    } else {
        T::or(positive, negative)
    };
    let selection = T::app(LogicalSelect(Set), T::lam(Set, body));
    let property = |item: T| T::app(T::app(Global(23), item.clone()), item);
    let goal = ctx.scoped_term(&property(selection)).unwrap();
    let local = if both {
        ctx.extend_hypothesis(ctx.scoped_term(&property(Bound(0))).unwrap())
    } else {
        ctx
    };
    // Imported facts are closed independently of the binder in the working context.
    let fact = root
        .scoped_term(&property(Global(33)))
        .unwrap()
        .close()
        .unwrap();
    let specification = logical_selection_witness(Set).eliminate_void::<u32>();
    let mut premises = vec![SolverPremise {
        name: "unrelated_identifier",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    if law {
        premises.push(SolverPremise {
            name: "renamed_choice_law",
            fact: &specification,
            source: PremiseSource::Imported,
        });
    }
    let terms = premises
        .iter()
        .map(|p| p.fact.term().clone())
        .collect::<Vec<_>>();
    let rec = Rec::new(&local, &premises, 0, limit);
    let Some((proof, trial)) = try_prove(
        &local,
        &goal,
        &terms,
        &rec,
        &mut crate::engines::BudgetTracker::new(crate::SolverBudget {
            max_work: if charged { 16384 } else { 0 },
            ..Default::default()
        }),
    ) else {
        assert!(
            rec.rejection().is_none(),
            "guarded selection miss must never latch a kernel rejection"
        );
        return false;
    };
    let indices = trial.into_used_premises();
    assert_eq!(indices.len(), 2);
    let imports = indices
        .iter()
        .map(|&i| premises[i].fact.clone())
        .collect::<Vec<_>>();
    let result = replay_derivation(
        local.foundation(),
        local.global_typing(),
        &imports,
        local.types(),
        local.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(result, goal);
    true
}

#[test]
fn both_arms_transport_a_property_at_every_occurrence() {
    for reverse in [true, false] {
        assert!(exercise(reverse, true, true, true, true, 256));
    }
}

#[test]
fn a_nonexhaustive_choice_or_missing_evidence_is_incomplete() {
    assert!(!exercise(false, false, true, true, true, 256));
    assert!(!exercise(false, true, false, true, true, 256));
    assert!(!exercise(false, true, true, false, true, 256));
    assert!(!exercise(false, true, true, true, false, 256));
    assert!(!exercise(false, true, true, true, true, 2));
}

#[test]
fn dependent_guard_under_lambda_never_latches_rejection() {
    use Term::{Bound, Global, LogicalSelect};
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match *id {
            10 => CoreType::arrow(Set, Prop), // dependent guard G(x)
            23 => CoreType::arrow(Set, Prop), // property P(x)
            _ => Set,
        })
    });
    let root = Context::root(checked_foundation().unwrap(), typing);
    let positive = T::and(T::eq_term(Set, Bound(0), Global(33)), T::app(Global(10), Bound(0)));
    let negative = T::and(
        T::not(T::app(Global(10), Bound(0))),
        T::eq_term(Set, Bound(0), Global(34)),
    );
    let selection = T::app(LogicalSelect(Set), T::lam(Set, T::or(positive, negative)));
    let goal = root.scoped_term(&T::app(Global(23), selection)).unwrap();
    let ctx = root
        .extend_hypothesis(root.scoped_term(&T::app(Global(23), Global(33))).unwrap())
        .extend_hypothesis(root.scoped_term(&T::app(Global(23), Global(34))).unwrap());
    let spec = logical_selection_witness(Set).eliminate_void::<u32>();
    let premises = [SolverPremise {
        name: "choice",
        fact: &spec,
        source: PremiseSource::Imported,
    }];
    let terms = [spec.term().clone()];
    let rec = Rec::new(&ctx, &premises, 0, 256);
    assert!(try_prove(
        &ctx,
        &goal,
        &terms,
        &rec,
        &mut crate::engines::BudgetTracker::new(Default::default()),
    )
    .is_none());
    assert!(
        rec.rejection().is_none(),
        "dependent guard under lambda must abstain without latching kernel rejection"
    );
}
