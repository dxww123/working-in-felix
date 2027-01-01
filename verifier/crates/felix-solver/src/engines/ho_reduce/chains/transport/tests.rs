use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use CoreType::Prop;
use T::{Bound, Global};

type Term = T<u32>;

/// The two bodies use the lambda argument and a free parameter. In the
/// law this parameter is quantified; at the use site it is an ambient
/// binder. Matching must keep the two de Bruijn indices distinct.
struct Example(u32);

impl Example {
    fn context(&self) -> ProofContext<u32> {
        let base = self.0;
        let typing = GlobalTyping::from_lookup(move |id: &u32| {
            Some(match id.checked_sub(base)? {
                0 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
                1..=3 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
                4 => CoreType::arrow(Set, CoreType::arrow(CoreType::arrow(Set, Set), Set)),
                _ => Set,
            })
        });
        ProofContext::root(checked_foundation().unwrap(), typing).extend_binder(Set)
    }

    fn symbol(&self, index: u32) -> Term {
        Global(self.0 + index)
    }

    fn binary(&self, head: u32, a: Term, b: Term) -> Term {
        T::app(T::app(self.symbol(head), a), b)
    }

    fn body(&self, operation: u32) -> Term {
        self.binary(operation, Bound(0), Bound(1))
    }

    fn agreement(&self, domain: Term) -> Term {
        T::forall(
            Set,
            T::imp(
                self.binary(0, Bound(0), domain),
                T::eq_term(Set, self.body(1), self.body(2)),
            ),
        )
    }

    fn restricted(&self, operation: u32, domain: Term) -> Term {
        self.binary(4, domain, T::lam(Set, self.body(operation)))
    }

    fn law(&self, reverse: bool) -> Term {
        let (left, right) = if reverse { (2, 1) } else { (1, 2) };
        let eq = T::eq_term(
            Set,
            self.restricted(left, Bound(1)),
            self.restricted(right, Bound(1)),
        );
        T::forall(Set, T::forall(Set, T::imp(self.agreement(Bound(2)), eq)))
    }

    fn statement(&self, operation: u32, domain: u32, left: bool) -> Term {
        let value = self.restricted(operation, self.symbol(domain));
        let outer = self.binary(3, value, self.symbol(7));
        let wrapped = self.binary(3, self.symbol(8), outer);
        let anchor = self.symbol(9);
        if left {
            T::eq_term(Set, wrapped, anchor)
        } else {
            T::eq_term(Set, anchor, wrapped)
        }
    }

    fn given(&self, domain: u32, left: bool) -> ProofContext<u32> {
        let ctx = self.context();
        let agreement = ctx
            .scoped_term(&self.agreement(self.symbol(domain)))
            .unwrap();
        let known = ctx.scoped_term(&self.statement(1, 5, left)).unwrap();
        ctx.extend_hypothesis(agreement).extend_hypothesis(known)
    }
}

/// Exercise transport alone as well as its entry through the chain
/// scheduler. A failing branch must leave no proof nodes or import slots.
fn check(
    ctx: &ProofContext<u32>,
    goal: &Term,
    rules: &[(&str, Term)],
    cap: usize,
    isolated: bool,
) -> Option<(usize, Vec<usize>)> {
    let facts: Vec<_> = rules
        .iter()
        .map(|(_, t)| felix_core::check_canonical_core(ctx.global_typing(), t).unwrap())
        .collect();
    let premises: Vec<_> = rules
        .iter()
        .zip(&facts)
        .map(|((name, _), fact)| SolverPremise {
            name,
            source: PremiseSource::Imported,
            fact,
        })
        .collect();
    let goal = ctx.scoped_term(goal).unwrap();
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: cap,
        ..SolverBudget::default()
    });
    let mut rec = ProofReconstructor::new(ctx, &premises, 0, 256);
    let result = if isolated {
        let laws = facts
            .iter()
            .enumerate()
            .filter_map(|(i, f)| Law::parse(i, f.term()))
            .collect();
        Chain {
            laws,
            budget: &mut budget,
        }
        .transport(ctx, goal.term(), &mut rec)
    } else {
        let problem = SolverProblem {
            ctx,
            goal: &goal,
            premises: &premises,
            import_base: 0,
            task_mode: SolverTaskMode::Theorem,
        };
        super::super::try_prove(&problem, &mut budget, &mut rec)
    };
    let Some(proof) = result else {
        assert_eq!(rec.proof_nodes(), 0);
        assert!(rec.into_used_premises().is_empty());
        return None;
    };
    let used = rec.into_used_premises();
    let imports = used.iter().map(|&i| facts[i].clone()).collect::<Vec<_>>();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed, goal);
    Some((cap - budget.remaining_work(), used))
}

#[test]
fn transport_replays_either_orientation_through_both_application_positions() {
    for (base, left, reverse) in [(0, false, false), (100, true, true)] {
        let example = Example(base);
        let ctx = example.given(5, left);
        let goal = example.statement(2, 5, left);
        let mut laws = [("noise", T::Truth), ("extensional", example.law(reverse))];
        for expected in [1, 0] {
            for isolated in [true, false] {
                let (_, used) = check(&ctx, &goal, &laws, 256, isolated).unwrap();
                assert_eq!(used, [expected]);
            }
            laws.reverse();
            laws[0].0 = "renamed";
        }
    }
}

#[test]
fn agreement_cannot_change_the_domain_or_replace_the_constructor_law() {
    let example = Example(200);
    let ctx = example.given(5, false);
    let other = example.given(6, false);
    let goal = example.statement(2, 5, false);
    let wrong = example.statement(2, 6, false);
    let rules = [("unused", T::Truth), ("extensional", example.law(false))];
    for isolated in [true, false] {
        assert!(check(&ctx, &goal, &rules[..1], 256, isolated).is_none());
        assert!(check(&ctx, &wrong, &rules, 256, isolated).is_none());
        assert!(check(&other, &goal, &rules, 256, isolated).is_none());
    }
}

#[test]
fn interrupted_transport_keeps_the_reconstructor_clean() {
    let example = Example(300);
    let ctx = example.given(5, true);
    let goal = example.statement(2, 5, true);
    let rules = [("reverse", example.law(true))];
    let (spent, used) = check(&ctx, &goal, &rules, 256, true).unwrap();
    assert_eq!(used, [0]);
    assert!(spent > 1);
    for cap in [0, 1, spent - 1] {
        assert!(check(&ctx, &goal, &rules, cap, true).is_none());
    }
    assert_eq!(check(&ctx, &goal, &rules, spent, true), Some((spent, used)));
}
