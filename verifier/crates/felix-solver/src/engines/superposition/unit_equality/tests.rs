use super::super::{clausify_problem, enter_refutation_context, reconstruct_refutation, SymTable};
use super::*;
use crate::{ProofReconstructor, SolverBudget};
use felix_core::{
    checked_foundation, CanonicalTerm,
    CoreType::{self, Set},
    GlobalTyping,
};
use felix_kernel::ProofContext;

type Term = CanonicalTerm<u32>;
fn call(id: u32, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(Term::Global(id), Term::app)
}
fn f(a: Term) -> Term {
    call(100, [a])
}
fn pair(x: Term, y: Term) -> Term {
    call(200, [x, y])
}
fn eq(x: Term, y: Term) -> Term {
    Term::eq_term(Set, x, y)
}
fn rule(l: Term, r: Term) -> Term {
    Term::forall(Set, eq(l, r))
}

fn budget(work: usize, clauses: usize) -> BudgetTracker {
    BudgetTracker::new_tier2(SolverBudget {
        max_work: work,
        max_clauses: clauses,
        ..SolverBudget::default()
    })
}

struct Fixture {
    ctx: ProofContext<u32>,
    goal: Term,
    refutation: ProofContext<u32>,
    wrappers: Vec<super::super::OuterWrapper<u32>>,
    table: SymTable<u32>,
    inputs: Vec<RawInputClause>,
}

impl Fixture {
    fn new(hypotheses: &[Term], goal: Term) -> Self {
        let mut ctx = ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(|id: &u32| {
                Some(match id {
                    100..=199 => CoreType::arrow(Set, Set),
                    200..=299 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
                    _ => Set,
                })
            }),
        );
        for term in hypotheses {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(term).unwrap());
        }
        let (refutation, wrappers) =
            enter_refutation_context(&ctx, &ctx.scoped_term(&goal).unwrap()).unwrap();
        let mut table = SymTable::new();
        let (inputs, complete) =
            clausify_problem(&refutation, &[], &mut table, &mut budget(16384, 2048)).unwrap();
        assert!(complete && !inputs.is_empty());
        Self {
            ctx,
            goal,
            refutation,
            wrappers,
            table,
            inputs,
        }
    }

    fn replay(&self) -> (usize, usize) {
        let mut b = budget(16384, 2048);
        let start = b.remaining_work();
        let outcome = probe(&self.inputs, false, &mut b).unwrap();
        let counts = outcome.counts();
        assert_eq!(counts.0, start - b.remaining_work());
        assert!((1..=start / 16).contains(&counts.0));
        let SaturationOutcome::Refuted {
            arena,
            empty_clause,
            ..
        } = outcome
        else {
            panic!("probe missed {counts:?}")
        };
        let mut rec = ProofReconstructor::new(&self.ctx, &[], 0, 8192);
        let proof = reconstruct_refutation(
            empty_clause,
            &arena,
            &self.refutation,
            &self.wrappers,
            &self.table,
            &mut rec,
            &mut b,
        )
        .unwrap();
        let statement = felix_kernel::replay_derivation(
            self.ctx.foundation(),
            self.ctx.global_typing(),
            &[],
            self.ctx.types(),
            self.ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(statement.term(), &self.goal);
        counts
    }
}

#[test]
fn repeated_variable_and_congruence_under_a_context_replay() {
    let (a, b, c) = (Term::Global(1), Term::Global(2), Term::Global(3));
    let diagonal = rule(pair(Term::Bound(0), Term::Bound(0)), c.clone());
    let same = eq(a.clone(), b.clone());
    let goal = eq(f(pair(a, b)), f(c));
    let ordinary = Fixture::new(&[same.clone(), diagonal.clone()], goal.clone());
    let counts = ordinary.replay();
    assert_eq!(ordinary.replay(), counts);
    Fixture::new(&[diagonal, same], goal).replay();
}

#[test]
fn reverse_erasing_rule_recovers_its_substitution_from_the_destination() {
    let (a, b) = (Term::Global(1), Term::Global(2));
    let erase = rule(f(Term::Bound(0)), a.clone());
    Fixture::new(&[erase], eq(a, f(b))).replay();
}

#[test]
fn substitutions_are_local_to_each_match_and_round() {
    let (a, b, c) = (Term::Global(11), Term::Global(12), Term::Global(13));
    let expand = rule(f(Term::Bound(0)), pair(Term::Bound(0), Term::Bound(0)));
    let collapse = rule(pair(Term::Bound(0), Term::Bound(0)), c.clone());
    let goal = eq(pair(f(a), f(b)), pair(c.clone(), c));
    Fixture::new(&[expand, collapse], goal).replay();
}

#[test]
fn repeated_variables_never_match_unrelated_classes() {
    let (a, b, c) = (Term::Global(21), Term::Global(22), Term::Global(23));
    let diagonal = rule(pair(Term::Bound(0), Term::Bound(0)), c.clone());
    let fixture = Fixture::new(&[diagonal], eq(pair(a, b), c));
    let mut b = budget(2048, 64);
    assert!(matches!(
        probe(&fixture.inputs, false, &mut b),
        Some(SaturationOutcome::Saturated {
            complete: false,
            ..
        })
    ));
    assert!(b.remaining_work() < 2048);
}

#[test]
fn probe_preserves_other_strategies_work_and_releases_unused_credit() {
    let a = Term::Global(31);
    let b = Term::Global(32);
    let expand = rule(Term::Bound(0), f(Term::Bound(0)));
    let fixture = Fixture::new(&[expand], eq(a, b));
    for max_work in [0, 1, 15, 16, 32, 4096, usize::MAX] {
        for max_clauses in [0, 2, 4, 8, 64] {
            let mut budget = budget(max_work, max_clauses);
            let outcome = probe(&fixture.inputs, false, &mut budget);
            let used = max_work - budget.remaining_work();
            assert!(used <= max_work / 16);
            if let Some(outcome) = outcome {
                let (reported, generated) = outcome.counts();
                assert_eq!(reported, used);
                assert!(generated <= max_clauses);
                assert!(matches!(
                    outcome,
                    SaturationOutcome::Saturated {
                        complete: false,
                        ..
                    }
                ));
            } else {
                assert_eq!(used, 0);
            }
        }
    }
}

#[test]
fn mixed_inputs_and_tier_one_are_ineligible_before_the_probe() {
    let a = Term::Global(41);
    let b = Term::Global(42);
    let law = rule(f(Term::Bound(0)), Term::Bound(0));
    for hypotheses in [
        vec![law.clone()],
        vec![law.clone(), eq(a.clone(), b.clone())],
    ] {
        let mut fixture = Fixture::new(&hypotheses, eq(f(a.clone()), b.clone()));
        let eligible = |inputs: &[RawInputClause], tier2| {
            super::super::prune_inputs(inputs, &fixture.table, &[], tier2, false).1
        };
        assert!(eligible(&fixture.inputs, true));
        assert!(!eligible(&fixture.inputs, false));
        let lit = fixture.inputs[0].lits[0].clone();
        fixture.inputs[0].lits.push(lit);
        assert!(!eligible(&fixture.inputs, true));
    }
}

#[test]
fn oversize_instance_rolls_back_only_the_new_concrete_nodes() {
    let mut b = budget(2048, 512);
    let mut meter = Meter {
        tracker: &mut b,
        credit: 0,
        node_limit: 512,
        generated: 0,
    };
    let mut graph = Graph::default();
    let atom = FoTerm::constant(SymId(0));
    let large = (0..MAX_SIZE / 2).fold(atom.clone(), |term, _| FoTerm::app(SymId(1), [term]));
    let id = graph.add(&large, &vec![], &mut meter).unwrap();
    let old = graph.nodes.len();
    let placeholder = FoTerm::Var(VarId(0));
    let bindings = vec![(VarId(0), id)];
    let head = FoTerm::app(SymId(2), [placeholder.clone()]);
    let wide = FoTerm::app(SymId(3), [placeholder.clone(), placeholder]);
    assert!(matches!(
        graph.instantiate(0, &head, &wide, &bindings, &mut meter),
        Err(Miss::Oversize)
    ));
    assert_eq!(old, graph.nodes.len());
    assert!(graph
        .instantiate(1, &head, &atom, &bindings, &mut meter)
        .unwrap());
    assert_eq!(old + 1, graph.nodes.len());
    let view = graph.rebuild(&mut meter).unwrap();
    assert_eq!(view.roots.len(), old);
}

#[test]
fn proof_length_is_bounded_even_when_work_is_available() {
    for n in [MAX_PATH, MAX_PATH + 1] {
        let atom = |i: usize| Term::Global(300 + i as u32);
        let mut hypotheses: Vec<_> = (0..n).map(|i| eq(atom(i), atom(i + 1))).collect();
        hypotheses.push(rule(f(Term::Bound(0)), Term::Bound(0)));
        let fixture = Fixture::new(&hypotheses, eq(atom(0), atom(n)));
        let mut b = budget(65536, 1024);
        let mut meter = Meter {
            tracker: &mut b,
            credit: 0,
            node_limit: 1024,
            generated: 0,
        };
        let result = attempt(&fixture.inputs, false, &mut meter);
        if n == MAX_PATH {
            assert!(result.is_ok());
        } else {
            assert!(matches!(result, Err(Miss::Capacity)));
            assert!(b.remaining_work() > 0);
        }
    }
}

#[test]
fn descending_class_chain_and_shared_arguments_repair_in_linear_work() {
    let mut b = budget(2048, 512);
    let mut meter = Meter {
        tracker: &mut b,
        credit: 0,
        node_limit: 512,
        generated: 0,
    };
    let mut graph = Graph::default();
    let mut atoms = Vec::new();
    let mut pairs = Vec::new();
    for i in 0..64 {
        let atom = FoTerm::constant(SymId(i));
        let shared = FoTerm::app(SymId(64), [atom.clone(), atom.clone()]);
        let wrapped = FoTerm::app(SymId(65), [shared]);
        atoms.push(graph.add(&atom, &vec![], &mut meter).unwrap());
        pairs.push(graph.add(&wrapped, &vec![], &mut meter).unwrap());
    }
    for i in (1..atoms.len()).rev() {
        graph
            .merge(atoms[i - 1], atoms[i], Reason::input(i), &mut meter)
            .unwrap();
    }
    let classes = graph.rebuild(&mut meter).unwrap();
    assert_eq!(classes.roots.len(), 3);
    assert!(graph
        .connected(pairs[0], *pairs.last().unwrap(), &mut meter)
        .unwrap());

    // The fixed-point scan charges one compression and one signature
    // visit per node plus each argument position, without any chain walks.
    let mut b = budget(2048, 512);
    let mut scan = Meter {
        tracker: &mut b,
        credit: 0,
        node_limit: 512,
        generated: 0,
    };
    graph.rebuild(&mut scan).unwrap();
    let mut expected = budget(2048, 512);
    let mut credit = 0;
    assert!(expected.prepay(2 * graph.nodes.len() + 3 * atoms.len(), &mut credit));
    assert_eq!(scan.tracker.remaining_work(), expected.remaining_work());
    assert_eq!(scan.credit, credit);
}

mod distributive {
    use super::*;

    fn mul(x: Term, y: Term) -> Term {
        call(201, [x, y])
    }

    fn laws() -> Vec<Term> {
        let zero = Term::Global(50);
        let (x, y, z) = (Term::Bound(0), Term::Bound(1), Term::Bound(2));
        let two = |l, r| Term::forall(Set, rule(l, r));
        let three = |l, r| Term::forall(Set, two(l, r));
        let mut axioms = vec![
            rule(pair(zero.clone(), x.clone()), x.clone()),
            rule(pair(x.clone(), f(x.clone())), zero),
            three(
                pair(mul(x.clone(), z.clone()), mul(y.clone(), z.clone())),
                mul(pair(x.clone(), y.clone()), z.clone()),
            ),
        ];
        for op in [pair, mul] {
            axioms.push(two(op(x.clone(), y.clone()), op(y.clone(), x.clone())));
            axioms.push(three(
                op(x.clone(), op(y.clone(), z.clone())),
                op(op(x.clone(), y.clone()), z.clone()),
            ));
        }
        axioms
    }

    #[test]
    fn polynomial_with_cross_terms_and_inverse_replays() {
        let (a, b) = (Term::Global(1), Term::Global(2));
        // (a+b)(a-b) = a*a + -(b*b), with distributivity written backwards.
        let product = mul(pair(a.clone(), b.clone()), pair(a.clone(), f(b.clone())));
        let diff = pair(mul(a.clone(), a), f(mul(b.clone(), b)));
        let fixture = Fixture::new(&laws(), eq(product, diff));
        let counts = fixture.replay();
        assert_eq!(fixture.replay(), counts);
    }

    #[test]
    fn right_distributivity_alone_handles_two_sums() {
        let mut axioms = laws();
        let (x, y, z) = (Term::Bound(0), Term::Bound(1), Term::Bound(2));
        axioms[2] = Term::forall(
            Set,
            Term::forall(
                Set,
                rule(
                    mul(z.clone(), pair(x.clone(), y.clone())),
                    pair(mul(z.clone(), x), mul(z, y)),
                ),
            ),
        );
        let (a, b) = (Term::Global(3), Term::Global(4));
        let product = mul(pair(a.clone(), b.clone()), pair(a.clone(), f(b.clone())));
        let diff = pair(mul(a.clone(), a), f(mul(b.clone(), b)));
        Fixture::new(&axioms, eq(product, diff)).replay();
    }

    #[test]
    fn inverse_product_and_double_inverse_replay() {
        let (a, b) = (Term::Global(1), Term::Global(2));
        let goal = eq(mul(f(a.clone()), f(b.clone())), mul(b, a));
        Fixture::new(&laws(), goal).replay();
    }

    #[test]
    fn no_distributive_or_inverse_axiom_is_invented() {
        let (a, b) = (Term::Global(1), Term::Global(2));
        let goal = eq(mul(f(a.clone()), f(b.clone())), mul(b, a));
        for missing in [1, 2] {
            let mut axioms = laws();
            axioms.remove(missing);
            let fixture = Fixture::new(&axioms, goal.clone());
            let mut tracker = budget(16384, 2048);
            assert!(matches!(
                probe(&fixture.inputs, false, &mut tracker),
                Some(SaturationOutcome::Saturated {
                    complete: false,
                    ..
                })
            ));
        }
    }
}
