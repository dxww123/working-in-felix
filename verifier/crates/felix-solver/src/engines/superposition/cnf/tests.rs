use super::lowering::lower_set_term;
use super::*;
use crate::engines::EngineResult;
use crate::{ProofReconstructor, SolverBudget, SolverProblem, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};

type Term = CanonicalTerm<u32>;

thread_local! {
    pub(super) static PORTFOLIO_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static SET_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn unary_context() -> ProofContext<u32> {
    use CoreType::{Prop, Set};
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|id: &u32| match id {
            0 => Some(CoreType::arrow(Set, Set)),
            1 => Some(CoreType::arrow(Set, Prop)),
            _ => None,
        }),
    )
}

fn iterated_function(depth: usize) -> Term {
    (0..depth).fold(Term::Bound(0), |arg, _| Term::app(Term::Global(0), arg))
}

#[test]
fn failed_set_argument_is_not_retried_as_a_template_argument() {
    let ctx = unary_context();
    let depth = 16;
    let term = iterated_function(depth);
    SET_VISITS.set(0);
    assert!(lower_set_term(
        &ctx,
        &term,
        &[None],
        &mut SymTable::new(),
        &mut BTreeMap::new(),
    )
    .is_none());
    assert_eq!(SET_VISITS.get(), depth + 1);
}

#[test]
fn set_quantifier_retry_preserves_conjecture_and_marks_partial_input() {
    use crate::engines::SearchProfile;
    use CoreType::{Prop, Set};
    let root = unary_context().extend_binder(Set);
    let schema = Term::forall(CoreType::arrow(Set, Prop), Term::app(Term::Bound(0), Term::Bound(1)));
    let concrete = Term::app(Term::Global(1), Term::Bound(0));
    let ctx = root.extend_hypothesis(root.scoped_term(&schema).unwrap());
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&concrete).unwrap());
    let mut retry = budget(false, 16_384, 2_048);
    retry.profile = SearchProfile::SetQuantifiers;
    let (clauses, complete) = clausify_problem(&ctx, &[], &mut SymTable::new(), &mut retry).unwrap();
    assert!(!complete);
    assert!(clauses.iter().any(|c| c.meta.is_conjecture));
    assert!(!clauses.iter().any(|c| matches!(c.meta.root_source, InputSource::Hyp(1))));
}

#[test]
fn self_referential_definitions_keep_only_the_regular_clauses() {
    use CoreType::{Prop, Set};
    for tier2 in [false, true] {
        for depth in [8, 16] {
            let equation = Term::eq_term(Set, Term::Bound(0), iterated_function(depth));
            let property = Term::forall(Set, Term::app(Term::Global(1), Term::Bound(0)));
            let definition = Term::forall(Set, Term::eq_term(Prop, equation, property));
            // Keep the quantifier inside the ordinary signed conversion.
            let term = Term::and(Term::Truth, definition);
            let ctx = unary_context();
            let ctx = ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap());
            let mut b = budget(tier2, 64, 512);
            SET_VISITS.set(0);
            let (rows, complete) =
                clausify_problem(&ctx, &[], &mut SymTable::new(), &mut b).unwrap();
            assert!(complete && !rows.is_empty());
            let visits = SET_VISITS.get();
            assert!(
                visits <= 2 * depth + 8,
                "tier2={tier2} depth={depth} visits={visits}"
            );
        }
    }
}

fn context() -> ProofContext<u32> {
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop)),
    )
}

fn budget(tier2: bool, max_work: usize, max_clauses: usize) -> BudgetTracker {
    let limits = SolverBudget {
        max_work,
        max_clauses,
        ..SolverBudget::default()
    };
    if tier2 {
        BudgetTracker::new_tier2(limits)
    } else {
        BudgetTracker::new(limits)
    }
}

fn chain(depth: u32, leaf: impl Fn(u32) -> Term, left: bool) -> Term {
    (0..depth).fold(Term::Global(depth), |inner, i| {
        let (a, b) = if left {
            (inner, leaf(i))
        } else {
            (leaf(i), inner)
        };
        Term::Eq(CoreType::Prop, a.into(), b.into())
    })
}

#[test]
fn both_polarities_are_counted_once_per_dag_node() {
    let mut dag = Arc::new(Term::Global(1));
    for _ in 0..255 {
        dag = Arc::new(Term::Eq(CoreType::Prop, dag.clone(), dag));
    }
    // 256 distinct nodes, far more occurrences than usize can represent.
    let mut b = budget(false, 8, usize::MAX);
    let mut work = Work::new(&mut b);
    let mut analysis = Analysis::new();
    let shape = analysis.inspect(&dag, &mut work).unwrap();
    assert_eq!(shape.size, usize::MAX);
    for positive in [false, true] {
        assert_eq!(shape.count(positive), MAX_CLAUSES_PER_FORMULA + 1);
    }
    assert_eq!(work.charge(1), None);
    assert_eq!(work.check(), Err(IncompleteReason::BudgetExhausted));
}

#[test]
fn polarity_combinations_preserve_the_small_exact_counts() {
    let a = Term::And(Term::Global(0).into(), Term::Global(1).into());
    let b = Term::Or(Term::Global(2).into(), Term::Global(3).into());
    let eq = Term::Eq(CoreType::Prop, a.clone().into(), b.clone().into());
    let mut bgt = budget(false, 128, 512);
    let mut work = Work::new(&mut bgt);
    let mut analysis = Analysis::new();
    for (term, positive, negative) in [
        (Term::And(a.clone().into(), b.clone().into()), 3, 2),
        (Term::Or(a.clone().into(), b.clone().into()), 2, 3),
        (Term::Imp(a.into(), b.into()), 1, 4),
        (eq.clone(), 5, 4),
        (Term::Not(eq.clone().into()), 4, 5),
        (Term::Forall(CoreType::Set, eq.into()), 5, 4),
    ] {
        let shape = analysis.inspect(&term, &mut work).unwrap();
        assert_eq!(shape.count(true), positive);
        assert_eq!(shape.count(false), negative);
    }
}

fn signed_visits(term: &Term, positive: bool, tier2: bool) -> usize {
    let mut b = budget(tier2, 16_384, 2_048);
    let mut work = Work::new(&mut b);
    let mut analysis = Analysis::new();
    analysis.inspect(term, &mut work).unwrap();
    let mut cx = ClausifyCtx {
        work: &mut work,
        analysis: &analysis,
        ref_ctx: &context(),
        sym_table: &mut SymTable::new(),
        type_cache: &mut BTreeMap::new(),
        extra_defs: &mut Vec::new(),
        tseitin_emitted: BTreeMap::new(),
        root_source: InputSource::Hyp(0),
        is_conjecture: false,
        tier2,
        has_prop_quant: false,
        has_non_set_ho: false,
    };
    cx.clausify_signed(term, positive, &mut Vec::new(), &mut 0)
        .expect("bounded Tseitin conversion");
    work.check().unwrap();
    work.signed_visits
}

#[test]
fn signed_iff_visits_are_linear_even_for_one_clause_results() {
    for tier2 in [false, true] {
        for left in [false, true] {
            for depth in [4, 16, 26, 64] {
                for leaf in [
                    Term::Global as fn(u32) -> Term,
                    |_| Term::Truth,
                    |_| Term::Falsum,
                ] {
                    let inner = chain(depth, leaf, left);
                    // This wrapper bypasses the top-level definition shortcut.
                    let formula = Term::And(Term::Truth.into(), inner.into());
                    for positive in [false, true] {
                        let visits = signed_visits(&formula, positive, tier2);
                        assert!(
                            visits <= 8 * depth as usize + 8,
                            "depth={depth}, tier2={tier2}, positive={positive}, visits={visits}"
                        );
                    }
                }
            }
        }
    }
}

fn engine(ctx: &ProofContext<u32>, budget: &mut BudgetTracker) -> EngineResult<u32> {
    let problem = SolverProblem {
        ctx,
        goal: &ctx.scoped_term(&Term::Global(500)).unwrap(),
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut rec = ProofReconstructor::new(ctx, &[], 0, 4096);
    super::super::run(&problem, budget, &mut rec)
}

#[test]
fn zero_or_tiny_budget_aborts_before_any_partial_proof() {
    for term in [
        chain(26, Term::Global, false),
        Term::And(Term::Truth.into(), chain(26, |_| Term::Truth, false).into()),
    ] {
        let ctx = context();
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap());
        // Contradiction already present when the next formula runs out of work.
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&Term::Falsum).unwrap());
        for tier2 in [false, true] {
            for cap in [0, 1] {
                let mut b = budget(tier2, cap, 2_048);
                assert!(matches!(
                    engine(&ctx, &mut b),
                    EngineResult::Incomplete {
                        reason: IncompleteReason::BudgetExhausted,
                        work_used,
                        clauses_generated: 0,
                    } if work_used == cap
                ));
                assert_eq!(b.remaining_work(), 0);
            }
        }
    }
}

#[test]
fn exact_input_caps_include_theory_definitions_and_reject_partial_output() {
    let ctx = context();
    let term = chain(16, Term::Global, false);
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap());
    let prepare = |b: &mut BudgetTracker| clausify_problem(&ctx, &[], &mut SymTable::new(), b);
    let mut b = budget(false, 512, 512);
    let (clauses, complete) = prepare(&mut b).unwrap();
    let spent = 512 - b.remaining_work();
    assert!(complete && clauses.len() > 16 && spent > 1);
    assert_eq!(
        prepare(&mut budget(false, spent - 1, 512)).unwrap_err(),
        IncompleteReason::BudgetExhausted,
    );
    for cap in [0, clauses.len() - 1] {
        assert_eq!(
            prepare(&mut budget(false, spent, cap)).unwrap_err(),
            IncompleteReason::ClauseLimit,
        );
    }
    let mut exact = budget(false, spent, clauses.len());
    assert_eq!(prepare(&mut exact).unwrap().0.len(), clauses.len());
    assert_eq!(exact.remaining_work(), 0);
}

#[test]
fn extreme_budget_arithmetic_stays_in_range_on_both_portfolios() {
    let ctx = context();
    let h = ctx.scoped_term(&Term::Global(500)).unwrap();
    let ctx = ctx.extend_hypothesis(h);
    for tier2 in [false, true] {
        for cap in [usize::MAX / 2 + 1, usize::MAX] {
            let mut b = budget(tier2, cap, usize::MAX);
            assert!(
                matches!(engine(&ctx,&mut b), EngineResult::Proved{work_used,..} if work_used == cap - b.remaining_work())
            );
        }
    }
}

#[test]
fn nested_definitions_reconstruct_in_both_orders_and_polarities() {
    for tier2 in [false, true] {
        // Each level is equivalent to the original atom. Alternate which
        // side is atomic, with negative occurrences under false equivalences.
        let nested = (0..8).fold(Term::Global(500), |t, i| {
            if i % 2 == 0 {
                Term::Eq(CoreType::Prop, Term::Truth.into(), t.into())
            } else {
                Term::Eq(
                    CoreType::Prop,
                    Term::Not(t.into()).into(),
                    Term::Falsum.into(),
                )
            }
        });
        let hypothesis = Term::And(Term::Truth.into(), nested.into());
        let ctx = context();
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&hypothesis).unwrap());
        let mut b = budget(tier2, 16_384, 2_048);
        let EngineResult::Proved {
            proof, work_used, ..
        } = engine(&ctx, &mut b)
        else {
            panic!("failed to reconstruct chain, tier2={tier2}");
        };
        assert_eq!(work_used, 16_384 - b.remaining_work());
        let statement = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(statement.term(), &Term::Global(500));
    }
}

#[test]
fn shared_template_expansion_is_billed_before_materialization() {
    let mut shared = Arc::new(Term::Global(42));
    for _ in 0..24 {
        shared = Arc::new(Term::And(shared.clone(), shared));
    }
    let mut b = budget(true, 128, 2_048);
    let mut work = Work::new(&mut b);
    let mut analysis = Analysis::new();
    analysis.inspect(&shared, &mut work).unwrap();
    let mut table = SymTable::new();
    let initial_symbols = table.len();
    let mut cx = ClausifyCtx {
        work: &mut work,
        analysis: &analysis,
        ref_ctx: &context(),
        sym_table: &mut table,
        type_cache: &mut BTreeMap::new(),
        extra_defs: &mut Vec::new(),
        tseitin_emitted: BTreeMap::new(),
        root_source: InputSource::Hyp(0),
        is_conjecture: false,
        tier2: true,
        has_prop_quant: false,
        has_non_set_ho: false,
    };
    assert!(cx
        .clausify_or_rename(&shared, true, &mut Vec::new(), &mut 0, false)
        .is_none());
    assert_eq!(table.len(), initial_symbols);
    assert_eq!(work.signed_visits, 0);
    assert_eq!(work.check(), Err(IncompleteReason::BudgetExhausted));
}

#[test]
fn overflow_and_limit_errors_survive_optional_paths() {
    let mut b = budget(false, usize::MAX, usize::MAX);
    let mut work = Work::new(&mut b);
    work.charge(usize::MAX).unwrap();
    assert_eq!(work.append(usize::MAX, 1), None);
    assert_eq!(work.spend(0), Err(IncompleteReason::ClauseLimit));
    assert_eq!(work.retain(0, 0), Err(IncompleteReason::ClauseLimit));
}

#[test]
fn public_retry_with_a_tiny_clause_cap_preserves_the_linear_visit_bound() {
    use crate::{solve, SolveOutcome, SolverConfig};
    for d in [8, 10, 12, 14, 16, 26, 48] {
        let a = Term::Global(200);
        let b = Term::Global(201);
        let hypotheses = [
            Term::and(Term::Truth, chain(d, |_| Term::Truth, false)),
            Term::or(a.clone(), b.clone()),
            Term::or(Term::not(a), Term::not(b)),
        ];
        let ctx = hypotheses.iter().fold(context(), |ctx, h| {
            ctx.extend_hypothesis(ctx.scoped_term(h).unwrap())
        });
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &ctx.scoped_term(&Term::Global(103)).unwrap(),
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        for tier2 in [false, true] {
            let mut cfg = SolverConfig::enabled_default();
            cfg.budget.max_work = 1024;
            cfg.budget.max_clauses = 4;
            cfg.tier2.enabled = tier2;
            PORTFOLIO_VISITS.set(0);
            let SolveOutcome::Incomplete { stats, .. } = solve(&problem, &cfg) else {
                panic!("unrelated goal cannot follow from satisfiable premises")
            };
            let visits = PORTFOLIO_VISITS.get();
            let tiers = 1 + usize::from(tier2);
            assert!(
                (1..=tiers * (32 * d as usize + 128)).contains(&visits),
                "depth={d} tier2={tier2} visits={visits}"
            );
            let cap = 1024 * (1 + usize::from(tier2) * cfg.tier2.work_multiplier);
            assert!((visits.div_ceil(32)..=cap).contains(&stats.work_used));
        }
    }
}

#[test]
fn tier2_predicate_def_trimming_drops_unused_and_one_polarity_defs_soundly() {
    use CoreType::{Prop, Set};
    let s2p = CoreType::arrow(Set, Prop);
    let p2s = CoreType::arrow(Prop, Set);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id: &u32| match id {
            1..=8 => Some(s2p.clone()),
            9 => Some(p2s.clone()),
            10 => Some(Set),
            _ => None,
        }),
    );
    let p_unused = |x: Term| Term::app(Term::Global(1), x);
    let p_pos_only = |x: Term| Term::app(Term::Global(2), x);
    let p_bipolar = |x: Term| Term::app(Term::Global(3), x);
    let p_term_pos = |x: Term| Term::app(Term::Global(4), x);
    let q = |x: Term| Term::app(Term::Global(5), x);
    let r = |x: Term| Term::app(Term::Global(6), x);
    let c = Term::Global(10);

    // Unused def: `∀x. P1(x) <=> (Q(x) & R(x))` -> both directions skipped.
    let def_unused = Term::forall(
        Set,
        Term::eq_term(Prop, p_unused(Term::Bound(0)), Term::and(q(Term::Bound(0)), r(Term::Bound(0)))),
    );
    // Positive-only external usage (`P2(c)` in negated conjecture, never negative):
    // `∀x. P2(x) <=> (Q(x) & R(x))` -> keep `P2(x) => Q(x) & R(x)`, drop `Q(x) & R(x) => P2(x)`.
    let def_pos_only = Term::forall(
        Set,
        Term::eq_term(Prop, p_pos_only(Term::Bound(0)), Term::and(q(Term::Bound(0)), r(Term::Bound(0)))),
    );
    // Bipolar external usage (`P3(c) | ~P3(c)`): both directions kept.
    let def_bipolar = Term::forall(
        Set,
        Term::eq_term(Prop, p_bipolar(Term::Bound(0)), Term::and(q(Term::Bound(0)), r(Term::Bound(0)))),
    );
    // Term-position usage (`f(P4(c)) = c`): must NOT trim either direction!
    let def_term_pos = Term::forall(
        Set,
        Term::eq_term(Prop, p_term_pos(Term::Bound(0)), q(Term::Bound(0))),
    );
    let hyp_term_use = Term::eq_term(Set, Term::app(Term::Global(9), p_term_pos(c.clone())), c.clone());
    // Non-tautological bipolar usage of `P3(c)`: `P3(c) | Q(c)` and `~P3(c) | R(c)`.
    let hyp_bipolar_pos = Term::or(p_bipolar(c.clone()), q(c.clone()));
    let hyp_bipolar_neg = Term::or(Term::not(p_bipolar(c.clone())), r(c.clone()));
    // Negated conjecture (`Hyp(0)` must be extended last): `P2(c) & ~Q(c)`.
    let conj = Term::and(p_pos_only(c.clone()), Term::not(q(c)));

    let ctx = [
        def_unused,
        def_pos_only,
        def_bipolar,
        def_term_pos,
        hyp_term_use,
        hyp_bipolar_pos,
        hyp_bipolar_neg,
        conj,
    ]
        .iter()
        .fold(ctx, |acc, h| acc.extend_hypothesis(acc.scoped_term(h).unwrap()));

    let mut table = SymTable::new();
    let mut b = budget(true, 16_384, 2_048);
    let (clauses, complete) = clausify_problem(&ctx, &[], &mut table, &mut b).unwrap();
    assert!(!complete, "trimming definitions must mark problem incomplete for CSAT");

    let atom_has_head = |atom: &FoAtom, sid: SymId| match atom {
        FoAtom::Pred(s, _) if *s == sid => true,
        FoAtom::Pred(_, args) => matches!(args.as_slice(), [FoTerm::App(s, _)] if *s == sid),
        _ => false,
    };
    // 1. Unused predicate `Global(1)` is absent from the symbol table altogether!
    let find_global = |gid: u32| {
        (0..table.len()).map(|i| SymId(i as u32)).find(|&s| {
            matches!(
                table.kind(s),
                super::super::term::SymKind::Original(Term::Global(g)) if *g == gid
            )
        })
    };
    assert!(find_global(1).is_none(), "unused predicate def should be dropped before CNF");
    // 2. `Global(2)` only kept its forward direction (`¬P2(x) ∨ Q(x)`, `¬P2(x) ∨ R(x)`),
    // so non-conjecture clauses have negative `P2` literals and NO positive `P2` literal!
    let p2_id = find_global(2).expect("P2 present");
    let p2_pos = clauses.iter().any(|cl| {
        !cl.meta.is_conjecture
            && cl.lits.iter().any(|l| l.positive && atom_has_head(&l.atom, p2_id))
    });
    let p2_neg = clauses.iter().any(|cl| {
        !cl.meta.is_conjecture
            && cl.lits.iter().any(|l| !l.positive && atom_has_head(&l.atom, p2_id))
    });
    assert!(!p2_pos && p2_neg, "one-polarity P2 must keep only forward direction (¬P2 ∨ ...)");
    // 3. `Global(3)` (bipolar) and `Global(4)` (term position) kept BOTH directions!
    for gid in [3u32, 4u32] {
        let sid = find_global(gid).expect("kept pred");
        let has_pos = clauses.iter().any(|cl| {
            !cl.meta.is_conjecture
                && cl.lits.iter().any(|l| l.positive && atom_has_head(&l.atom, sid))
        });
        let has_neg = clauses.iter().any(|cl| {
            !cl.meta.is_conjecture
                && cl.lits.iter().any(|l| !l.positive && atom_has_head(&l.atom, sid))
        });
        assert!(has_pos && has_neg, "pred {gid} must retain both directions");
    }
}

#[test]
fn pre_cnf_beta_eta_norm_solves_replays_and_guards_blowup() {
    use crate::{PremiseSource, SolverPremise};
    use CoreType::{Prop, Set};
    let s2s = CoreType::arrow(Set, Set);
    let s2p = CoreType::arrow(Set, Prop);
    let s2s2s = CoreType::arrow(Set, s2s.clone());
    let (s2s_c, s2p_c, s2s2s_c) = (s2s.clone(), s2p.clone(), s2s2s.clone());
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id: &u32| match id {
            1..=3 | 7 => Some(s2p_c.clone()),
            4 | 5 => Some(s2s_c.clone()),
            6 => Some(Set),
            8 => Some(s2s2s_c.clone()),
            _ => None,
        }),
    );

    // 1. Blowup guard: 10-deep duplicating β-redex expands 2^10 leaves; must abort safely.
    let dup_lam = Term::lam(
        Set,
        Term::app(Term::app(Term::Global(8), Term::Bound(0)), Term::Bound(0)),
    );
    let mut blowup = Term::Global(6);
    for _ in 0..10 {
        blowup = Term::app(dup_lam.clone(), blowup);
    }
    let mut b_guard = budget(true, 16_384, 2_048);
    let mut work = Work::new(&mut b_guard);
    assert!(
        super::normalize::beta_eta_norm_if_safe(&blowup, 256, &mut work).is_none(),
        "duplicating β-redex chain exceeding 2x+32 growth bound must be rejected safely"
    );

    // 2. End-to-end β-redex (premise unit, hyp conjunction+disjunction) + η-redex equality.
    let p = |x: Term| Term::app(Term::Global(1), x);
    let q = |x: Term| Term::app(Term::Global(2), x);
    let r = |x: Term| Term::app(Term::Global(3), x);
    let g = |x: Term| Term::app(Term::Global(4), x);
    let h = |x: Term| Term::app(Term::Global(5), x);
    let a = Term::Global(6);
    let s = |x: Term| Term::app(Term::Global(7), x);

    // Premise 0: `(λx:Set. P(x)) a` (direct β unit in a premise!)
    let prem0_term = Term::app(Term::lam(Set, p(Term::Bound(0))), a.clone());
    let prem0_frozen = felix_core::check_canonical_core(ctx.global_typing(), &prem0_term).unwrap();
    let premises = [SolverPremise {
        name: "beta_unit",
        fact: &prem0_frozen,
        source: PremiseSource::Imported,
    }];

    // Hyps: `((λx. Q(x) ∨ R(x)) a) ∧ ((λx. S(x)) a)`, `¬Q(a)`, and `(λx. g(x)) = h` (η-redex!)
    let h_conj_beta = Term::and(
        Term::app(Term::lam(Set, Term::or(q(Term::Bound(0)), r(Term::Bound(0)))), a.clone()),
        Term::app(Term::lam(Set, s(Term::Bound(0))), a.clone()),
    );
    let h_neg_q = Term::not(q(a.clone()));
    let h_eta_eq = Term::eq_term(s2s.clone(), Term::lam(Set, g(Term::Bound(0))), Term::Global(5));
    let ctx = [h_conj_beta, h_neg_q, h_eta_eq]
        .iter()
        .fold(ctx, |acc, t| acc.extend_hypothesis(acc.scoped_term(t).unwrap()));

    let goal_term = Term::and(
        p(a.clone()),
        Term::and(r(a.clone()), Term::and(s(a.clone()), Term::eq_term(Set, g(a.clone()), h(a)))),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();

    // Verify `clausify_problem` wraps normalized inputs in `CnfStep::BetaEtaConvert`.
    let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).unwrap();
    let mut table = SymTable::new();
    let mut b_cnf = budget(true, 16_384, 2_048);
    let (clauses, _) = clausify_problem(&ref_ctx, &premises, &mut table, &mut b_cnf).unwrap();
    fn has_beta_eta_step(step: &CnfStep) -> bool {
        matches!(step, CnfStep::BetaEtaConvert { .. })
            || match step {
                CnfStep::Not(x)
                | CnfStep::AndRefuteLeft(x)
                | CnfStep::AndRefuteRight(x)
                | CnfStep::OrProveLeft(x)
                | CnfStep::OrProveRight(x)
                | CnfStep::ImpProveByRefuteAnt(x)
                | CnfStep::ImpProveByProveConcl(x)
                | CnfStep::ForallRefute { inner: x, .. }
                | CnfStep::ForallRefuteTerm { inner: x, .. }
                | CnfStep::ExistsProve { inner: x, .. }
                | CnfStep::ExistsRefuteSkolem { inner: x, .. }
                | CnfStep::ForallProveSkolem { inner: x, .. }
                | CnfStep::LambdaDefUnpack { inner: x, .. }
                | CnfStep::GeneralSplitRem { parent_step: x, .. } => has_beta_eta_step(x),
                CnfStep::AndProve(a, b)
                | CnfStep::OrRefute(a, b)
                | CnfStep::ImpRefute(a, b)
                | CnfStep::IffRefuteFwd(a, b)
                | CnfStep::IffRefuteBwd(a, b)
                | CnfStep::IffProve { fwd: a, bwd: b } => {
                    has_beta_eta_step(a) || has_beta_eta_step(b)
                }
                CnfStep::Leaf
                | CnfStep::BetaEtaConvert { .. }
                | CnfStep::GeneralSplitComp { .. } => false,
            }
    }
    assert!(
        clauses.iter().any(|c| has_beta_eta_step(&c.meta.step)),
        "pre-CNF βη-normalization must emit CnfStep::BetaEtaConvert"
    );

    // Solve and kernel-replay on both Tier-1 and Tier-2.
    for tier2 in [false, true] {
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = budget(tier2, 32_768, 4_096);
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 16_384);
        let EngineResult::Proved { proof, .. } = super::super::run(&problem, &mut b, &mut rec)
        else {
            panic!("failed to prove βη-normalized problem (tier2={tier2})");
        };
        let imports: Vec<_> = rec
            .used_premises_slice()
            .iter()
            .map(|&ix| premises[ix].fact.clone())
            .collect();
        let stmt = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(stmt.term(), &goal_term);
    }
}

#[test]
fn ho_congruence_drops_unguarded_and_unused_and_quarantines_guarded_with_replay() {
    use crate::{PremiseSource, SolverPremise};
    use CoreType::{Prop, Set};
    let s2s = CoreType::arrow(Set, Set);
    let s2p = CoreType::arrow(Set, Prop);
    let ho_op = CoreType::arrow(s2s.clone(), Set);
    let (s2s_c, s2p_c, ho_op_c) = (s2s.clone(), s2p.clone(), ho_op.clone());
    let root_ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id: &u32| match id {
            1 | 2 => Some(ho_op_c.clone()), // 1 = H (used), 2 = H_unused
            3 | 4 => Some(s2s_c.clone()),   // 3 = f, 4 = g
            5 => Some(s2p_c.clone()),       // 5 = G (guard)
            _ => None,
        }),
    );

    // Premise A: unguarded HO congruence `∀u v : Set→Set. (∀x:Set. u x = v x) ⇒ H u = H v`.
    let unguarded_cong = Term::forall(
        s2s.clone(),
        Term::forall(
            s2s.clone(),
            Term::imp(
                Term::forall(
                    Set,
                    Term::eq_term(
                        Set,
                        Term::app(Term::Bound(2), Term::Bound(0)),
                        Term::app(Term::Bound(1), Term::Bound(0)),
                    ),
                ),
                Term::eq_term(
                    Set,
                    Term::app(Term::Global(1), Term::Bound(1)),
                    Term::app(Term::Global(1), Term::Bound(0)),
                ),
            ),
        ),
    );
    // Premise B: guarded HO congruence for unused head `H_unused`.
    let unused_guarded_cong = Term::forall(
        s2s.clone(),
        Term::forall(
            s2s.clone(),
            Term::imp(
                Term::forall(
                    Set,
                    Term::imp(
                        Term::app(Term::Global(5), Term::Bound(0)),
                        Term::eq_term(
                            Set,
                            Term::app(Term::Bound(2), Term::Bound(0)),
                            Term::app(Term::Bound(1), Term::Bound(0)),
                        ),
                    ),
                ),
                Term::eq_term(
                    Set,
                    Term::app(Term::Global(2), Term::Bound(1)),
                    Term::app(Term::Global(2), Term::Bound(0)),
                ),
            ),
        ),
    );
    // Premise C: guarded HO congruence for active head `H`.
    let used_guarded_cong = Term::forall(
        s2s.clone(),
        Term::forall(
            s2s.clone(),
            Term::imp(
                Term::forall(
                    Set,
                    Term::imp(
                        Term::app(Term::Global(5), Term::Bound(0)),
                        Term::eq_term(
                            Set,
                            Term::app(Term::Bound(2), Term::Bound(0)),
                            Term::app(Term::Bound(1), Term::Bound(0)),
                        ),
                    ),
                ),
                Term::eq_term(
                    Set,
                    Term::app(Term::Global(1), Term::Bound(1)),
                    Term::app(Term::Global(1), Term::Bound(0)),
                ),
            ),
        ),
    );

    let f_unguarded =
        felix_core::check_canonical_core(root_ctx.global_typing(), &unguarded_cong).unwrap();
    let f_unused =
        felix_core::check_canonical_core(root_ctx.global_typing(), &unused_guarded_cong).unwrap();
    let f_used_guarded =
        felix_core::check_canonical_core(root_ctx.global_typing(), &used_guarded_cong).unwrap();

    let goal_term = Term::eq_term(
        Set,
        Term::app(Term::Global(1), Term::Global(3)),
        Term::app(Term::Global(1), Term::Global(4)),
    );

    // Part A: unguarded HO cong + unused guarded HO cong are BOTH dropped pre-CNF,
    // arrow sort stays active (`table.has_ho_app()`), and native extensionality proves & replays!
    {
        let hyp_pw = Term::forall(
            Set,
            Term::eq_term(
                Set,
                Term::app(Term::Global(3), Term::Bound(0)),
                Term::app(Term::Global(4), Term::Bound(0)),
            ),
        );
        let ctx = root_ctx.extend_hypothesis(root_ctx.scoped_term(&hyp_pw).unwrap());
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let prems = [
            SolverPremise {
                name: "unguarded_cong",
                fact: &f_unguarded,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "unused_guarded_cong",
                fact: &f_unused,
                source: PremiseSource::Imported,
            },
        ];
        let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut b_cnf = budget(true, 16_384, 2_048);
        let (clauses, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut b_cnf).unwrap();
        assert!(
            !clauses.iter().any(|c| matches!(
                c.meta.root_source,
                InputSource::Premise(0) | InputSource::Premise(1)
            )),
            "unguarded and unused HO congruence axioms must be dropped pre-CNF"
        );
        let has_unused_sym = (0..table.len()).any(|i| {
            matches!(
                table.kind(SymId(i as u32)),
                super::super::term::SymKind::Original(Term::Global(2))
            )
        });
        assert!(!has_unused_sym, "unused head H_unused must not be interned");
        assert!(
            table.has_ho_app(),
            "dropping unguarded HO congruence must preserve arrow_tys for native extensionality"
        );

        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = budget(true, 32_768, 4_096);
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let EngineResult::Proved { proof, .. } = super::super::run(&problem, &mut b, &mut rec)
        else {
            panic!("native extensionality failed to prove H f = H g after dropping unguarded cong");
        };
        assert!(
            rec.used_premises_slice().is_empty(),
            "proof should use native functional extensionality without the dropped premise"
        );
        let stmt = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(stmt.term(), &goal_term);
    }

    // Part B: guarded HO congruence for active `H` is tagged for quarantine, triggers on demand
    // when `H(f) ≠ H(g)` activates, solves on both Tier-1 and Tier-2, and replays cleanly!
    {
        let hyp_guarded_pw = Term::forall(
            Set,
            Term::imp(
                Term::app(Term::Global(5), Term::Bound(0)),
                Term::eq_term(
                    Set,
                    Term::app(Term::Global(3), Term::Bound(0)),
                    Term::app(Term::Global(4), Term::Bound(0)),
                ),
            ),
        );
        let ctx = root_ctx.extend_hypothesis(root_ctx.scoped_term(&hyp_guarded_pw).unwrap());
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let prems = [SolverPremise {
            name: "used_guarded_cong",
            fact: &f_used_guarded,
            source: PremiseSource::Imported,
        }];
        let (ref_ctx, _) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut b_cnf = budget(true, 16_384, 2_048);
        let _ = clausify_problem(&ref_ctx, &prems, &mut table, &mut b_cnf).unwrap();
        assert!(
            table.is_ho_cong_source(InputSource::Premise(0)),
            "active guarded HO congruence premise must be tagged for on-demand quarantine"
        );

        for tier2 in [false, true] {
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &prems,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut b = budget(tier2, 32_768, 4_096);
            let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
            let EngineResult::Proved { proof, .. } = super::super::run(&problem, &mut b, &mut rec)
            else {
                panic!("quarantined guarded HO congruence failed to trigger & prove (tier2={tier2})");
            };
            let imports: Vec<_> = rec
                .used_premises_slice()
                .iter()
                .map(|&ix| prems[ix].fact.clone())
                .collect();
            let stmt = felix_kernel::replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                proof.derivation(),
            )
            .unwrap();
            assert_eq!(stmt.term(), &goal_term);
        }
    }
}

#[test]
fn dedup_set_template_lifts_14_unique_params_across_repeated_occs_and_replays() {
    use crate::engines::EngineResult;
    use crate::reconstruct::ProofReconstructor;
    use crate::{PremiseSource, SolverPremise, SolverProblem, SolverTaskMode};
    use CoreType::{Prop, Set};

    // A higher-order predicate `H`
    // taking a lambda whose body contains 14 unique Set params with 28 repeated occurrences
    // (`> 12` raw occurrences, `<= 24` unique params) must lower into the SAME deduplicated
    // template `SymId` for both the universally quantified axiom and the ground goal!
    let s2s = CoreType::arrow(Set, Set);
    let s2s2s = CoreType::arrow(Set, s2s.clone());
    let ho_pred_ty = CoreType::arrow(s2s.clone(), Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=14 => Some(Set),           // 14 distinct ground Set constants c_1..c_14
            20 => Some(s2s2s.clone()),     // combine : Set -> Set -> Set
            21 => Some(ho_pred_ty.clone()), // H : (Set -> Set) -> Prop
            _ => None,
        }),
    );
    let combine = |a: Term, b: Term| Term::app(Term::app(Term::Global(20), a), b);
    let mk_body = |args: &[Term], lam_var: Term| {
        // Build `combine(a_0, combine(a_0, combine(a_1, combine(a_1, ... lam_var))))`
        // -> 28 raw occurrences of 14 unique Set parameters!
        let mut acc = lam_var;
        for t in args.iter().rev() {
            acc = combine(t.clone(), combine(t.clone(), acc));
        }
        acc
    };
    let mk_h = |args: &[Term]| {
        Term::app(
            Term::Global(21),
            Term::Lam(Set, Arc::new(mk_body(args, Term::Bound(0)))),
        )
    };

    // Premise: `∀x0..x13:Set. H(λz. body(x0..x13, z))` (under `λz`, `x_i` is `Bound(14 - i)`).
    let prem_args: Vec<Term> = (0..14).map(|i| Term::Bound(14 - i)).collect();
    let mut prem_term = mk_h(&prem_args);
    for _ in 0..14 {
        prem_term = Term::forall(Set, prem_term);
    }
    let prem_fact = felix_core::check_canonical_core(ctx.global_typing(), &prem_term).unwrap();
    let prems = [SolverPremise {
        name: "ho_14_params",
        fact: &prem_fact,
        source: PremiseSource::Imported,
    }];

    // Goal: `H(λz. body(c_1..c_14, z))`
    let goal_args: Vec<Term> = (1..=14u32).map(Term::Global).collect();
    let goal_term = mk_h(&goal_args);
    let goal = ctx.scoped_term(&goal_term).unwrap();

    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = budget(true, 16_384, 2_048);
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
    let EngineResult::Proved { proof, .. } = super::super::run(&problem, &mut b, &mut rec)
    else {
        panic!("deduplicated 14-param (28-occ) SetTemplate must unify & prove cleanly");
    };
    let imports: Vec<_> = rec
        .used_premises_slice()
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    let stmt = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(stmt.term(), &goal_term);
}
