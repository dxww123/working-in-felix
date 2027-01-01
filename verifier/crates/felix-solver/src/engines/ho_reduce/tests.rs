use super::*;
use crate::{PremiseSource, RejectionReason, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;

type T = CanonicalTerm<u32>;

fn shared(mut t: T, depth: usize) -> T {
    for _ in 0..depth {
        let sub = Arc::new(t);
        t = T::And(sub.clone(), sub);
    }
    t
}

fn leaf(mut t: &T, depth: usize) -> &T {
    for _ in 0..depth {
        let T::And(a, b) = t else {
            panic!("missing shared conjunction")
        };
        assert!(Arc::ptr_eq(a, b));
        t = a;
    }
    t
}

fn budget(n: usize) -> BudgetTracker {
    BudgetTracker::new(SolverBudget {
        max_work: n,
        ..Default::default()
    })
}

fn context() -> ProofContext<u32> {
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|id| match *id {
            1 | 2 => Some(CoreType::Prop),
            3 => Some(CoreType::arrow(CoreType::Prop, CoreType::Prop)),
            _ => None,
        }),
    )
}

#[test]
fn shared_unshift_respects_binders_and_never_overflows() {
    let term = shared(T::Bound(1), 30);
    let moved = unshift_canonical(&term, 1, 0).unwrap();
    assert_eq!(leaf(&moved, 30), &T::Bound(0));
    assert!(!has_free_bound(&term, 0));
    assert!(has_free_bound(&term, 1));
    let reduced = triggers::compact_env_vars(&term, 2, 1, 0, &[Some(0), None]).unwrap();
    assert_eq!(leaf(&reduced, 30), &T::Bound(0));
    let root = Arc::new(term);
    let mixed = T::And(root.clone(), Arc::new(T::Forall(CoreType::Prop, root)));
    assert!(unshift_canonical(&mixed, 1, 0).is_none());
    assert!(has_free_bound(&mixed, 0));
    assert!(contains_term(&mixed, &T::Bound(0), 0));
    assert!(unshift_canonical(&T::Bound(usize::MAX), usize::MAX, 1).is_none());
}

#[test]
fn beta_eta_memoizes_shared_nodes_and_prepays_expansion() {
    let identity = T::Lam(CoreType::Prop, Arc::new(T::Bound(0)));
    let input = shared(T::app(identity, T::Global(1)), 26);
    let mut limit = budget(1);
    let normal = beta_norm_checked(&input, &mut limit).unwrap();
    assert_eq!(leaf(&normal, 26), &T::Global(1));
    assert!(!has_beta_redex(&normal));
    assert_eq!(limit.remaining_work(), 0);
    let dup = T::Lam(CoreType::Prop, Arc::new(shared(T::Bound(0), 5)));
    let large = T::app(dup, shared(T::Global(1), 4));
    assert!(beta_norm_checked(&large, &mut budget(1)).is_none());
    assert_eq!(
        beta_norm_checked(&large, &mut budget(80)).unwrap(),
        shared(T::Global(1), 9)
    );
    let eta = T::Lam(CoreType::Prop, Arc::new(T::app(T::Bound(1), T::Bound(0))));
    assert_eq!(beta_norm_checked(&eta, &mut budget(2)), Some(T::Bound(0)));
}

#[test]
fn failed_pattern_matches_never_leak_a_binding_or_expand_a_shared_subtree() {
    let pat = shared(T::Bound(0), 30);
    let value = shared(T::Global(1), 30);
    let mut slots = [None];
    let mut visits = 0;
    let found = triggers::match_metered(&pat, &value, 1, 0, 0, &mut slots, &mut |n| {
        visits += n;
        (visits <= 32).then_some(())
    });
    assert_eq!(found, Some(true));
    assert_eq!(slots, [Some(T::Global(1))]);
    let mut slots = [None];
    let wrong = T::And(Arc::new(T::Global(1)), Arc::new(T::Global(2)));
    assert!(!match_ho_pattern(
        &shared(T::Bound(0), 1),
        &wrong,
        1,
        0,
        0,
        &mut slots
    ));
    assert_eq!(slots, [None]);
    assert!(triggers::match_metered(&pat, &value, 1, 0, 0, &mut slots, &mut |_| None).is_none());
    assert_eq!(slots, [None]);
}

#[test]
fn tiny_allowance_preserves_first_direct_match_and_bounds_the_prepass() {
    let ctx = context();
    let formula = T::app(T::Global(3), shared(T::Global(1), 20));
    let hyp = ctx.scoped_term(&formula).unwrap();
    let local = ctx.extend_hypothesis(hyp);
    for (want, expected) in [(formula, true), (T::Global(2), false)] {
        let goal = local.scoped_term(&want).unwrap();
        let problem = SolverProblem {
            ctx: &local,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(&local, &[], 0, 8);
        let mut tracker = budget(1);
        let result = run(&problem, &mut tracker, &mut rec);
        assert_eq!(tracker.remaining_work(), 0);
        match result {
            EngineResult::Proved {
                proof,
                work_used: 1,
                ..
            } => {
                assert!(expected);
                let replayed = replay_derivation(
                    local.foundation(),
                    local.global_typing(),
                    &[],
                    local.types(),
                    local.hypotheses(),
                    proof.derivation(),
                )
                .unwrap();
                assert_eq!(replayed.term(), goal.term());
            }
            EngineResult::Incomplete {
                work_used: 1,
                reason: IncompleteReason::BudgetExhausted,
                ..
            } => {
                assert!(!expected);
                assert_eq!(rec.proof_nodes(), 0);
            }
            _ => panic!("unexpected HO outcome"),
        }
    }
}

#[test]
fn nested_miss_keeps_work_and_clauses_but_no_imports_and_goal_mismatch_stops_fallback() {
    let ctx = context();
    let goal = ctx.scoped_term(&T::Global(1)).unwrap();
    let fact = goal.clone().close().unwrap();
    let premises = [SolverPremise {
        name: "p",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 12);
    let mut tracker = budget(32);
    let mut clauses = 0;
    let mut tauts = None;
    let mut has_ind = None;
    let mut fo_keep = None;
    let mut search = Search {
        budget: &mut tracker,
        rec: &mut rec,
        clauses: &mut clauses,
        tautology_premises: &mut tauts,
        has_premise_ind_schema: &mut has_ind,
        fo_premise_keep: &mut fo_keep,
        front_already_ran: false,
    };
    let miss = search.leaf(&problem, 8, |_, b, r| {
        assert!(b.consume_work(3));
        r.use_premise(0).unwrap();
        EngineResult::Incomplete {
            reason: IncompleteReason::Saturated,
            work_used: 1,
            clauses_generated: 7,
        }
    });
    assert_eq!(miss.unwrap_err(), IncompleteReason::Saturated);
    assert_eq!(search.remaining(), 29);
    assert_eq!(*search.clauses, 7);
    assert_eq!(search.rec.proof_nodes(), 0);
    assert!(search.rec.clone().into_used_premises().is_empty());
    let wrong = search.leaf(&problem, 8, |p, _, r| EngineResult::Proved {
        proof: r.prove_truth_in(p.ctx).unwrap(),
        work_used: 1,
        clauses_generated: 2,
    });
    let rejected = IncompleteReason::Rejected(RejectionReason::GoalMismatch);
    assert_eq!(wrong.unwrap_err(), rejected);
    assert_eq!(search.remaining(), 28);
    assert_eq!(*search.clauses, 9);
    assert_eq!(search.rec.proof_nodes(), 0);
    assert_eq!(
        search
            .leaf(&problem, 8, crate::engines::direct::run)
            .unwrap_err(),
        rejected
    );
}

#[test]
fn rejection_cannot_be_hidden_by_a_successful_sibling() {
    for why in [RejectionReason::Premise, RejectionReason::Kernel] {
        let ctx = context();
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 12);
        let mut tracker = budget(10);
        let mut clauses = 0;
        let mut tauts = None;
        let mut has_ind = None;
        let mut fo_keep = None;
        let mut search = Search {
            budget: &mut tracker,
            rec: &mut rec,
            clauses: &mut clauses,
            tautology_premises: &mut tauts,
            has_premise_ind_schema: &mut has_ind,
            fo_premise_keep: &mut fo_keep,
            front_already_ran: false,
        };
        let result = search.attempt(8, |s| {
            let valid = s.rec.prove_truth_in(&ctx).unwrap();
            let mut trial = s.rec.clone();
            match why {
                RejectionReason::Premise => {
                    trial.use_premise(0).unwrap_err();
                }
                _ => {
                    trial.use_hypothesis(0).unwrap_err();
                }
            }
            Ok(valid)
        });
        assert_eq!(result.unwrap_err(), IncompleteReason::Rejected(why));
        assert_eq!(search.ready().unwrap_err(), IncompleteReason::Rejected(why));
        assert_eq!(search.rec.proof_nodes(), 0);
    }
}

#[test]
fn rigid_index_keeps_binder_depths_source_and_saturated_prefixes() {
    use occurrences::{Index, Scope};
    // The same application refers to two distinct ambient variables when
    // reached under zero and one Set binders.
    let app = Arc::new(T::app(T::Bound(1), T::Global(3)));
    let scope = T::Forall(CoreType::Set, app.clone());
    let mixed = T::And(app.clone(), Arc::new(scope));
    let skipped = T::Forall(CoreType::Prop, app.clone());
    let more = T::App(app, Arc::new(T::Global(1)));
    let roots = [(10, &mixed), (20, &skipped), (30, &more)];
    let index = Index::build(roots, Scope::Triggers, |_| Some(())).unwrap();
    let tr = T::app(T::Bound(1), T::Bound(0));
    let under = index.hits(&tr, 1, 0);
    assert_eq!(under.len(), 1);
    assert_eq!((under[0].source, under[0].depth), (10, 1));
    assert_eq!(index.hits(&tr, 0, 0).len(), 2);
    assert_eq!(index.hits(&T::Bound(1), 0, 2).len(), 1);
    assert!(index.hits(&T::Bound(1), 0, 0).is_empty());
    let defs = Index::build(roots, Scope::Definitions, |_| Some(())).unwrap();
    assert_eq!(defs.hits(&T::Bound(0), 0, 1).len(), 2);
    assert_eq!(defs.hits(&T::Bound(0), 0, 0).len(), 2);
}

#[test]
fn occurrence_index_charges_once_per_spine_and_scope_and_stops_at_limit() {
    use occurrences::{Index, Scope};
    let mut spine = T::Global(3);
    for _ in 0..512 {
        spine = T::app(spine, T::Global(1));
    }
    let formula = shared(spine, 25);
    let mut count = 0;
    let index = Index::build([(0, &formula)], Scope::Triggers, |n| {
        count += n;
        Some(())
    })
    .unwrap();
    assert!(count <= 1600, "{count} operations for 1,050 nodes");
    for arity in 1..=512 {
        assert_eq!(index.hits(&T::Global(3), 0, arity).len(), 1);
    }
    let mut left = 12usize;
    assert!(Index::build([(0, &formula)], Scope::Definitions, |n| {
        left = left.checked_sub(n)?;
        Some(())
    })
    .is_none());
    assert_eq!(left, 0);
}

#[test]
fn inferred_application_type_matches_scoped_kernel_type() {
    let ctx = context();
    let lam = T::Lam(
        CoreType::Prop,
        Arc::new(T::Lam(CoreType::Set, Arc::new(T::Bound(1)))),
    );
    let app = T::app(lam.clone(), T::Global(1));
    for term in [lam, app, T::app(T::Global(3), T::Global(1))] {
        assert_eq!(
            infer_core_type_fast(&ctx, &term).as_ref(),
            Some(ctx.scoped_term(&term).unwrap().core_type())
        );
    }
    assert_eq!(
        infer_core_type_fast(&ctx, &T::app(T::Global(1), T::Global(2))),
        None
    );
}

#[test]
fn both_failed_halves_of_a_conjunction_leave_the_leaf_portfolio_available() {
    let ctx = context();
    let fact = ctx.scoped_term(&T::Global(1)).unwrap().close().unwrap();
    let premises = [SolverPremise {
        name: "p",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    for (l, r) in [(1, 2), (2, 1)] {
        let term = T::And(Arc::new(T::Global(l)), Arc::new(T::Global(r)));
        let goal = ctx.scoped_term(&term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 128);
        let mut tracker = budget(512);
        let mut clauses = 0;
        let mut tauts = None;
        let mut has_ind = None;
        let mut fo_keep = None;
        let mut search = Search {
            budget: &mut tracker,
            rec: &mut rec,
            clauses: &mut clauses,
            tautology_premises: &mut tauts,
            has_premise_ind_schema: &mut has_ind,
            fo_premise_keep: &mut fo_keep,
            front_already_ran: false,
        };
        let state = Reduction::new(&problem);
        let proof = state
            .try_before_leaf(&problem, Depth::default(), false, &mut search)
            .unwrap();
        assert!(proof.is_none());
        assert!(search.remaining() < 512);
        if l == 2 {
            // When even the first conjunct fails, its share is bounded.
            assert!(search.remaining() > 0);
        }
        assert_eq!(search.rec.proof_nodes(), 0);
        assert!(search.rec.clone().into_used_premises().is_empty());
        assert!(search.rec.rejection().is_none());
    }
}

#[test]
fn first_order_probe_uses_only_the_goal_order_and_bounded_scan_cost() {
    let ctx = context();
    // Higher-order facts in the local context do not turn a first-order
    // conclusion into a higher-order one.
    let predicate = T::app(T::Global(3), T::Global(1));
    let hyp = ctx.scoped_term(&predicate).unwrap();
    let ctx = ctx.extend_hypothesis(hyp);
    for (term, ho) in [
        (shared(T::Global(1), 96), false),
        (shared(predicate, 96), true),
    ] {
        let goal = ctx.scoped_term(&term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(has_ho_features(&problem));
        let mut tracker = budget(256);
        let scan = reserve_scan(&problem, &mut tracker).unwrap();
        assert_eq!(scan.higher_order_goal, ho);
        assert_eq!(scan.work, 256 - tracker.remaining_work());
        assert!(scan.work > 0 && scan.work < 10);
        assert_eq!(scan.first_order_probe(96, true), None);
        assert_eq!(scan.first_order_probe(96, false), (!ho).then_some(48));
        assert_eq!(scan.first_order_probe(65536, false), None);
    }
    let large = Scan {
        higher_order_goal: false,
        work: usize::MAX,
    };
    assert_eq!(large.first_order_probe(1, false), None);
    assert_eq!(
        large.first_order_probe(usize::MAX, false),
        Some(usize::MAX / 2)
    );
}

fn assert_replayed(ctx: &ProofContext<u32>, proof: &BuiltProof<u32>, expected: &T) {
    let checked = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(checked.term(), expected);
}

fn local_problem<'a>(
    ctx: &'a ProofContext<u32>,
    goal: &'a ScopedCheckedCore<u32>,
) -> SolverProblem<'a, u32> {
    SolverProblem {
        ctx,
        goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    }
}

#[test]
fn congruence_under_a_predicate_requires_a_proved_argument_equality() {
    let fun = CoreType::arrow(CoreType::Prop, CoreType::Prop);
    let ctx = context().extend_binder(CoreType::arrow(fun, CoreType::Prop));
    let apply = |body| T::app(T::Bound(0), T::Lam(CoreType::Prop, Arc::new(body)));
    let input = ctx.scoped_term(&apply(T::Bound(0))).unwrap();
    let ctx = ctx.extend_hypothesis(input);
    for (body, expected) in [
        (T::And(Arc::new(T::Truth), Arc::new(T::Bound(0))), true),
        (T::Not(Arc::new(T::Bound(0))), false),
    ] {
        let goal = ctx.scoped_term(&apply(body)).unwrap();
        let problem = local_problem(&ctx, &goal);
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
        let mut tracker = budget(2048);
        let mut clauses = 0;
        let mut tauts = None;
        let mut has_ind = None;
        let mut fo_keep = None;
        let mut search = Search {
            budget: &mut tracker,
            rec: &mut rec,
            clauses: &mut clauses,
            tautology_premises: &mut tauts,
            has_premise_ind_schema: &mut has_ind,
            fo_premise_keep: &mut fo_keep,
            front_already_ran: false,
        };
        let state = Reduction::new(&problem);
        let result = state
            .try_before_leaf(&problem, Depth::default(), false, &mut search)
            .unwrap();
        assert_eq!(result.is_some(), expected);
        if let Some(proof) = result {
            assert_replayed(&ctx, &proof, goal.term());
        } else {
            assert_eq!(search.rec.proof_nodes(), 0);
            assert!(search.rec.rejection().is_none());
        }
    }
}

#[test]
fn equation_witness_projects_a_church_triple_without_capturing_binders() {
    let ctx = context();
    let p = CoreType::Prop;
    let op = (0..3).fold(p.clone(), |ty, _| CoreType::arrow(p.clone(), ty));
    let tuple = CoreType::arrow(op.clone(), p.clone());
    let decode = CoreType::arrow(tuple, p.clone());
    // ∃D. ∀a b c. D(λf. f a b c) = b. Repeating a instead of b
    // loses information, so the second equation cannot provide a decoder.
    for valid in [true, false] {
        let args = [3, if valid { 2 } else { 3 }, 1];
        let app = args
            .into_iter()
            .fold(T::Bound(0), |f, i| T::app(f, T::Bound(i)));
        let arg = T::Lam(op.clone(), Arc::new(app));
        let lhs = T::app(T::Bound(3), arg);
        let equation = T::Eq(p.clone(), Arc::new(lhs), Arc::new(T::Bound(1)));
        let body = (0..3).fold(equation, |t, _| T::Forall(p.clone(), Arc::new(t)));
        let mut candidates = Vec::new();
        synthesize_eq_guided_witnesses(&ctx, &decode, &body, &mut candidates, &mut budget(128));
        assert_eq!(candidates.len(), usize::from(valid));
        if !valid {
            continue;
        }
        let goal = ctx
            .scoped_term(&T::Exists(decode.clone(), Arc::new(body)))
            .unwrap();
        let problem = local_problem(&ctx, &goal);
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
        let EngineResult::Proved { proof, .. } = run(&problem, &mut budget(2048), &mut rec) else {
            panic!("missing triple decoder")
        };
        assert_replayed(&ctx, &proof, goal.term());
    }
}

#[test]
fn predicate_lifts_are_typed_and_preserve_ambient_predicates() {
    for dom in [
        CoreType::Set,
        CoreType::Prop,
        CoreType::arrow(CoreType::Prop, CoreType::Set),
    ] {
        let pred = CoreType::arrow(dom.clone(), CoreType::Prop);
        let endo = CoreType::arrow(dom.clone(), dom.clone());
        let ctx = context()
            .extend_binder(pred.clone())
            .extend_binder(CoreType::Set);
        for closed in [true, false] {
            let target = if closed { CoreType::Prop } else { pred.clone() };
            let close = |body| {
                if closed {
                    T::Forall(dom.clone(), Arc::new(body))
                } else {
                    T::Lam(dom.clone(), Arc::new(body))
                }
            };
            let imp = |a, b| T::Imp(Arc::new(a), Arc::new(b));
            let pred_at = |i| T::app(T::Bound(i), T::Bound(0));
            let order = close(imp(pred_at(2), pred_at(1)));
            let order = T::Lam(
                pred.clone(),
                Arc::new(T::Lam(pred.clone(), Arc::new(order))),
            );
            let preserve = close(imp(pred_at(3), T::app(T::Bound(3), pred_at(1))));
            let preserve = T::Lam(endo.clone(), Arc::new(preserve));
            for (ty, want) in [
                (
                    CoreType::arrow(pred.clone(), CoreType::arrow(pred.clone(), target.clone())),
                    order,
                ),
                (CoreType::arrow(endo.clone(), target), preserve),
            ] {
                let body = Arc::new(T::Truth);
                let goal = ctx
                    .scoped_term(&T::Exists(ty.clone(), body.clone()))
                    .unwrap();
                let problem = local_problem(&ctx, &goal);
                let witnesses =
                    gather(&ctx, &goal, &problem, &ty, &body, &[], &mut budget(128)).unwrap();
                assert!(witnesses.contains(&want));
                assert_eq!(ctx.scoped_term(&want).unwrap().core_type(), &ty);
            }
        }
    }
}

#[test]
fn bare_macro_index_tracks_new_goal_heads_and_excludes_rigid_uses() {
    let fun = CoreType::arrow(CoreType::Prop, CoreType::Prop);
    let mut base = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &u32| Some(CoreType::arrow(CoreType::Prop, CoreType::Prop))),
    );
    for (id, body) in [(7, T::app(T::Global(9), T::Bound(0))), (9, T::Bound(0))] {
        let rhs = T::Lam(CoreType::Prop, Arc::new(body));
        let eq = T::Eq(fun.clone(), Arc::new(T::Global(id)), Arc::new(rhs));
        let statement = base.scoped_term(&eq).unwrap();
        base = base.extend_hypothesis(statement);
    }
    for rigid in [true, false] {
        let ctx = if rigid {
            let body = T::app(T::Global(9), T::Bound(0));
            let fact = base
                .scoped_term(&T::Forall(CoreType::Prop, Arc::new(body)))
                .unwrap();
            base.extend_hypothesis(fact)
        } else {
            base.clone()
        };
        let defs = [7, 9]
            .into_iter()
            .enumerate()
            .map(|(i, id)| EqDef {
                source: FactRef::HypFromBottom(i),
                binder_types: vec![],
                steps: vec![],
                flipped: false,
                head: T::Global(id),
                def_arg_order: vec![],
                lam_arity: 1,
                rhs_has_ho_quantifier: false,
            })
            .collect();
        let mut round = Round {
            embedded_premises: vec![],
            prem_levels: vec![],
            has_sine_filter: false,
            shadowed_premises: BTreeSet::new(),
            defs,
            pure_macro_sources: BTreeSet::new(),
        };
        let goal = ctx.scoped_term(&T::app(T::Global(7), T::Truth)).unwrap();
        let problem = local_problem(&ctx, &goal);
        let mut state = Reduction::new(&problem);
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
        let seed = macro_seed(&round, &base);
        state.unfold_macros(&mut round, seed, &mut budget(256), &mut rec);
        assert_eq!(
            round
                .pure_macro_sources
                .contains(&FactRef::HypFromBottom(1)),
            !rigid
        );
        if rigid {
            assert_eq!(state.work_goal.term(), &T::app(T::Global(9), T::Truth));
        } else {
            assert_eq!(state.work_goal.term(), &T::Truth);
            let leaf = rec.prove_truth_in(&state.work_ctx).unwrap();
            let proof = unwind_wrappers(leaf, state.wrappers, &mut rec).unwrap();
            assert_replayed(&ctx, &proof, goal.term());
        }
    }
}

#[test]
fn absent_macro_premise_prevents_even_a_later_truth_proof() {
    let ctx = context();
    let goal = ctx.scoped_term(&T::app(T::Global(3), T::Truth)).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut state = Reduction::new(&problem);
    // A malformed definition descriptor cannot add the missing premise.
    let mut round = Round {
        embedded_premises: vec![],
        prem_levels: vec![],
        has_sine_filter: false,
        shadowed_premises: BTreeSet::new(),
        pure_macro_sources: BTreeSet::new(),
        defs: vec![EqDef {
            source: FactRef::Premise(0),
            binder_types: vec![],
            steps: vec![],
            flipped: false,
            head: T::Global(3),
            def_arg_order: vec![],
            lam_arity: 1,
            rhs_has_ho_quantifier: false,
        }],
    };
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 256);
    let seed = macro_seed(&round, &ctx);
    state.unfold_macros(&mut round, seed, &mut budget(64), &mut rec);
    assert_eq!(
        rec.rejection(),
        Some(IncompleteReason::Rejected(RejectionReason::Premise))
    );
    assert_eq!(state.work_goal.term(), goal.term());
    assert!(rec.prove_truth_in(&ctx).is_err());
    assert_eq!(rec.proof_nodes(), 0);
}

#[test]
fn impossible_disjunct_preserves_replay_or_rolls_back_the_other_branch() {
    let ctx = context();
    for left in [true, false] {
        for expected in [true, false] {
            let other = Arc::new(if expected { T::Truth } else { T::Global(1) });
            let impossible = Arc::new(T::Falsum);
            let term = if left {
                T::Or(other, impossible)
            } else {
                T::Or(impossible, other)
            };
            let goal = ctx.scoped_term(&term).unwrap();
            let problem = local_problem(&ctx, &goal);
            let mut rec = ProofReconstructor::new(&ctx, &[], 0, 128);
            let mut tracker = budget(256);
            let mut clauses = 0;
            let mut tauts = None;
            let mut has_ind = None;
            let mut fo_keep = None;
            let mut search = Search {
                budget: &mut tracker,
                rec: &mut rec,
                clauses: &mut clauses,
                tautology_premises: &mut tauts,
                has_premise_ind_schema: &mut has_ind,
                fo_premise_keep: &mut fo_keep,
                front_already_ran: false,
            };
            let state = Reduction::new(&problem);
            let result = state
                .try_before_leaf(&problem, Depth::default(), false, &mut search)
                .unwrap();
            assert_eq!(result.is_some(), expected);
            if let Some(pf) = result {
                assert_replayed(&ctx, &pf, &term);
            } else {
                assert_eq!(search.rec.proof_nodes(), 0);
                assert!(search.remaining() >= 128);
                assert!(search.rec.rejection().is_none());
            }
        }
    }
}

fn macro_seed(round: &Round<u32>, ctx: &ProofContext<u32>) -> macros::FactUses {
    let roots = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(i, h)| (hyp_ref(ctx, i), h.term()));
    let index =
        occurrences::Index::build(roots, occurrences::Scope::Definitions, |_| Some(())).unwrap();
    macros::FactUses::capture(round, ctx, &index, &mut budget(32), &mut 0).unwrap()
}

#[test]
fn unchanged_rigid_facts_need_no_second_macro_scan() {
    let ctx = context();
    let fact = T::Forall(
        CoreType::Prop,
        Arc::new(shared(T::app(T::Global(3), T::Bound(0)), 32)),
    );
    let definition = T::Eq(
        CoreType::arrow(CoreType::Prop, CoreType::Prop),
        T::Global(3).into(),
        T::Lam(CoreType::Prop, T::Bound(0).into()).into(),
    );
    let mut round = Round {
        embedded_premises: vec![definition, fact],
        prem_levels: vec![],
        has_sine_filter: false,
        shadowed_premises: BTreeSet::new(),
        pure_macro_sources: BTreeSet::new(),
        defs: vec![EqDef {
            source: FactRef::Premise(0),
            binder_types: vec![],
            steps: vec![],
            flipped: false,
            head: T::Global(3),
            def_arg_order: vec![],
            lam_arity: 1,
            rhs_has_ho_quantifier: false,
        }],
    };
    let roots = round
        .embedded_premises
        .iter()
        .enumerate()
        .map(|(i, t)| (FactRef::Premise(i), t));
    let mut tracker = budget(8);
    let mut credit = 0;
    let index = occurrences::Index::build(roots, occurrences::Scope::Definitions, |n| {
        tracker.prepay(n, &mut credit).then_some(())
    })
    .unwrap();
    let seed = macros::FactUses::capture(&round, &ctx, &index, &mut tracker, &mut credit).unwrap();
    let goal = ctx.scoped_term(&T::app(T::Global(3), T::Truth)).unwrap();
    let mut state = Reduction::new(&local_problem(&ctx, &goal));
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 16);
    let left = tracker.remaining_work();
    assert!(left > 0 && left < 8);
    state.unfold_macros(&mut round, seed, &mut tracker, &mut rec);
    assert_eq!(tracker.remaining_work(), left);
    assert!(round.pure_macro_sources.is_empty());
    assert!(rec.rejection().is_none());
}

#[test]
fn ho_der_eliminates_higher_order_equality_antecedent_and_replays() {
    // Metamath `haustop`-style theorem:
    //   ∀J:($i>$o). ∀X:($i>$i>$i>$o). (∀m n:$i. X m n = u J) => (∀m n:$i. P J => Q J)
    // Goal: ∀J:($i>$o). P J => Q J
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let x_ty = CoreType::arrow(
        CoreType::Set,
        CoreType::arrow(CoreType::Set, cls_ty.clone()),
    );
    let u_ty = CoreType::arrow(cls_ty.clone(), cls_ty.clone());
    let p_ty = CoreType::arrow(cls_ty.clone(), CoreType::Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            10 => Some(u_ty.clone()),
            11 => Some(p_ty.clone()),
            12 => Some(p_ty.clone()),
            _ => None,
        }),
    );
    // Inside ∀J(3). ∀X(2). ∀m(1). ∀n(0): (X m n) = (u J)
    let eq_body = T::Eq(
        cls_ty.clone(),
        T::app(T::app(T::Bound(2), T::Bound(1)), T::Bound(0)).into(),
        T::app(T::Global(10), T::Bound(3)).into(),
    );
    let ant = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(CoreType::Set, Arc::new(eq_body))),
    );
    // Inside ∀J(3). ∀X(2). ∀m(1). ∀n(0): P J => Q J
    let concl = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::app(T::Global(11), T::Bound(3)).into(),
                T::app(T::Global(12), T::Bound(3)).into(),
            )),
        )),
    );
    let ax_term = T::Forall(
        cls_ty.clone(),
        Arc::new(T::Forall(x_ty, Arc::new(T::Imp(ant.into(), concl.into())))),
    );
    let ax_sc = ctx.scoped_term(&ax_term).unwrap();
    let ctx = ctx.extend_hypothesis(ax_sc);
    let goal_term = T::Forall(
        cls_ty,
        Arc::new(T::Imp(
            T::app(T::Global(11), T::Bound(0)).into(),
            T::app(T::Global(12), T::Bound(0)).into(),
        )),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = budget(4096);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1024);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("HO-DER should prove haustop-style goal");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn miller_pattern_matching_extracts_and_matches_lambda_triggers() {
    // `ralbiim`-style trigger: ∀ph:($i>$o). ∀ps:($i>$o). cwral @ (λx. ph @ x) @ (λx. ps @ x)
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let body = T::app(
        T::app(
            T::Global(20),
            T::Lam(CoreType::Set, T::app(T::Bound(2), T::Bound(0)).into()),
        ),
        T::Lam(CoreType::Set, T::app(T::Bound(1), T::Bound(0)).into()),
    );
    let ax_formula = T::Forall(
        cls_ty.clone(),
        Arc::new(T::Forall(cls_ty, Arc::new(body))),
    );
    let ax = try_extract_ho_axiom(FactRef::Premise(0), &ax_formula).unwrap();
    assert!(
        !ax.triggers.is_empty(),
        "collect_prefix_slots must allow locally bound lambda variables"
    );
    // Match against `cwral @ (λx. P x => Q x) @ R` (tests BOTH Miller lambda and η-expanded match).
    let target = T::app(
        T::app(
            T::Global(20),
            T::Lam(
                CoreType::Set,
                T::Imp(
                    T::app(T::Global(21), T::Bound(0)).into(),
                    T::app(T::Global(22), T::Bound(0)).into(),
                )
                .into(),
            ),
        ),
        T::Global(23),
    );
    let full_trig = ax
        .triggers
        .iter()
        .find(|tr| tr.application_spine().1.len() == 2)
        .expect("full 2-arg lambda trigger should be extracted");
    let mut bindings = vec![None; 2];
    assert!(match_ho_pattern(full_trig, &target, 2, 0, 0, &mut bindings));
    assert_eq!(
        bindings[0],
        Some(T::Lam(
            CoreType::Set,
            T::Imp(
                T::app(T::Global(21), T::Bound(0)).into(),
                T::app(T::Global(22), T::Bound(0)).into(),
            )
            .into(),
        ))
    );
    assert_eq!(bindings[1], Some(T::Global(23)));

    // Regression: Miller η-reduction keeps `H @ F @ (λx. F @ x)` consistent against `H @ G @ (λx. G @ x)`.
    let eta_pat = T::app(
        T::app(T::Global(20), T::Bound(0)),
        T::Lam(CoreType::Set, T::app(T::Bound(1), T::Bound(0)).into()),
    );
    let eta_tgt = T::app(
        T::app(T::Global(20), T::Global(23)),
        T::Lam(CoreType::Set, T::app(T::Global(23), T::Bound(0)).into()),
    );
    let mut b2 = vec![None; 1];
    assert!(match_ho_pattern(&eta_pat, &eta_tgt, 1, 0, 0, &mut b2));
    assert_eq!(b2[0], Some(T::Global(23)));

    // 2-argument inside-out Miller η-consistency: `H @ F @ (λx y. F @ x @ y)` vs `H @ G @ (λx y. G @ x @ y)`.
    let eta2_pat = T::app(
        T::app(T::Global(20), T::Bound(0)),
        T::Lam(
            CoreType::Set,
            T::Lam(
                CoreType::Set,
                T::app(T::app(T::Bound(2), T::Bound(1)), T::Bound(0)).into(),
            )
            .into(),
        ),
    );
    let eta2_tgt = T::app(
        T::app(T::Global(20), T::Global(23)),
        T::Lam(
            CoreType::Set,
            T::Lam(
                CoreType::Set,
                T::app(T::app(T::Global(23), T::Bound(1)), T::Bound(0)).into(),
            )
            .into(),
        ),
    );
    let mut b3 = vec![None; 1];
    assert!(match_ho_pattern(&eta2_pat, &eta2_tgt, 1, 0, 0, &mut b3));
    assert_eq!(b3[0], Some(T::Global(23)));

    // Miller `scoped_replace` budget exhaustion returns `None` without mutating `bindings`.
    let mut b4 = vec![None; 2];
    let mut rem = 5usize;
    let res = triggers::match_metered(full_trig, &target, 2, 0, 0, &mut b4, &mut |n| {
        rem = rem.checked_sub(n)?;
        Some(())
    });
    assert_eq!(res, None);
    assert!(b4.iter().all(Option::is_none));
}

#[test]
fn ho_der_handles_vacuous_inner_foralls_p_zero_r_gt_zero() {
    // ∀J:($i>$o). ∀X:($i>$o). (∀m n:$i. X = u J) => (P J => Q J)   (p = 0, r = 2!)
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let u_ty = CoreType::arrow(cls_ty.clone(), cls_ty.clone());
    let p_ty = CoreType::arrow(cls_ty.clone(), CoreType::Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            10 => Some(u_ty.clone()),
            11 => Some(p_ty.clone()),
            12 => Some(p_ty.clone()),
            _ => None,
        }),
    );
    // Inside ∀J(3). ∀X(2). ∀m(1). ∀n(0): X = u J
    let eq_ant = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                cls_ty.clone(),
                T::Bound(2).into(),
                T::app(T::Global(10), T::Bound(3)).into(),
            )),
        )),
    );
    let ax_term = T::Forall(
        cls_ty.clone(),
        Arc::new(T::Forall(
            cls_ty.clone(),
            Arc::new(T::Imp(
                eq_ant.into(),
                T::Imp(
                    T::app(T::Global(11), T::Bound(1)).into(),
                    T::app(T::Global(12), T::Bound(1)).into(),
                )
                .into(),
            )),
        )),
    );
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&ax_term).unwrap());
    let goal_term = T::Forall(
        cls_ty,
        Arc::new(T::Imp(
            T::app(T::Global(11), T::Bound(0)).into(),
            T::app(T::Global(12), T::Bound(0)).into(),
        )),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = budget(4096);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1024);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("HO-DER should handle p=0, r=2 vacuous inner Foralls");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn ho_der_handles_imp_index_gt_zero_flipped_and_unused_inner_binder() {
    // ∀J:($i>$o). ∀X:($i>$i>$o). R J => (∀m:$i. ∀unused:$i. u J = X m) => Q J
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let x_ty = CoreType::arrow(CoreType::Set, cls_ty.clone());
    let u_ty = CoreType::arrow(cls_ty.clone(), cls_ty.clone());
    let p_ty = CoreType::arrow(cls_ty.clone(), CoreType::Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            10 => Some(u_ty.clone()),
            11 => Some(p_ty.clone()),
            12 => Some(p_ty.clone()),
            _ => None,
        }),
    );
    // Inside ∀J(3). ∀X(2). ∀m(1). ∀unused(0): (u J) = (X m) (flipped + unused inner binder!)
    let eq_ant = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                cls_ty.clone(),
                T::app(T::Global(10), T::Bound(3)).into(),
                T::app(T::Bound(2), T::Bound(1)).into(),
            )),
        )),
    );
    // Inside ∀J(1). ∀X(0): R J => (eq_ant => Q J)
    let ax_term = T::Forall(
        cls_ty.clone(),
        Arc::new(T::Forall(
            x_ty,
            Arc::new(T::Imp(
                T::app(T::Global(11), T::Bound(1)).into(),
                T::Imp(eq_ant.into(), T::app(T::Global(12), T::Bound(1)).into()).into(),
            )),
        )),
    );
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&ax_term).unwrap());
    let goal_term = T::Forall(
        cls_ty,
        Arc::new(T::Imp(
            T::app(T::Global(11), T::Bound(0)).into(),
            T::app(T::Global(12), T::Bound(0)).into(),
        )),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = budget(4096);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1024);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("HO-DER should discharge imp_index=1 flipped unused-binder antecedent");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn lambda_body_eq_def_and_propext_biimp_unfolding_replay_cleanly() {
    // Part 1 (`csbnegg` pattern):
    //   ∀A:($i>$o). neg @ A = co @ c0 @ A
    //   Goal: ∀B:($i>$i>$o). sb @ (λx:$i. neg @ (B @ x)) = sb @ (λx:$i. co @ c0 @ (B @ x))
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let cls_fn = CoreType::arrow(CoreType::Set, cls_ty.clone());
    let neg_ty = CoreType::arrow(cls_ty.clone(), cls_ty.clone());
    let co_ty = CoreType::arrow(cls_ty.clone(), CoreType::arrow(cls_ty.clone(), cls_ty.clone()));
    let sb_ty = CoreType::arrow(cls_fn.clone(), cls_ty.clone());
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            10 => Some(neg_ty.clone()),
            11 => Some(co_ty.clone()),
            12 => Some(cls_ty.clone()),
            13 => Some(sb_ty.clone()),
            _ => None,
        }),
    );
    let cls_ty2 = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let cls_fn2 = CoreType::arrow(CoreType::Set, cls_ty2.clone());
    let def_neg = T::Forall(
        cls_ty2.clone(),
        Arc::new(T::Eq(
            cls_ty2.clone(),
            T::app(T::Global(10), T::Bound(0)).into(),
            T::app(T::app(T::Global(11), T::Global(12)), T::Bound(0)).into(),
        )),
    );
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&def_neg).unwrap());
    let goal1_t = T::Forall(
        cls_fn2,
        Arc::new(T::Eq(
            cls_ty2,
            T::app(
                T::Global(13),
                T::Lam(
                    CoreType::Set,
                    T::app(T::Global(10), T::app(T::Bound(1), T::Bound(0))).into(),
                ),
            )
            .into(),
            T::app(
                T::Global(13),
                T::Lam(
                    CoreType::Set,
                    T::app(
                        T::app(T::Global(11), T::Global(12)),
                        T::app(T::Bound(1), T::Bound(0)),
                    )
                    .into(),
                ),
            )
            .into(),
        )),
    );
    let goal1 = ctx.scoped_term(&goal1_t).unwrap();
    let p1 = local_problem(&ctx, &goal1);
    let mut tracker1 = budget(4096);
    let mut rec1 = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof: pf1, .. } = run(&p1, &mut tracker1, &mut rec1) else {
        panic!("unfold_inside_lambdas must prove csbnegg-style lambda-body EqDef goal");
    };
    assert_replayed(&ctx, &pf1, goal1.term());

    // Part 2 (`ralbiim` pattern):
    //   ∀P,Q:($i>$o). ral @ (λx. P@x & Q@x) = (ral @ P & ral @ Q)
    //   Goal: ∀A,B:($i>$o). ral @ (λx. A@x =_Prop B@x) = (ral @ (λx. A@x => B@x) & ral @ (λx. B@x => A@x))
    let p_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ral_ty = CoreType::arrow(p_ty.clone(), CoreType::Prop);
    let ctx2 = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            20 => Some(ral_ty.clone()),
            _ => None,
        }),
    );
    let ax_ral = T::Forall(
        p_ty.clone(),
        Arc::new(T::Forall(
            p_ty.clone(),
            Arc::new(T::Eq(
                CoreType::Prop,
                T::app(
                    T::Global(20),
                    T::Lam(
                        CoreType::Set,
                        T::And(
                            T::app(T::Bound(2), T::Bound(0)).into(),
                            T::app(T::Bound(1), T::Bound(0)).into(),
                        )
                        .into(),
                    ),
                )
                .into(),
                T::And(
                    T::app(
                        T::Global(20),
                        T::Lam(CoreType::Set, T::app(T::Bound(2), T::Bound(0)).into()),
                    )
                    .into(),
                    T::app(
                        T::Global(20),
                        T::Lam(CoreType::Set, T::app(T::Bound(1), T::Bound(0)).into()),
                    )
                    .into(),
                )
                .into(),
            )),
        )),
    );
    let ctx2 = ctx2.extend_hypothesis(ctx2.scoped_term(&ax_ral).unwrap());
    let goal2_t = T::Forall(
        p_ty.clone(),
        Arc::new(T::Forall(
            p_ty,
            Arc::new(T::Eq(
                CoreType::Prop,
                T::app(
                    T::Global(20),
                    T::Lam(
                        CoreType::Set,
                        T::Eq(
                            CoreType::Prop,
                            T::app(T::Bound(2), T::Bound(0)).into(),
                            T::app(T::Bound(1), T::Bound(0)).into(),
                        )
                        .into(),
                    ),
                )
                .into(),
                T::And(
                    T::app(
                        T::Global(20),
                        T::Lam(
                            CoreType::Set,
                            T::Imp(
                                T::app(T::Bound(2), T::Bound(0)).into(),
                                T::app(T::Bound(1), T::Bound(0)).into(),
                            )
                            .into(),
                        ),
                    )
                    .into(),
                    T::app(
                        T::Global(20),
                        T::Lam(
                            CoreType::Set,
                            T::Imp(
                                T::app(T::Bound(1), T::Bound(0)).into(),
                                T::app(T::Bound(2), T::Bound(0)).into(),
                            )
                            .into(),
                        ),
                    )
                    .into(),
                )
                .into(),
            )),
        )),
    );
    let goal2 = ctx2.scoped_term(&goal2_t).unwrap();
    let p2 = local_problem(&ctx2, &goal2);
    let mut tracker2 = budget(4096);
    let mut rec2 = ProofReconstructor::new(&ctx2, &[], 0, 2048);
    let EngineResult::Proved { proof: pf2, .. } = run(&p2, &mut tracker2, &mut rec2) else {
        panic!("PropExt+CongLam must prove ralbiim-style bi-implication lambda goal");
    };
    assert_replayed(&ctx2, &pf2, goal2.term());
}

#[test]
fn k_combinator_lifting_and_multi_way_spine_join_replay_cleanly() {
    // `ustbasel` / `drngcatALTV` pattern:
    //   ∀U:cls. ∀V:($i>$i>cls). ∀X:cls. ∀w v:$i. (el @ X @ (V @ w @ v)) => (p @ U @ X => q @ U @ X)
    //   el @ X_c @ vv, p @ U_c @ X_c  |-  q @ U_c @ X_c
    //   Requires K-combinator lifting `V := λw:$i. λv:$i. vv`!
    let cls_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let v_ty = CoreType::arrow(
        CoreType::Set,
        CoreType::arrow(CoreType::Set, cls_ty.clone()),
    );
    let rel_ty = CoreType::arrow(cls_ty.clone(), CoreType::arrow(cls_ty.clone(), CoreType::Prop));
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            10..=12 => Some(rel_ty.clone()), // 10=el, 11=p, 12=q
            13..=15 => Some(cls_ty.clone()), // 13=vv, 14=U_c, 15=X_c
            _ => None,
        }),
    );
    let cls_ty2 = CoreType::arrow(CoreType::Set, CoreType::Prop);
    // Inside ∀U(4). ∀V(3). ∀X(2). ∀w(1). ∀v(0):
    let body = T::Imp(
        T::app(
            T::app(T::Global(10), T::Bound(2)),
            T::app(T::app(T::Bound(3), T::Bound(1)), T::Bound(0)),
        )
        .into(),
        T::Imp(
            T::app(T::app(T::Global(11), T::Bound(4)), T::Bound(2)).into(),
            T::app(T::app(T::Global(12), T::Bound(4)), T::Bound(2)).into(),
        )
        .into(),
    );
    let ax = T::Forall(
        cls_ty2.clone(),
        Arc::new(T::Forall(
            v_ty,
            Arc::new(T::Forall(
                cls_ty2,
                Arc::new(T::Forall(
                    CoreType::Set,
                    Arc::new(T::Forall(CoreType::Set, Arc::new(body))),
                )),
            )),
        )),
    );
    let h_el = T::app(T::app(T::Global(10), T::Global(15)), T::Global(13));
    let h_p = T::app(T::app(T::Global(11), T::Global(14)), T::Global(15));
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&ax).unwrap())
        .extend_hypothesis(ctx.scoped_term(&h_el).unwrap())
        .extend_hypothesis(ctx.scoped_term(&h_p).unwrap());
    let goal_t = T::app(T::app(T::Global(12), T::Global(14)), T::Global(15));
    let goal = ctx.scoped_term(&goal_t).unwrap();
    let prob = local_problem(&ctx, &goal);
    let mut tracker = budget(4096);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut tracker, &mut rec) else {
        panic!("K-combinator lifting / inner-Forall Miller match must prove ustbasel-style goal");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn spine_formulas_reject_flex_headed_induction_and_join_matches_preserves_all_pairs_and_3way() {
    // Peano induction `∀P:($i>$o). P c0 => (∀n. P n => P (cS n)) => (∀n. P n)`
    // must NOT emit flex-headed `(1, P @ Bound(0))` into `spine_formulas`.
    let p_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let peano = T::Forall(
        p_ty.clone(),
        Arc::new(T::Imp(
            T::app(T::Bound(0), T::Global(1)).into(),
            T::Imp(
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Imp(
                        T::app(T::Bound(1), T::Bound(0)).into(),
                        T::app(T::Bound(1), T::app(T::Global(2), T::Bound(0))).into(),
                    )),
                )
                .into(),
                T::Forall(CoreType::Set, Arc::new(T::app(T::Bound(1), T::Bound(0)))).into(),
            )
            .into(),
        )),
    );
    let ax = try_extract_ho_axiom(FactRef::Premise(0), &peano).unwrap();
    assert!(
        ax.spine_formulas.iter().all(|&(inner_s, _)| inner_s == 0),
        "flex-headed P @ n must never be added as an inner_s > 0 spine formula: {:?}",
        ax.spine_formulas
    );
    assert!(
        !ax.spine_formulas.iter().any(|(_, t)| matches!(
            t,
            T::Forall(_, b) if b.application_spine().0 == &T::Bound(1)
        )),
        "vacuous `(0, ∀n. P @ n)` must never enter spine_formulas: {:?}",
        ax.spine_formulas
    );
    let unrelated_univ = T::Forall(
        CoreType::Set,
        Arc::new(T::Eq(
            CoreType::Set,
            T::app(T::app(T::Global(3), T::Global(1)), T::Bound(0)).into(),
            T::Bound(0).into(),
        )),
    );
    for (inner_s, pat) in &ax.spine_formulas {
        let mut binds = vec![None; ax.prefix_types.len()];
        let matched = triggers::match_metered_with_inner_sets(
            pat,
            &unrelated_univ,
            ax.prefix_types.len(),
            0,
            0,
            *inner_s,
            &mut binds,
            &mut |_| Some(()),
        );
        assert_eq!(
            matched,
            Some(false),
            "Peano spine formula must not vacuously match unrelated ∀x. add(0,x)=x: pat={pat:?}"
        );
    }
    // sibling binders of different types sharing the EXACT same Arc subtrees
    // must never collide via allocator address reuse (`env_id` distinguishes them).
    // `shared_tgt = (g @ b0) ∧ (g @ b0)` does not η-reduce, so under `Forall(Set, ...)` it binds
    // `F := λx:Set. g x ∧ g x` and under `Forall(Prop, ...)` it binds `F := λp:Prop. g p ∧ g p`.
    // If `seen` suffered ABA pointer collision on `Rc::as_ptr`, the second branch would be skipped
    // and matching would falsely succeed!
    let shared_pat: Arc<T> = Arc::new(T::app(T::Bound(1), T::Bound(0)));
    let shared_tgt: Arc<T> = Arc::new(T::And(
        T::app(T::Global(9), T::Bound(0)).into(),
        T::app(T::Global(9), T::Bound(0)).into(),
    ));
    let pat_pair = T::And(
        Arc::new(T::Forall(CoreType::Set, Arc::clone(&shared_pat))),
        Arc::new(T::Forall(CoreType::Prop, Arc::clone(&shared_pat))),
    );
    let tgt_pair = T::And(
        Arc::new(T::Forall(CoreType::Set, Arc::clone(&shared_tgt))),
        Arc::new(T::Forall(CoreType::Prop, Arc::clone(&shared_tgt))),
    );
    let mut env_binds = vec![None; 1];
    assert_eq!(
        triggers::match_metered_with_inner_sets(
            &pat_pair,
            &tgt_pair,
            1,
            0,
            0,
            0,
            &mut env_binds,
            &mut |_| Some(()),
        ),
        Some(false),
        "sibling binders of different types over shared Arc subtrees must not ABA-collide"
    );

    // exact 2-way join (`[a1,_],[a2,_],[_,b1],[_,b2]` -> includes `(a2, b2)`)
    // AND 3-way multi-join with distractors (`[a_bad,_,_],[a_ok,_,_],[_,b_bad,_],[_,b_ok,_],[_,_,c_ok]`).
    let dummy_cands = Candidates {
        #[cfg(feature = "guidance")]
        advised_preds: BTreeMap::new(),
        goal_pred_lams: vec![],
        ground_guarded_pred_lams: vec![],
        gen_ind_lams: vec![],
        neg_pred_lams: vec![],
        exhaustion_lams: vec![],
        goal_rel_lams: vec![],
        by_ty: BTreeMap::new(),
        set_to_prop_ty: p_ty.clone(),
        set_set_prop_ty: CoreType::arrow(CoreType::Set, p_ty.clone()),
        local_formula_count: 0,
        scan_formulas: vec![],
        sorted_prem_ixs: vec![],
    };
    let ax2 = HoAxiom {
        source: FactRef::Premise(0),
        prefix_types: vec![CoreType::Set, CoreType::Set],
        triggers: vec![T::Global(1), T::Global(2)],
        spine_formulas: vec![],
        symm_cong_pair: None,
        has_quantified_antecedent: false,
    };
    let m2 = vec![
        (0, vec![Some(T::Global(10)), None]),
        (0, vec![Some(T::Global(11)), None]),
        (0, vec![None, Some(T::Global(20))]),
        (0, vec![None, Some(T::Global(21))]),
    ];
    let mut insts2 = vec![];
    let mut seen2 = BTreeSet::new();
    let mut b2 = budget(1024);
    instantiate::join_matches(&ax2, &dummy_cands, &m2, 12, &mut insts2, &mut seen2, &mut b2);
    assert!(
        insts2.contains(&(0, vec![T::Global(11), T::Global(21)])),
        "2-way join must produce (a2, b2), got: {insts2:?}"
    );
    assert_eq!(insts2.len(), 4);

    let ax3 = HoAxiom {
        source: FactRef::Premise(0),
        prefix_types: vec![CoreType::Set, CoreType::Set, CoreType::Set],
        triggers: vec![T::Global(1), T::Global(2), T::Global(3)],
        spine_formulas: vec![],
        symm_cong_pair: None,
        has_quantified_antecedent: false,
    };
    let m3 = vec![
        (0, vec![Some(T::Global(10)), None, None]),
        (0, vec![Some(T::Global(11)), None, None]),
        (0, vec![None, Some(T::Global(20)), None]),
        (0, vec![None, Some(T::Global(21)), None]),
        (0, vec![None, None, Some(T::Global(30))]),
    ];
    let mut insts3 = vec![];
    let mut seen3 = BTreeSet::new();
    let mut b3 = budget(1024);
    instantiate::join_matches(&ax3, &dummy_cands, &m3, 12, &mut insts3, &mut seen3, &mut b3);
    assert!(
        insts3.contains(&(0, vec![T::Global(11), T::Global(21), T::Global(30)])),
        "3-way BFS join must find (a_ok, b_ok, c_ok) despite distractors, got: {insts3:?}"
    );
}

#[test]
fn interleaved_imp_forall_ho_instantiation_replays() {
    // Lean4/TH0 curried guarded axiom:
    //   ∀x:$i. g1(x) => ∀F:($i>$i). (∀y:$i. g2(y) => g3(F @ y)) => g3(comb(x, F))
    // combined with `g1(a)`, `∀y:$i. g2(y) => g3(k(y))`, goal `g3(comb(a, λz. k(z)))`.
    let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
    let set_to_prop = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let comb_ty = CoreType::arrow(
        CoreType::Set,
        CoreType::arrow(set_to_set.clone(), CoreType::Set),
    );
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 | 3 => Some(set_to_prop.clone()), // g1, g2, g3
            4 => Some(CoreType::Set),               // a
            5 => Some(set_to_set.clone()),          // k
            6 => Some(comb_ty.clone()),             // comb
            _ => None,
        }),
    );
    // ∀x(2). g1(x) => ∀F(1). (∀y(0). g2(y) => g3(F @ y)) => g3(comb @ x @ F)
    let inner_guard = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            T::app(T::Global(2), T::Bound(0)).into(),
            T::app(T::Global(3), T::app(T::Bound(1), T::Bound(0))).into(),
        )),
    );
    let ax_guard = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            T::app(T::Global(1), T::Bound(0)).into(),
            T::Forall(
                CoreType::arrow(CoreType::Set, CoreType::Set),
                Arc::new(T::Imp(
                    inner_guard.into(),
                    T::app(
                        T::Global(3),
                        T::app(T::app(T::Global(6), T::Bound(1)), T::Bound(0)),
                    )
                    .into(),
                )),
            )
            .into(),
        )),
    );
    let ax_k = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            T::app(T::Global(2), T::Bound(0)).into(),
            T::app(T::Global(3), T::app(T::Global(5), T::Bound(0))).into(),
        )),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&ax_guard).unwrap())
        .extend_hypothesis(ctx.scoped_term(&ax_k).unwrap())
        .extend_hypothesis(ctx.scoped_term(&T::app(T::Global(1), T::Global(4))).unwrap());
    let lam_k = T::Lam(CoreType::Set, Arc::new(T::app(T::Global(5), T::Bound(0))));
    let goal_term = T::app(T::Global(3), T::app(T::app(T::Global(6), T::Global(4)), lam_k));
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = budget(8192);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("interleaved Forall/Imp HO axiom should discharge goal cleanly");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn interleaved_ho_type_mismatch_trigger_never_rejects_and_completes() {
    // untyped syntactic trigger hit in `instantiate_interleaved_ho`
    // (`op @ (F @ q)` matching `op @ (f @ a)` where `F : Prop -> Set` vs `f : Set -> Set`)
    // must gracefully skip via `ReconstructError::CoreCheck` without poisoning
    // `reconstructor.rejected` with `RejectionReason::Kernel`!
    let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
    let prop_to_set = CoreType::arrow(CoreType::Prop, CoreType::Set);
    let set_to_prop = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Prop),        // p
            2 => Some(set_to_prop.clone()),   // op : Set -> Prop
            3 => Some(set_to_set.clone()),    // f : Set -> Set
            4 => Some(CoreType::Set),         // a : Set
            5 => Some(CoreType::Prop),        // goal_p : Prop
            6 => Some(prop_to_set.clone()),   // g : Prop -> Set (for context typing only)
            _ => None,
        }),
    );
    // Interleaved HO axiom: p => ∀F:(Prop -> Set). ∀q:Prop. op @ (F @ q) => goal_p
    let bad_body = T::Imp(
        T::app(T::Global(2), T::app(T::Bound(1), T::Bound(0))).into(),
        T::Global(5).into(),
    );
    // Verify rigid-wrapped flex application `op @ (F @ q)` IS extracted as a trigger,
    // while a rigid-wrapped rigid application `f @ (g @ F) @ a` minimizes to `g @ F`.
    let mut bad_trigs = BTreeSet::new();
    triggers::extract_triggers(
        &bad_body,
        &[CoreType::arrow(CoreType::Prop, CoreType::Set), CoreType::Prop],
        0,
        &mut bad_trigs,
    );
    let expected_flex_trig = T::app(T::Global(2), T::app(T::Bound(1), T::Bound(0)));
    assert!(
        bad_trigs.contains(&expected_flex_trig),
        "rigid-wrapped flex trigger `op @ (F @ q)` must be extracted, got {:?}",
        bad_trigs
    );
    let rigid_nested = T::app(
        T::app(T::Global(2), T::app(T::Global(3), T::Bound(0))),
        T::Global(4),
    );
    let mut rigid_trigs = BTreeSet::new();
    triggers::extract_triggers(
        &rigid_nested,
        &[CoreType::arrow(CoreType::Prop, CoreType::Set)],
        0,
        &mut rigid_trigs,
    );
    assert_eq!(
        rigid_trigs.into_iter().collect::<Vec<_>>(),
        vec![T::app(T::Global(3), T::Bound(0))]
    );

    let bad_ax = T::Imp(
        T::Global(1).into(),
        T::Forall(
            CoreType::arrow(CoreType::Prop, CoreType::Set),
            Arc::new(T::Forall(CoreType::Prop, Arc::new(bad_body))),
        )
        .into(),
    );
    // Syntactic mismatch trigger in context: `op @ (f @ a)` plus direct implication `p => goal_p`.
    let mismatch_fact = T::app(T::Global(2), T::app(T::Global(3), T::Global(4)));
    let direct_imp = T::Imp(T::Global(1).into(), T::Global(5).into());
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&bad_ax).unwrap())
        .extend_hypothesis(ctx.scoped_term(&mismatch_fact).unwrap())
        .extend_hypothesis(ctx.scoped_term(&direct_imp).unwrap())
        .extend_hypothesis(ctx.scoped_term(&T::Global(1)).unwrap());
    let goal = ctx.scoped_term(&T::Global(5)).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = budget(4096);
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("type-mismatched interleaved HO trigger must not reject or abort search");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn vacuous_forall_biconditional_and_weakened_ant_detachment_replay() {
    // Models Metamath `ustbasel.p`:
    //   aelfvex: ∀A B F:($i>$o). cwcel A (ccfv B F) => cwcel B ccvv
    //   aisust:  ∀U:($i>$o) ∀V:($i>$i>$i>$o) ∀X:($i>$o) ∀w v:$i.
    //              cwcel X (V w v) => (cwcel U (ccfv X ccust) <=> (cwss U X & cwcel (ccxp X X) U))
    //   goal:    ∀U X:($i>$o). cwcel U (ccfv X ccust) => cwcel (ccxp X X) U
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2o = CoreType::arrow(CoreType::Set, s2o.clone());
    let s3o = CoreType::arrow(CoreType::Set, s2s2o.clone());
    let rel2 = CoreType::arrow(s2o.clone(), CoreType::arrow(s2o.clone(), CoreType::Prop));
    let bin2 = CoreType::arrow(s2o.clone(), CoreType::arrow(s2o.clone(), s2o.clone()));
    let s2o_t = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(rel2.clone()), // cwcel
            2 => Some(bin2.clone()), // ccfv
            3 => Some(s2o_t.clone()),  // ccust
            4 => Some(bin2.clone()), // ccxp
            5 => Some(rel2.clone()), // cwss
            6 => Some(s2o_t.clone()),  // ccvv
            _ => None,
        }),
    );
    let cwcel = |a, b| T::app(T::app(T::Global(1), a), b);
    let ccfv = |a, b| T::app(T::app(T::Global(2), a), b);
    let ccxp = |a, b| T::app(T::app(T::Global(4), a), b);
    let cwss = |a, b| T::app(T::app(T::Global(5), a), b);
    let aelfvex = T::Forall(
        s2o.clone(),
        Arc::new(T::Forall(
            s2o.clone(),
            Arc::new(T::Forall(
                s2o.clone(),
                Arc::new(T::Imp(
                    cwcel(T::Bound(2), ccfv(T::Bound(1), T::Bound(0))).into(),
                    cwcel(T::Bound(1), T::Global(6)).into(),
                )),
            )),
        )),
    );
    let aisust = T::Forall(
        s2o.clone(), // U = Bound(4)
        Arc::new(T::Forall(
            s3o.clone(), // V = Bound(3)
            Arc::new(T::Forall(
                s2o.clone(), // X = Bound(2)
                Arc::new(T::Forall(
                    CoreType::Set, // w = Bound(1)
                    Arc::new(T::Forall(
                        CoreType::Set, // v = Bound(0)
                        Arc::new(T::Imp(
                            cwcel(T::Bound(2), T::app(T::app(T::Bound(3), T::Bound(1)), T::Bound(0))).into(),
                            T::Eq(
                                CoreType::Prop,
                                cwcel(T::Bound(4), ccfv(T::Bound(2), T::Global(3))).into(),
                                T::And(
                                    cwss(T::Bound(4), T::Bound(2)).into(),
                                    cwcel(ccxp(T::Bound(2), T::Bound(2)), T::Bound(4)).into(),
                                )
                                .into(),
                            )
                            .into(),
                        )),
                    )),
                )),
            )),
        )),
    );
    let goal_term = T::Forall(
        s2o.clone(),
        Arc::new(T::Forall(
            s2o.clone(),
            Arc::new(T::Imp(
                cwcel(T::Bound(1), ccfv(T::Bound(0), T::Global(3))).into(),
                cwcel(ccxp(T::Bound(0), T::Bound(0)), T::Bound(1)).into(),
            )),
        )),
    );
    let f1 = ctx.scoped_term(&aelfvex).unwrap().close().unwrap();
    let f2 = ctx.scoped_term(&aisust).unwrap().close().unwrap();
    let premises = [
        SolverPremise {
            name: "aelfvex",
            fact: &f1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "aisust",
            fact: &f2,
            source: PremiseSource::Imported,
        },
    ];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 2048);
    let res = run(&problem, &mut tracker, &mut rec);
    let EngineResult::Proved { proof, .. } = res else {
        panic!("ustbasel-shaped vacuous-forall + biconditional goal must prove cleanly: {res:?}");
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&ix| premises[ix].fact.clone()).collect();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn diagonal_flex_rigid_inner_set_and_nested_and_detachment_replay() {
    // Models Metamath `_2sb5.p` (`asb5_thm`):
    //   asb5: ∀P:($i>$i>$o). ∀x:$i. (P @ x @ x) => (q1 & (q2 & q3)) => r(P @ a @ b)
    //   local facts: f(x, x) where f(y, z) = r_rel(y, z), plus q1, q2, q3
    //   goal: r(r_rel(a, b))
    // Exercises:
    //   1) `detect_diagonal_flex_rigid` with `inner_s >= 1` (`P @ x @ x` under `∀x:$i`)
    //      extracting `P := λy z. r_rel(y, z)` from `r_rel(t, t)`, and
    //   2) recursive `prove_ant_from_facts` over nested `CanonicalTerm::And(q1, And(q2, q3))`.
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2o = CoreType::arrow(CoreType::Set, s2o.clone());
    let o2o = CoreType::arrow(CoreType::Prop, CoreType::Prop);
    let s2s2o_t = s2s2o.clone();
    let o2o_t = o2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(s2s2o_t.clone()), // rel : $i -> $i -> $o
            2 => Some(o2o_t.clone()),   // wrap : $o -> $o
            3 => Some(CoreType::Set),   // a
            4 => Some(CoreType::Set),   // b
            5 => Some(CoreType::Prop),  // q1
            6 => Some(CoreType::Prop),  // q2
            7 => Some(CoreType::Prop),  // q3
            _ => None,
        }),
    );
    let rel = |x, y| T::app(T::app(T::Global(1), x), y);
    let wrap = |p| T::app(T::Global(2), p);
    // ∀P:($i>$i>$o) [Bound(1)]. ∀x:$i [Bound(0)].
    //   (P @ x @ x) => (q1 & (q2 & q3)) => wrap(P @ a @ b)
    let diag_ax = T::Forall(
        s2s2o.clone(),
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::app(T::app(T::Bound(1), T::Bound(0)), T::Bound(0)).into(),
                T::Imp(
                    T::And(
                        T::Global(5).into(),
                        T::And(T::Global(6).into(), T::Global(7).into()).into(),
                    )
                    .into(),
                    wrap(T::app(T::app(T::Bound(1), T::Global(3)), T::Global(4))).into(),
                )
                .into(),
            )),
        )),
    );
    // ∀x:$i. rel(x, x)
    let diag_fact = T::Forall(CoreType::Set, Arc::new(rel(T::Bound(0), T::Bound(0))));
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&diag_ax).unwrap())
        .extend_hypothesis(ctx.scoped_term(&diag_fact).unwrap())
        .extend_hypothesis(ctx.scoped_term(&T::Global(5)).unwrap())
        .extend_hypothesis(ctx.scoped_term(&T::Global(6)).unwrap())
        .extend_hypothesis(ctx.scoped_term(&T::Global(7)).unwrap());
    let goal = ctx.scoped_term(&wrap(rel(T::Global(3), T::Global(4)))).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let res = run(&problem, &mut tracker, &mut rec);
    let EngineResult::Proved { proof, .. } = res else {
        panic!("inner_s>=1 diagonal flex-rigid + nested And detachment must prove: {res:?}");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn higher_type_goal_predicate_abstraction_replays() {
    // Models TPTP `SEV291^5`-style higher-type induction over `T = ($i -> $i)`:
    //   ind: ∀P:(T -> $o). P(z) => (∀f:T. P(f) => P(s @ f)) => ∀f:T. P(f)
    //   base: ok(z @ c)
    //   step: ∀f:T. ok(f @ c) => ok((s @ f) @ c)
    //   goal: ∀f:T. ok(f @ c)
    // Requires synthesizing `P := λf:T. ok(f @ c)` via `collect_higher_and_hyp_pred_abstractions`.
    let t_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
    let t_to_o = CoreType::arrow(t_ty.clone(), CoreType::Prop);
    let t_to_t = CoreType::arrow(t_ty.clone(), t_ty.clone());
    let s_to_o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let t_ty_c = t_ty.clone();
    let t_to_t_c = t_to_t.clone();
    let s_to_o_c = s_to_o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(t_ty_c.clone()),   // z : $i -> $i
            2 => Some(t_to_t_c.clone()), // s : ($i -> $i) -> ($i -> $i)
            3 => Some(CoreType::Set),    // c : $i
            4 => Some(s_to_o_c.clone()), // ok : $i -> $o
            _ => None,
        }),
    );
    let ok_at_c = |f| T::app(T::Global(4), T::app(f, T::Global(3)));
    let ind = T::Forall(
        t_to_o,
        Arc::new(T::Imp(
            T::app(T::Bound(0), T::Global(1)).into(),
            T::Imp(
                T::Forall(
                    t_ty.clone(),
                    Arc::new(T::Imp(
                        T::app(T::Bound(1), T::Bound(0)).into(),
                        T::app(T::Bound(1), T::app(T::Global(2), T::Bound(0))).into(),
                    )),
                )
                .into(),
                T::Forall(t_ty.clone(), Arc::new(T::app(T::Bound(1), T::Bound(0)))).into(),
            )
            .into(),
        )),
    );
    let base = ok_at_c(T::Global(1));
    let step = T::Forall(
        t_ty.clone(),
        Arc::new(T::Imp(
            ok_at_c(T::Bound(0)).into(),
            ok_at_c(T::app(T::Global(2), T::Bound(0))).into(),
        )),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&ind).unwrap())
        .extend_hypothesis(ctx.scoped_term(&base).unwrap())
        .extend_hypothesis(ctx.scoped_term(&step).unwrap());
    let goal = ctx
        .scoped_term(&T::Forall(t_ty, Arc::new(ok_at_c(T::Bound(0)))))
        .unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let res = run(&problem, &mut tracker, &mut rec);
    let EngineResult::Proved { proof, .. } = res else {
        panic!("higher-type T->Prop goal predicate abstraction must prove: {res:?}");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn prop_binder_used_as_value_distinguishes_deduction_guards_from_bool_ho() {
    let o_to_s = CoreType::arrow(CoreType::Prop, CoreType::Set);
    let o_to_o = CoreType::arrow(CoreType::Prop, CoreType::Prop);
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 | 3 => Some(CoreType::Prop), // a, b, c
            4 => Some(o_to_s.clone()),         // f : Prop -> Set
            5 => Some(o_to_o.clone()),         // g : Prop -> Prop
            6 => Some(CoreType::Set),          // d : Set
            _ => None,
        }),
    );
    // Metamath deduction-style guard: `∀Xph:$o. (Xph => a) => (Xph => b)`
    let mm_ded = T::Forall(
        CoreType::Prop,
        Arc::new(T::Imp(
            T::Imp(T::Bound(0).into(), T::Global(1).into()).into(),
            T::Imp(T::Bound(0).into(), T::Global(2).into()).into(),
        )),
    );
    let ctx_mm = ctx.extend_hypothesis(ctx.scoped_term(&mm_ded).unwrap());
    assert_eq!(
        has_bool_ho_domain(&ctx_mm, &T::Global(3), &[], &[]),
        (false, false),
        "Metamath deduction-style Prop guard must not trigger pure Boolean HO case splitting"
    );

    // True Boolean-domain equality: `∀X:$o. (X = a) => b`
    let bool_eq = T::Forall(
        CoreType::Prop,
        Arc::new(T::Imp(
            T::Eq(CoreType::Prop, T::Bound(0).into(), T::Global(1).into()).into(),
            T::Global(2).into(),
        )),
    );
    let ctx_eq = ctx.extend_hypothesis(ctx.scoped_term(&bool_eq).unwrap());
    assert_eq!(
        has_bool_ho_domain(&ctx_eq, &T::Global(3), &[], &[]),
        (true, true),
        "Prop binder inside Eq(Prop, ...) must activate pure Boolean HO"
    );

    // Prop binder nested inside connective within an App argument: `∀X:$o. f @ (X & a) = d`
    let bool_app_nested = T::Forall(
        CoreType::Prop,
        Arc::new(T::Eq(
            CoreType::Set,
            T::app(
                T::Global(4),
                T::And(T::Bound(0).into(), T::Global(1).into()),
            )
            .into(),
            T::Global(6).into(),
        )),
    );
    let ctx_app = ctx.extend_hypothesis(ctx.scoped_term(&bool_app_nested).unwrap());
    assert_eq!(
        has_bool_ho_domain(&ctx_app, &T::Global(3), &[], &[]),
        (true, true),
        "Prop binder inside App argument connective must preserve in_val_pos"
    );

    // Pure Boolean lambda term `λp:$o. ¬p` and extensional `Eq(Set->Prop, λx. X, ...)`
    // must both activate pure Boolean HO.
    let bool_lam = T::Eq(
        CoreType::arrow(CoreType::Prop, CoreType::Prop),
        T::Lam(CoreType::Prop, Arc::new(T::Not(T::Bound(0).into()))).into(),
        T::Global(5).into(),
    );
    let ctx_lam = ctx.extend_hypothesis(ctx.scoped_term(&bool_lam).unwrap());
    assert_eq!(
        has_bool_ho_domain(&ctx_lam, &T::Global(3), &[], &[]),
        (true, true),
        "Lam(Prop, _) must always classify as pure Boolean HO"
    );
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ext_eq = T::Forall(
        CoreType::Prop,
        Arc::new(T::Eq(
            s2o,
            T::Lam(CoreType::Set, Arc::new(T::Bound(1))).into(),
            T::Lam(CoreType::Set, Arc::new(T::Global(1))).into(),
        )),
    );
    let ctx_ext = ctx.extend_hypothesis(ctx.scoped_term(&ext_eq).unwrap());
    assert_eq!(
        has_bool_ho_domain(&ctx_ext, &T::Global(3), &[], &[]),
        (true, true),
        "Prop binder inside Lam / non-Prop Eq must classify as pure Boolean HO"
    );
}

#[test]
fn join_matches_parameterized_nonzero_env_depth() {
    let dummy_cands = Candidates {
        #[cfg(feature = "guidance")]
        advised_preds: BTreeMap::new(),
        by_ty: BTreeMap::new(),
        goal_pred_lams: vec![],
        ground_guarded_pred_lams: vec![],
        gen_ind_lams: vec![],
        neg_pred_lams: vec![],
        exhaustion_lams: vec![],
        goal_rel_lams: vec![],
        set_to_prop_ty: CoreType::arrow(CoreType::Set, CoreType::Prop),
        set_set_prop_ty: CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        local_formula_count: 0,
        scan_formulas: vec![],
        sorted_prem_ixs: vec![],
    };
    let ax = HoAxiom {
        source: FactRef::Premise(0),
        prefix_types: vec![CoreType::Set, CoreType::Set],
        triggers: vec![T::Global(1), T::Global(2)],
        spine_formulas: vec![],
        symm_cong_pair: None,
        has_quantified_antecedent: false,
    };
    // Matches live at `env_d = 0`, `env_d = 1`, and `env_d = 2`.
    // Ground+ground `(Global(10), Global(20))` must be emitted ONLY at `env_d = 0`,
    // never re-emitted as vacuous duplicates at `env_d = 1` or `env_d = 2`.
    let matches = vec![
        (0, vec![Some(T::Global(10)), None]),
        (0, vec![None, Some(T::Global(20))]),
        (1, vec![Some(T::Bound(0)), None]),
        (2, vec![Some(T::Bound(1)), None]),
        (2, vec![None, Some(T::Bound(0))]),
    ];
    let mut insts = vec![];
    let mut seen = BTreeSet::new();
    let mut b = budget(1024);
    instantiate::join_matches(&ax, &dummy_cands, &matches, 12, &mut insts, &mut seen, &mut b);
    assert!(
        insts.contains(&(0, vec![T::Global(10), T::Global(20)])),
        "env_d=0 ground join must be emitted once, got: {insts:?}"
    );
    assert!(
        !insts.contains(&(1, vec![T::Global(10), T::Global(20)])),
        "ground+ground join must NOT be re-emitted vacuously at env_d=1, got: {insts:?}"
    );
    assert!(
        !insts.contains(&(2, vec![T::Global(10), T::Global(20)])),
        "ground+ground join must NOT be re-emitted vacuously at env_d=2, got: {insts:?}"
    );
    assert!(
        insts.contains(&(1, vec![T::Bound(0), T::Global(20)])),
        "env_d=1 native + shifted ground partial must join cleanly, got: {insts:?}"
    );
    assert!(
        insts.contains(&(2, vec![T::Bound(1), T::Bound(0)])),
        "env_d=2 native partials must join cleanly, got: {insts:?}"
    );
}

#[test]
fn conjunctive_ho_premise_unpacking_and_induction_starvation_replay() {
    // Models HOL4 `EVERY__CONJ`:
    //   guard_nil: g_list(nil)
    //   guard_cons: ∀h t. g_elt(h) => g_list(t) => g_list(cons(h, t))
    //   ev_def (conjunctive premise!):
    //     (∀P. ev(P, nil) <=> ⊤) & (∀P h. g_elt(h) => ∀t. g_list(t) => (ev(P, cons(h, t)) <=> P(h) & ev(P, t)))
    //   list_ind: ∀P. (P(nil) & ∀t. g_list(t) => P(t) => ∀h. g_elt(h) => P(cons(h, t))) => ∀l. g_list(l) => P(l)
    //   goal: ∀P Q l. g_list(l) => (ev(λx. P(x) & Q(x), l) <=> (ev(P, l) & ev(Q, l)))
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2s = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
    let ev_ty = CoreType::arrow(s2o.clone(), s2o.clone());
    let s2o_c = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(s2o_c.clone()), // g_elt, g_list
            3 => Some(ev_ty.clone()),     // ev
            4 => Some(CoreType::Set),     // nil
            5 => Some(s2s2s.clone()),     // cons
            _ => None,
        }),
    );
    let g_elt = |x| T::app(T::Global(1), x);
    let g_list = |x| T::app(T::Global(2), x);
    let ev = |p, l| T::app(T::app(T::Global(3), p), l);
    let nil = || T::Global(4);
    let cons = |h, t| T::app(T::app(T::Global(5), h), t);

    let guard_nil = g_list(nil());
    let ev_nil = T::Forall(
        s2o.clone(),
        Arc::new(T::Eq(CoreType::Prop, ev(T::Bound(0), nil()).into(), T::Truth.into())),
    );
    let ev_cons = T::Forall(
        s2o.clone(),
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                g_elt(T::Bound(0)).into(),
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Imp(
                        g_list(T::Bound(0)).into(),
                        T::Eq(
                            CoreType::Prop,
                            ev(T::Bound(2), cons(T::Bound(1), T::Bound(0))).into(),
                            T::And(
                                T::app(T::Bound(2), T::Bound(1)).into(),
                                ev(T::Bound(2), T::Bound(0)).into(),
                            )
                            .into(),
                        )
                        .into(),
                    )),
                )
                .into(),
            )),
        )),
    );
    let ev_def = T::And(ev_nil.into(), ev_cons.into());
    let list_ind = T::Forall(
        s2o.clone(),
        Arc::new(T::Imp(
            T::And(
                T::app(T::Bound(0), nil()).into(),
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Imp(
                        g_list(T::Bound(0)).into(),
                        T::Imp(
                            T::app(T::Bound(1), T::Bound(0)).into(),
                            T::Forall(
                                CoreType::Set,
                                Arc::new(T::Imp(
                                    g_elt(T::Bound(0)).into(),
                                    T::app(T::Bound(2), cons(T::Bound(0), T::Bound(1))).into(),
                                )),
                            )
                            .into(),
                        )
                        .into(),
                    )),
                )
                .into(),
            )
            .into(),
            T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    g_list(T::Bound(0)).into(),
                    T::app(T::Bound(1), T::Bound(0)).into(),
                )),
            )
            .into(),
        )),
    );
    let goal_term = T::Forall(
        s2o.clone(),
        Arc::new(T::Forall(
            s2o.clone(),
            Arc::new(T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    g_list(T::Bound(0)).into(),
                    T::Eq(
                        CoreType::Prop,
                        ev(
                            T::Lam(
                                CoreType::Set,
                                Arc::new(T::And(
                                    T::app(T::Bound(3), T::Bound(0)).into(),
                                    T::app(T::Bound(2), T::Bound(0)).into(),
                                )),
                            ),
                            T::Bound(0),
                        )
                        .into(),
                        T::And(
                            ev(T::Bound(2), T::Bound(0)).into(),
                            ev(T::Bound(1), T::Bound(0)).into(),
                        )
                        .into(),
                    )
                    .into(),
                )),
            )),
        )),
    );
    let p0 = ctx.scoped_term(&guard_nil).unwrap().close().unwrap();
    let p1 = ctx.scoped_term(&ev_def).unwrap().close().unwrap();
    let p2 = ctx.scoped_term(&list_ind).unwrap().close().unwrap();
    let premises = [
        SolverPremise { name: "guard_nil", fact: &p0, source: PremiseSource::Imported },
        SolverPremise { name: "ev_def", fact: &p1, source: PremiseSource::Imported },
        SolverPremise { name: "list_ind", fact: &p2, source: PremiseSource::Imported },
    ];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("conjunctive HO premise unpacking + guarded list induction must prove cleanly");
    };
    assert!(rec.rejection().is_none());
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&ix| premises[ix].fact.clone()).collect();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn pointfree_ho_self_recursive_and_arrow_arg_cong_replay() {
    // Models Isabelle `Transitive_Closure_symclp_idem` pointfree relation algebra:
    //   sup_comm: sup = λx:Rel. λy:Rel. sup @ y @ x   (self-recursive Arrow eq!)
    //   sym_def:  sym = λr:Rel. sup @ r @ (conv @ r)  (Arrow-returning def!)
    //   conv_inv: ∀r:Rel. conv @ (conv @ r) = r
    //   sup_idem: ∀r:Rel. sup @ r @ r = r
    //   goal: ∀r:Rel. sup @ (conv @ r) @ r = sym @ r
    let rel = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Prop));
    let rel_to_rel = CoreType::arrow(rel.clone(), rel.clone());
    let rel_bin = CoreType::arrow(rel.clone(), rel_to_rel.clone());
    let rel_bin_c = rel_bin.clone();
    let rel_to_rel_c = rel_to_rel.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(rel_bin_c.clone()),    // sup : Rel -> Rel -> Rel
            2 => Some(rel_to_rel_c.clone()), // conv : Rel -> Rel
            3 => Some(rel_to_rel_c.clone()), // sym : Rel -> Rel
            _ => None,
        }),
    );
    let sup = |x, y| T::app(T::app(T::Global(1), x), y);
    let conv = |x| T::app(T::Global(2), x);
    let sym = |x| T::app(T::Global(3), x);

    let sup_comm = T::Eq(
        rel_bin,
        T::Global(1).into(),
        T::Lam(
            rel.clone(),
            Arc::new(T::Lam(
                rel.clone(),
                Arc::new(sup(T::Bound(0), T::Bound(1))),
            )),
        )
        .into(),
    );
    let sym_def = T::Eq(
        rel_to_rel,
        T::Global(3).into(),
        T::Lam(rel.clone(), Arc::new(sup(T::Bound(0), conv(T::Bound(0))))).into(),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&sup_comm).unwrap())
        .extend_hypothesis(ctx.scoped_term(&sym_def).unwrap());
    let goal = ctx
        .scoped_term(&T::Forall(
            rel.clone(),
            Arc::new(T::Eq(
                rel,
                sup(conv(T::Bound(0)), T::Bound(0)).into(),
                sym(T::Bound(0)).into(),
            )),
        ))
        .unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("pointfree HO ArgCong projection must discharge self-recursive + Arrow defs");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn fo_definitional_rewrite_inside_lambda_body_replay() {
    // Models HOL4 `DIFF__SUB` inside an opaque non-final HO predicate argument so neither
    // `extensionality` nor rightmost `transport_argument` can bypass `fo_defs` inside `Lam`:
    //   sub_def: ∀x y:$i. sub(x, y) = add(x, neg(y))
    //   goal: ∀f g:($i>$i). Q(λy:$i. sub(f y, g y), c) => Q(λy:$i. add(f y, neg(g y)), c)
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2s2s = CoreType::arrow(CoreType::Set, s2s.clone());
    let q_ty = CoreType::arrow(s2s.clone(), CoreType::arrow(CoreType::Set, CoreType::Prop));
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(s2s2s_c.clone()), // sub, add
            3 => Some(s2s_c.clone()),       // neg
            4 => Some(q_ty.clone()),        // Q : ($i>$i) -> $i -> $o
            5 => Some(CoreType::Set),       // c : $i
            _ => None,
        }),
    );
    let sub = |x, y| T::app(T::app(T::Global(1), x), y);
    let add = |x, y| T::app(T::app(T::Global(2), x), y);
    let neg = |x| T::app(T::Global(3), x);
    let q_app = |h| T::app(T::app(T::Global(4), h), T::Global(5));

    let sub_def = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                CoreType::Set,
                sub(T::Bound(1), T::Bound(0)).into(),
                add(T::Bound(1), neg(T::Bound(0))).into(),
            )),
        )),
    );
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&sub_def).unwrap());
    let lhs_lam = T::Lam(
        CoreType::Set,
        Arc::new(sub(
            T::app(T::Bound(2), T::Bound(0)),
            T::app(T::Bound(1), T::Bound(0)),
        )),
    );
    let rhs_lam = T::Lam(
        CoreType::Set,
        Arc::new(add(
            T::app(T::Bound(2), T::Bound(0)),
            neg(T::app(T::Bound(1), T::Bound(0))),
        )),
    );
    let goal = ctx
        .scoped_term(&T::Forall(
            s2s.clone(),
            Arc::new(T::Forall(
                s2s,
                Arc::new(T::Imp(q_app(lhs_lam).into(), q_app(rhs_lam).into())),
            )),
        ))
        .unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 16_384,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("FO definitional rewrite inside lambda bodies must prove cleanly");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn subterm_abstraction_and_quantified_bicond_detachment_replay() {
    // Models HOL4 `NUMERAL__LESS__THM`:
    //   lt_suc: ∀m n:$i. lt(m, suc(n)) <=> (m = n | lt(m, n))
    //   schema: ∀f:($i>$i>$o) g:($i>$o).
    //             (∀n:$i. g(suc(n)) <=> f(n, suc(n))) <=> (∀n:$i. g(b(n)) <=> f(p(n), b(n)))
    //   goal: ∀m n:$i. lt(m, b(n)) <=> (m = p(n) | lt(m, p(n)))
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2o = CoreType::arrow(CoreType::Set, s2o.clone());
    let s2s_c = s2s.clone();
    let s2s2o_c = s2s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(s2s2o_c.clone()), // lt
            2 | 3 | 4 => Some(s2s_c.clone()), // suc, b, p
            _ => None,
        }),
    );
    let lt = |x, y| T::app(T::app(T::Global(1), x), y);
    let suc = |x| T::app(T::Global(2), x);
    let b = |x| T::app(T::Global(3), x);
    let p = |x| T::app(T::Global(4), x);

    let lt_suc = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                CoreType::Prop,
                lt(T::Bound(1), suc(T::Bound(0))).into(),
                T::Or(
                    T::Eq(CoreType::Set, T::Bound(1).into(), T::Bound(0).into()).into(),
                    lt(T::Bound(1), T::Bound(0)).into(),
                )
                .into(),
            )),
        )),
    );
    let schema = T::Forall(
        s2s2o,
        Arc::new(T::Forall(
            s2o,
            Arc::new(T::Eq(
                CoreType::Prop,
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Eq(
                        CoreType::Prop,
                        T::app(T::Bound(1), suc(T::Bound(0))).into(),
                        T::app(T::app(T::Bound(2), T::Bound(0)), suc(T::Bound(0))).into(),
                    )),
                )
                .into(),
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Eq(
                        CoreType::Prop,
                        T::app(T::Bound(1), b(T::Bound(0))).into(),
                        T::app(T::app(T::Bound(2), p(T::Bound(0))), b(T::Bound(0))).into(),
                    )),
                )
                .into(),
            )),
        )),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&lt_suc).unwrap())
        .extend_hypothesis(ctx.scoped_term(&schema).unwrap());
    let goal = ctx
        .scoped_term(&T::Forall(
            CoreType::Set,
            Arc::new(T::Forall(
                CoreType::Set,
                Arc::new(T::Eq(
                    CoreType::Prop,
                    lt(T::Bound(1), b(T::Bound(0))).into(),
                    T::Or(
                        T::Eq(CoreType::Set, T::Bound(1).into(), p(T::Bound(0)).into()).into(),
                        lt(T::Bound(1), p(T::Bound(0))).into(),
                    )
                    .into(),
                )),
            )),
        ))
        .unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("subterm-abstraction flex-rigid match + quantified bicond detachment must prove");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn reflexive_quantified_bicond_and_singleton_eq_synthesis_replay() {
    // Models Coq `Coq.Init.Logic.forall_exists_coincide_unique_domain`:
    //   unique_def: ∀D:($i>$o) d:$i. unique(D, d) <=> (D(d) & ∀x:$i. D(x) => d = x)
    //   goal: ∀X1:($i>$o). (∀X2:($i>$o). (∀x. X1(x) => X2(x)) <=> (∃e. X1(e) & X2(e)))
    //                      => ∃e:$i. unique(X1, e)
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let uniq_ty = CoreType::arrow(s2o.clone(), s2o.clone());
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(uniq_ty.clone()), // unique
            _ => None,
        }),
    );
    let unique = |d, x| T::app(T::app(T::Global(1), d), x);
    let unique_def = T::Forall(
        s2o.clone(),
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                CoreType::Prop,
                unique(T::Bound(1), T::Bound(0)).into(),
                T::And(
                    T::app(T::Bound(1), T::Bound(0)).into(),
                    T::Forall(
                        CoreType::Set,
                        Arc::new(T::Imp(
                            T::app(T::Bound(2), T::Bound(0)).into(),
                            T::Eq(CoreType::Set, T::Bound(1).into(), T::Bound(0).into()).into(),
                        )),
                    )
                    .into(),
                )
                .into(),
            )),
        )),
    );
    let hyp_coincide = T::Forall(
        s2o.clone(),
        Arc::new(T::Eq(
            CoreType::Prop,
            T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    T::app(T::Bound(2), T::Bound(0)).into(),
                    T::app(T::Bound(1), T::Bound(0)).into(),
                )),
            )
            .into(),
            T::Exists(
                CoreType::Set,
                Arc::new(T::And(
                    T::app(T::Bound(2), T::Bound(0)).into(),
                    T::app(T::Bound(1), T::Bound(0)).into(),
                )),
            )
            .into(),
        )),
    );
    let goal_term = T::Forall(
        s2o,
        Arc::new(T::Imp(
            hyp_coincide.into(),
            T::Exists(CoreType::Set, Arc::new(unique(T::Bound(1), T::Bound(0)))).into(),
        )),
    );
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&unique_def).unwrap());
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("reflexive ∀x. P x => P x detachment + Round-2 singleton `λx. x = e0` must prove");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn automatic_induction_exhaustion_cases_synthesis_replay() {
    // Models HOL4 `INV__PRE__EQ`:
    //   num_ind: ∀P:($i>$o). (P(0) & ∀n. P(n) => P(suc(n))) => ∀n. P(n)
    //   suc_inj: ∀m n. suc(m) = suc(n) <=> m = n
    //   pre_suc: ∀m. pre(suc(m)) = m
    //   lt_irref: ∀n. ¬lt(n, n)
    //   goal: ∀m n. (lt(0, m) & lt(0, n)) => (pre(m) = pre(n) <=> m = n)
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2o = CoreType::arrow(CoreType::Set, s2o.clone());
    let s2s_c = s2s.clone();
    let s2s2o_c = s2s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),   // zero
            2 | 3 => Some(s2s_c.clone()), // suc, pre
            4 => Some(s2s2o_c.clone()), // lt
            _ => None,
        }),
    );
    let zero = || T::Global(1);
    let suc = |x| T::app(T::Global(2), x);
    let pre = |x| T::app(T::Global(3), x);
    let lt = |x, y| T::app(T::app(T::Global(4), x), y);

    let num_ind = T::Forall(
        s2o,
        Arc::new(T::Imp(
            T::And(
                T::app(T::Bound(0), zero()).into(),
                T::Forall(
                    CoreType::Set,
                    Arc::new(T::Imp(
                        T::app(T::Bound(1), T::Bound(0)).into(),
                        T::app(T::Bound(1), suc(T::Bound(0))).into(),
                    )),
                )
                .into(),
            )
            .into(),
            T::Forall(CoreType::Set, Arc::new(T::app(T::Bound(1), T::Bound(0)))).into(),
        )),
    );
    let suc_inj = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                CoreType::Prop,
                T::Eq(CoreType::Set, suc(T::Bound(1)).into(), suc(T::Bound(0)).into()).into(),
                T::Eq(CoreType::Set, T::Bound(1).into(), T::Bound(0).into()).into(),
            )),
        )),
    );
    let pre_suc = T::Forall(
        CoreType::Set,
        Arc::new(T::Eq(
            CoreType::Set,
            pre(suc(T::Bound(0))).into(),
            T::Bound(0).into(),
        )),
    );
    let lt_irref = T::Forall(
        CoreType::Set,
        Arc::new(T::Not(lt(T::Bound(0), T::Bound(0)).into())),
    );
    let goal_term = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::And(lt(zero(), T::Bound(1)).into(), lt(zero(), T::Bound(0)).into()).into(),
                T::Eq(
                    CoreType::Prop,
                    T::Eq(CoreType::Set, pre(T::Bound(1)).into(), pre(T::Bound(0)).into()).into(),
                    T::Eq(CoreType::Set, T::Bound(1).into(), T::Bound(0).into()).into(),
                )
                .into(),
            )),
        )),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&num_ind).unwrap())
        .extend_hypothesis(ctx.scoped_term(&suc_inj).unwrap())
        .extend_hypothesis(ctx.scoped_term(&pre_suc).unwrap())
        .extend_hypothesis(ctx.scoped_term(&lt_irref).unwrap());
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("automatic num_CASES exhaustion synthesis must prove INV__PRE__EQ cleanly");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn extra_env_d_with_inner_set_binder_matches_and_replays() {
    // outer `Forall(Set)` schema emits ONLY `inner_s >= 1` spine
    // patterns (`Eq(Prop, ...)`), NOT `Forall` (`inner_s == 0`). Matching against a target
    // carrying an extra outer `∀m:$i` (`extra_env_d = 1`) must bypass the `fast_compatible`
    // mismatch on `Forall` and produce the parameterized `∀m. ...` instance cleanly!
    //   schema: ∀F:($i>$o). ∀n:$i. (r(n, suc(n)) <=> F(suc(n))) => ok(F(zero))
    //   fact:   ∀m:$i. ∀n:$i. r(n, suc(n)) <=> q(m, suc(n))
    //   goal:   ∀m:$i. ok(q(m, zero))
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2o = CoreType::arrow(CoreType::Set, s2o.clone());
    let o2o = CoreType::arrow(CoreType::Prop, CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2s2o_c = s2s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(s2s2o_c.clone()), // r, q
            3 => Some(s2s_c.clone()),       // suc
            4 => Some(CoreType::Set),       // zero
            5 => Some(o2o.clone()),         // ok : $o -> $o
            _ => None,
        }),
    );
    let r = |x, y| T::app(T::app(T::Global(1), x), y);
    let q = |x, y| T::app(T::app(T::Global(2), x), y);
    let suc = |x| T::app(T::Global(3), x);
    let zero = || T::Global(4);
    let ok = |p| T::app(T::Global(5), p);

    let schema = T::Forall(
        s2o,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::Eq(
                    CoreType::Prop,
                    r(T::Bound(0), suc(T::Bound(0))).into(),
                    T::app(T::Bound(1), suc(T::Bound(0))).into(),
                )
                .into(),
                ok(T::app(T::Bound(1), zero())).into(),
            )),
        )),
    );
    let fact = T::Forall(
        CoreType::Set,
        Arc::new(T::Forall(
            CoreType::Set,
            Arc::new(T::Eq(
                CoreType::Prop,
                r(T::Bound(0), suc(T::Bound(0))).into(),
                q(T::Bound(1), suc(T::Bound(0))).into(),
            )),
        )),
    );
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&schema).unwrap())
        .extend_hypothesis(ctx.scoped_term(&fact).unwrap());
    let goal = ctx
        .scoped_term(&T::Forall(
            CoreType::Set,
            Arc::new(ok(q(T::Bound(0), zero()))),
        ))
        .unwrap();
    let problem = local_problem(&ctx, &goal);
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("inner_s>=1 extra_env_d=1 spine match must produce parameterized instance");
    };
    assert!(rec.rejection().is_none());
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn abstract_subterms_remaps_ambient_bound_when_k_ne_env_d() {
    // pattern `F @ (h_amb @ n)` under `k = 2` prefix binders
    // (`F = Bound(2)` at `d = 1`, `n = Bound(0)`, ambient `h_amb = Bound(d + k + 0) = Bound(3)`)
    // matched against target `p @ (h_amb @ n)` at `env_d = 0` (`h_amb = Bound(d + env_d + 0) = Bound(1)`).
    // Remapping `h_amb` from pattern scope (`Bound(3)`) to target scope (`Bound(1)`) must match
    // and abstract `F := p` (via η-reduction of `λx. p @ x`).
    let pat = T::app(T::Bound(2), T::app(T::Bound(3), T::Bound(0)));
    let tgt = T::app(T::Global(1), T::app(T::Bound(1), T::Bound(0)));
    let mut bindings: Vec<Option<T>> = vec![None; 2];
    let matched = triggers::match_metered_with_inner_sets(
        &pat,
        &tgt,
        2, // k = 2
        0, // env_d = 0 (k != env_d!)
        0,
        1, // inner_sets = 1 (`n = Bound(0)`)
        &mut bindings,
        &mut |_| Some(()),
    );
    assert_eq!(matched, Some(true), "ambient bound inside compound arg must match");
    assert_eq!(
        bindings[0],
        Some(T::Global(1)),
        "F must abstract to Global(1), got: {bindings:?}"
    );
}

#[test]
fn interleaved_2ho_guarded_sum_subtractf_partial_join_and_cong_replays() {
    // Structural replica of Isabelle `Groups_Big.sum_subtractf`:
    //   sum_negf:   ∀f. guard(f) => ∀A. sum (λx. uminus (f x)) A = uminus (sum f A)
    //   add_uminus: ∀a. g0(a) => ∀b. g0(b) => plus a (uminus b) = minus a b
    //   sum_distrib:∀g. guard(g) => ∀h. guard(h) => ∀A. sum (λx. plus (g x) (h x)) A = plus (sum g A) (sum h A)
    //   cong_sum:   ∀f g A. guard(f) => guard(g) => (∀x. g1(x) => f x = g x) => sum f A = sum g A
    //   goal:       sum (λx. minus (vf x) (vg x)) vA = minus (sum vf vA) (sum vg vA)
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2s2s = CoreType::arrow(CoreType::Set, s2s.clone());
    let sum_ty = CoreType::arrow(s2s.clone(), s2s.clone());
    let s2o_c = s2o.clone();
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(s2o_c.clone()),   // g0, g1
            3 | 4 => Some(s2s2s_c.clone()), // minus, plus
            5 => Some(s2s_c.clone()),       // uminus
            6 => Some(sum_ty.clone()),      // sum
            7 => Some(CoreType::Set),       // vA
            8 | 9 => Some(s2s_c.clone()),   // vf, vg
            _ => None,
        }),
    );
    let g0 = |x| T::app(T::Global(1), x);
    let g1 = |x| T::app(T::Global(2), x);
    let minus = |x, y| T::app(T::app(T::Global(3), x), y);
    let plus = |x, y| T::app(T::app(T::Global(4), x), y);
    let uminus = |x| T::app(T::Global(5), x);
    let sum = |f, a| T::app(T::app(T::Global(6), f), a);
    let eq_s = |l, r| T::Eq(CoreType::Set, Arc::new(l), Arc::new(r));
    let guard_fn = |f_idx: usize| {
        T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                g1(T::Bound(0)).into(),
                g0(T::app(T::Bound(f_idx + 1), T::Bound(0))).into(),
            )),
        )
    };
    let guard_minus = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g0(T::Bound(0)).into(),
            T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    g0(T::Bound(0)).into(),
                    g0(minus(T::Bound(1), T::Bound(0))).into(),
                )),
            )
            .into(),
        )),
    );
    let guard_plus = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g0(T::Bound(0)).into(),
            T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    g0(T::Bound(0)).into(),
                    g0(plus(T::Bound(1), T::Bound(0))).into(),
                )),
            )
            .into(),
        )),
    );
    let guard_uminus = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(g0(T::Bound(0)).into(), g0(uminus(T::Bound(0))).into())),
    );
    let guard_sum = T::Forall(
        s2s.clone(),
        Arc::new(T::Imp(
            guard_fn(0).into(),
            T::Forall(
                CoreType::Set,
                Arc::new(g0(sum(T::Bound(1), T::Bound(0)))),
            )
            .into(),
        )),
    );
    let guard_vf = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g1(T::Bound(0)).into(),
            g0(T::app(T::Global(8), T::Bound(0))).into(),
        )),
    );
    let guard_vg = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g1(T::Bound(0)).into(),
            g0(T::app(T::Global(9), T::Bound(0))).into(),
        )),
    );
    let cong_sum = T::Forall(
        s2s.clone(),
        Arc::new(T::Forall(
            s2s.clone(),
            Arc::new(T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    guard_fn(2).into(),
                    T::Imp(
                        guard_fn(1).into(),
                        T::Imp(
                            T::Forall(
                                CoreType::Set,
                                Arc::new(T::Imp(
                                    g1(T::Bound(0)).into(),
                                    eq_s(
                                        T::app(T::Bound(3), T::Bound(0)),
                                        T::app(T::Bound(2), T::Bound(0)),
                                    )
                                    .into(),
                                )),
                            )
                            .into(),
                            eq_s(
                                sum(T::Bound(2), T::Bound(0)),
                                sum(T::Bound(1), T::Bound(0)),
                            )
                            .into(),
                        )
                        .into(),
                    )
                    .into(),
                )),
            )),
        )),
    );
    let sum_negf = T::Forall(
        s2s.clone(),
        Arc::new(T::Imp(
            guard_fn(0).into(),
            T::Forall(
                CoreType::Set,
                Arc::new(eq_s(
                    sum(
                        T::Lam(
                            CoreType::Set,
                            Arc::new(uminus(T::app(T::Bound(2), T::Bound(0)))),
                        ),
                        T::Bound(0),
                    ),
                    uminus(sum(T::Bound(1), T::Bound(0))),
                )),
            )
            .into(),
        )),
    );
    let add_uminus = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g0(T::Bound(0)).into(),
            T::Forall(
                CoreType::Set,
                Arc::new(T::Imp(
                    g0(T::Bound(0)).into(),
                    eq_s(
                        plus(T::Bound(1), uminus(T::Bound(0))),
                        minus(T::Bound(1), T::Bound(0)),
                    )
                    .into(),
                )),
            )
            .into(),
        )),
    );
    let sum_distrib = T::Forall(
        s2s.clone(),
        Arc::new(T::Imp(
            guard_fn(0).into(),
            T::Forall(
                s2s.clone(),
                Arc::new(T::Imp(
                    guard_fn(0).into(),
                    T::Forall(
                        CoreType::Set,
                        Arc::new(eq_s(
                            sum(
                                T::Lam(
                                    CoreType::Set,
                                    Arc::new(plus(
                                        T::app(T::Bound(3), T::Bound(0)),
                                        T::app(T::Bound(2), T::Bound(0)),
                                    )),
                                ),
                                T::Bound(0),
                            ),
                            plus(
                                sum(T::Bound(2), T::Bound(0)),
                                sum(T::Bound(1), T::Bound(0)),
                            ),
                        )),
                    )
                    .into(),
                )),
            )
            .into(),
        )),
    );
    let goal_term = eq_s(
        sum(
            T::Lam(
                CoreType::Set,
                Arc::new(minus(
                    T::app(T::Global(8), T::Bound(0)),
                    T::app(T::Global(9), T::Bound(0)),
                )),
            ),
            T::Global(7),
        ),
        minus(
            sum(T::Global(8), T::Global(7)),
            sum(T::Global(9), T::Global(7)),
        ),
    );
    let prems_terms = [
        guard_minus,
        guard_plus,
        guard_uminus,
        guard_sum,
        cong_sum,
        guard_vf,
        guard_vg,
        sum_negf,
        add_uminus,
        sum_distrib,
    ];
    let frozen: Vec<_> = prems_terms
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let prems: Vec<_> = frozen
        .iter()
        .enumerate()
        .map(|(i, f)| SolverPremise {
            name: ["gm", "gp", "gu", "gs", "cs", "gvf", "gvg", "sn", "au", "sd"][i],
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 262_144,
        max_clauses: 16_384,
        max_proof_nodes: 327_680,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 327_680);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!("interleaved 2-HO sum_distrib + sum_negf + cong_sum must prove sum_subtractf (rem={}, rej={:?})", tracker.remaining_work(), rec.rejection());
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn quantified_conjunctive_premise_distribution_and_vacuous_discharge_replay() {
    // Models HOL4 `GUESS__RULES__ONE__CASE______EXISTS__GAP`:
    // `ax_bundle = ∀f:($i>$i). (∀x. g1(x) => g0(f x)) => ∀P:($i>$o).
    //     (m0(f, P) <=> ...) & (∀f2. (∀x. g1(x) => g0(f2 x)) => ∀P2. (m4(f2, P2) <=> ...))`
    // where the second conjunct is vacuous w.r.t. `(f, P)` and discharged directly using local
    // `Q : $i>$i` + local guard hyp `∀x. g1(x) => g0(Q x)`, exposing `m4` as a clean definition!
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ho_pred = CoreType::arrow(s2s.clone(), CoreType::arrow(s2o.clone(), CoreType::Prop));
    let s2o_c = s2o.clone();
    let ho_pred_c = ho_pred.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(s2o_c.clone()),     // g0, g1
            3 | 4 => Some(ho_pred_c.clone()), // m0, m4
            _ => None,
        }),
    );
    let g0 = |x| T::app(T::Global(1), x);
    let g1 = |x| T::app(T::Global(2), x);
    let m0 = |f, p| T::app(T::app(T::Global(3), f), p);
    let m4 = |f, p| T::app(T::app(T::Global(4), f), p);
    let fn_guard = |f_idx: usize| {
        T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                g1(T::Bound(0)).into(),
                g0(T::app(T::Bound(f_idx + 1), T::Bound(0))).into(),
            )),
        )
    };
    let m0_def = T::Eq(
        CoreType::Prop,
        m0(T::Bound(1), T::Bound(0)).into(),
        T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(g0(T::Bound(0)).into(), T::app(T::Bound(1), T::Bound(0)).into())),
        )
        .into(),
    );
    let m4_def = T::Forall(
        s2s.clone(),
        Arc::new(T::Imp(
            fn_guard(0).into(),
            T::Forall(
                s2o.clone(),
                Arc::new(T::Eq(
                    CoreType::Prop,
                    m4(T::Bound(1), T::Bound(0)).into(),
                    T::Forall(
                        CoreType::Set,
                        Arc::new(T::Imp(
                            g0(T::Bound(0)).into(),
                            T::Imp(
                                T::app(T::Bound(1), T::Bound(0)).into(),
                                T::Exists(
                                    CoreType::Set,
                                    Arc::new(T::And(
                                        g1(T::Bound(0)).into(),
                                        T::Eq(
                                            CoreType::Set,
                                            T::Bound(1).into(),
                                            T::app(T::Bound(3), T::Bound(0)).into(),
                                        )
                                        .into(),
                                    )),
                                )
                                .into(),
                            )
                            .into(),
                        )),
                    )
                    .into(),
                )),
            )
            .into(),
        )),
    );
    let ax_bundle = T::Forall(
        s2s.clone(),
        Arc::new(T::Imp(
            fn_guard(0).into(),
            T::Forall(
                s2o.clone(),
                Arc::new(T::And(m0_def.into(), m4_def.into())),
            )
            .into(),
        )),
    );
    let goal_term = T::Forall(
        s2o,
        Arc::new(T::Forall(
            s2s,
            Arc::new(T::Imp(
                fn_guard(0).into(),
                T::Imp(
                    T::Forall(
                        CoreType::Set,
                        Arc::new(T::Imp(
                            g0(T::Bound(0)).into(),
                            T::Exists(
                                CoreType::Set,
                                Arc::new(T::And(
                                    g1(T::Bound(0)).into(),
                                    T::Eq(
                                        CoreType::Set,
                                        T::Bound(1).into(),
                                        T::app(T::Bound(2), T::Bound(0)).into(),
                                    )
                                    .into(),
                                )),
                            )
                            .into(),
                        )),
                    )
                    .into(),
                    m4(T::Bound(0), T::Bound(1)).into(),
                )
                .into(),
            )),
        )),
    );
    let frozen = ctx.scoped_term(&ax_bundle).unwrap().close().unwrap();
    let prems = [SolverPremise {
        name: "ax_bundle",
        fact: &frozen,
        source: PremiseSource::Imported,
    }];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8192,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "quantified conjunctive bundle with vacuous inner def must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn guarded_fo_biconditional_depth2_guard_chain_and_giant_conj_unpack_replay() {
    // Combines two Round 20 upgrades:
    // 1. Giant >512-node conjunctive premise selectively unpacked for goal-relevant conjuncts;
    // 2. Guarded FO-argument biconditional `∀x. g1(x) => (def(x) <=> ∀P:($i>$o). P(x) => P(k(x)))`
    //    discharged via depth-2 guard chaining (`g0(a)` + `∀x. g0(x) => g1(x)`).
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2o_c = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(CoreType::Set),             // a, d_dummy
            3 | 4 => Some(s2s_c.clone()),             // k, filler
            5 | 6 | 7 | 8 => Some(s2o_c.clone()),     // g0, g1, def, noise
            _ => None,
        }),
    );
    let a = T::Global(1);
    let d = T::Global(2);
    let k = |x| T::app(T::Global(3), x);
    let filler = |x| T::app(T::Global(4), x);
    let g0 = |x| T::app(T::Global(5), x);
    let g1 = |x| T::app(T::Global(6), x);
    let def_p = |x| T::app(T::Global(7), x);
    let noise = |x| T::app(T::Global(8), x);

    // Useful conjunct buried deep inside a >512-node conjunction tree:
    let guarded_bicond = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g1(T::Bound(0)).into(),
            T::Eq(
                CoreType::Prop,
                def_p(T::Bound(0)).into(),
                T::Forall(
                    s2o.clone(),
                    Arc::new(T::Imp(
                        T::app(T::Bound(0), T::Bound(1)).into(),
                        T::app(T::Bound(0), k(T::Bound(1))).into(),
                    )),
                )
                .into(),
            )
            .into(),
        )),
    );
    // Pad with 35 unrelated 16-node conjuncts so total size exceeds 512 nodes:
    let mut big_conj = guarded_bicond;
    let mut pad_term = d.clone();
    for _ in 0..8 {
        pad_term = filler(pad_term);
    }
    for _ in 0..35 {
        let eq_noise = T::Imp(noise(pad_term.clone()).into(), noise(pad_term.clone()).into());
        big_conj = T::And(eq_noise.into(), big_conj.into());
    }
    let g0_to_g1 = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(g0(T::Bound(0)).into(), g1(T::Bound(0)).into())),
    );
    let g0_a = g0(a.clone());
    let def_a = def_p(a.clone());
    let goal_term = T::Forall(
        s2o,
        Arc::new(T::Imp(
            T::app(T::Bound(0), a.clone()).into(),
            T::app(T::Bound(0), k(a)).into(),
        )),
    );
    let f_big = ctx.scoped_term(&big_conj).unwrap().close().unwrap();
    let f_g01 = ctx.scoped_term(&g0_to_g1).unwrap().close().unwrap();
    let f_g0a = ctx.scoped_term(&g0_a).unwrap().close().unwrap();
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&def_a).unwrap());
    let prems = [
        SolverPremise { name: "big_conj", fact: &f_big, source: PremiseSource::Imported },
        SolverPremise { name: "g0_to_g1", fact: &f_g01, source: PremiseSource::Imported },
        SolverPremise { name: "g0_a", fact: &f_g0a, source: PremiseSource::Imported },
    ];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8192,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "giant selective conjunction unpack + guarded FO biconditional must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn metamath_high_arity_peeled0_ambient_env_and_commuted_detachment_replay() {
    // Models Metamath `imasmulf`: 6-slot schema whose hypotheses have `inner_s = 2` (`∀Xq Xp`)
    // matched against local hypotheses with ambient `env_d = 2` (`∀Xa Xb`), combining:
    // - `Imp(Xph, Eq)` spine extraction (`triggers.rs`)
    // - `peeled = 0` ambient `env_d = 2` constant-λ matching (`matches.rs`)
    // - Stage 1.5 greedy fixpoint join for `k >= 5` (`concrete.rs`)
    // - Commuted `∀Xq Xp Xa Xb` & vacuous inner `∀Xq Xp` detachment + vacuous stripping (`detachment.rs`)
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s2s2o = CoreType::arrow(
        CoreType::Set,
        CoreType::arrow(CoreType::Set, s2o.clone()),
    );
    let p1_ty = CoreType::arrow(
        s2o.clone(),
        CoreType::arrow(s2o.clone(), CoreType::arrow(s2o.clone(), CoreType::Prop)),
    );
    let p2_ty = CoreType::arrow(s2o.clone(), CoreType::Prop);
    let fn_ty = CoreType::arrow(s2o.clone(), s2o.clone());
    let p1_c = p1_ty.clone();
    let p2_c = p2_ty.clone();
    let fn_c = fn_ty.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(p1_c.clone()), // p1 : ($i>$o) -> ($i>$o) -> ($i>$o) -> $o
            2 => Some(p2_c.clone()), // p2 : ($i>$o) -> $o
            3 => Some(fn_c.clone()), // f  : ($i>$o) -> ($i>$o)
            4 => Some(fn_c.clone()), // g  : ($i>$o) -> ($i>$o)
            _ => None,
        }),
    );
    let p1 = |a, b, c| T::app(T::app(T::app(T::Global(1), a), b), c);
    let p2 = |a| T::app(T::Global(2), a);
    let f_op = |a| T::app(T::Global(3), a);
    let g_op = |a| T::app(T::Global(4), a);
    let eq_so = |a, b| T::Eq(s2o.clone(), Arc::new(a), Arc::new(b));
    let app2 = |h, x, y| T::app(T::app(h, x), y);
    let fa_s = |b| T::Forall(CoreType::Set, Arc::new(b));

    // 6-slot schema:
    // ∀Xph(5):$o. ∀XB2(4):s2s2s2o. ∀XR(3):s2o. ∀Xc_xb(2):s2s2s2o. ∀Xc_x(1):s2s2s2o. ∀XF(0):s2o.
    //   (∀Xq Xp. Xph => p1(XB2 Xq Xp, XR, XF))
    //   => (Xph => p2(XR))
    //   => (∀Xq Xp. Xc_x Xq Xp = f(XR))
    //   => (∀Xq Xp. Xph => Xc_xb Xq Xp = g(Xc_x Xq Xp))
    let schema = T::Forall(
        CoreType::Prop,
        Arc::new(T::Forall(
            s2s2s2o.clone(),
            Arc::new(T::Forall(
                s2o.clone(),
                Arc::new(T::Forall(
                    s2s2s2o.clone(),
                    Arc::new(T::Forall(
                        s2s2s2o.clone(),
                        Arc::new(T::Forall(
                            s2o.clone(),
                            Arc::new(T::Imp(
                                fa_s(fa_s(T::Imp(
                                    T::Bound(7).into(),
                                    p1(
                                        app2(T::Bound(6), T::Bound(1), T::Bound(0)),
                                        T::Bound(5),
                                        T::Bound(2),
                                    )
                                    .into(),
                                )))
                                .into(),
                                T::Imp(
                                    T::Imp(T::Bound(5).into(), p2(T::Bound(3)).into()).into(),
                                    T::Imp(
                                        fa_s(fa_s(eq_so(
                                            app2(T::Bound(3), T::Bound(1), T::Bound(0)),
                                            f_op(T::Bound(5)),
                                        )))
                                        .into(),
                                        fa_s(fa_s(T::Imp(
                                            T::Bound(7).into(),
                                            eq_so(
                                                app2(T::Bound(4), T::Bound(1), T::Bound(0)),
                                                g_op(app2(T::Bound(3), T::Bound(1), T::Bound(0))),
                                            )
                                            .into(),
                                        )))
                                        .into(),
                                    )
                                    .into(),
                                )
                                .into(),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    // Conjecture (ambient `XR : s2s2s2o`, `Xc_xb : s2o`, commuted `∀Xq Xp Xa Xb` on `h1`,
    // `peeled = 0` `∀Xa Xb` on `h3`, and `Imp(Xph, Eq)` goal conclusion matching `Xc_xb`):
    let s4o = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, s2s2s2o.clone()));
    let goal_term = T::Forall(
        CoreType::Prop,
        Arc::new(T::Forall(
            s4o,
            Arc::new(T::Forall(
                s2s2s2o.clone(),
                Arc::new(T::Forall(
                    s2o.clone(),
                    Arc::new(T::Forall(
                        s2s2s2o,
                        Arc::new(T::Forall(
                            s2o.clone(),
                            Arc::new(T::Imp(
                                // h1 (commuted ∀Xq Xp Xa Xb):
                                fa_s(fa_s(fa_s(fa_s(T::Imp(
                                    T::Bound(9).into(),
                                    p1(
                                        app2(
                                            app2(T::Bound(8), T::Bound(3), T::Bound(2)),
                                            T::Bound(1),
                                            T::Bound(0),
                                        ),
                                        app2(T::Bound(7), T::Bound(1), T::Bound(0)),
                                        T::Bound(4),
                                    )
                                    .into(),
                                )))))
                                .into(),
                                T::Imp(
                                    // h2 (∀Xa Xb. Xph => p2(XR Xa Xb)):
                                    fa_s(fa_s(T::Imp(
                                        T::Bound(7).into(),
                                        p2(app2(T::Bound(5), T::Bound(1), T::Bound(0))).into(),
                                    )))
                                    .into(),
                                    T::Imp(
                                        // h3 (peeled=0 ∀Xa Xb. Xc_x Xa Xb = f(XR Xa Xb)):
                                        fa_s(fa_s(eq_so(
                                            app2(T::Bound(3), T::Bound(1), T::Bound(0)),
                                            f_op(app2(T::Bound(5), T::Bound(1), T::Bound(0))),
                                        )))
                                        .into(),
                                        // goal: ∀Xa Xb. Xph => Xc_xb = g(Xc_x Xa Xb)
                                        fa_s(fa_s(T::Imp(
                                            T::Bound(7).into(),
                                            eq_so(
                                                T::Bound(4),
                                                g_op(app2(T::Bound(3), T::Bound(1), T::Bound(0))),
                                            )
                                            .into(),
                                        )))
                                        .into(),
                                    )
                                    .into(),
                                )
                                .into(),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    let frozen = ctx.scoped_term(&schema).unwrap().close().unwrap();
    let prems = [SolverPremise {
        name: "schema",
        fact: &frozen,
        source: PremiseSource::Imported,
    }];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8192,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "Metamath high-arity peeled=0 ambient env_d + commuted detachment must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn standalone_guarded_fo_biconditional_premise_guard_and_ho_rhs_replay() {
    // NO `ho_axioms`, `guarded_facts`, `interleaved_ho`, or `ho_arg_cong_cands`
    // exist in the problem at all, AND `g0(a)` lives in `premises` (not `ctx.hypotheses()`).
    // The goal `r(a) ∧ s(a) => r(k(a)) ∧ s(k(a))` requires `instantiate_guarded_fo_biconds` to
    // discharge `g1(a)` via `g0(a)` + `∀x. g0(x) => g1(x)`, derive `∀P:($i>$o). P(a) => P(k(a))`
    // from local hyp `def(a)`, and then instantiate `P := λx. r(x) ∧ s(x)` in Round 2!
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2o_c = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),                // a
            2 => Some(s2s_c.clone()),                // k
            3 | 4 | 5 | 6 | 7 => Some(s2o_c.clone()), // g0, g1, def, r, s
            _ => None,
        }),
    );
    let a = T::Global(1);
    let k = |x| T::app(T::Global(2), x);
    let g0 = |x| T::app(T::Global(3), x);
    let g1 = |x| T::app(T::Global(4), x);
    let def_p = |x| T::app(T::Global(5), x);
    let r_p = |x| T::app(T::Global(6), x);
    let s_p = |x| T::app(T::Global(7), x);

    let guarded_bicond = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(
            g1(T::Bound(0)).into(),
            T::Eq(
                CoreType::Prop,
                def_p(T::Bound(0)).into(),
                T::Forall(
                    s2o,
                    Arc::new(T::Imp(
                        T::app(T::Bound(0), T::Bound(1)).into(),
                        T::app(T::Bound(0), k(T::Bound(1))).into(),
                    )),
                )
                .into(),
            )
            .into(),
        )),
    );
    let g0_to_g1 = T::Forall(
        CoreType::Set,
        Arc::new(T::Imp(g0(T::Bound(0)).into(), g1(T::Bound(0)).into())),
    );
    let g0_a = g0(a.clone());
    let goal_term = T::Imp(
        T::And(r_p(a.clone()).into(), s_p(a.clone()).into()).into(),
        T::And(r_p(k(a.clone())).into(), s_p(k(a.clone())).into()).into(),
    );
    let f_g01 = ctx.scoped_term(&g0_to_g1).unwrap().close().unwrap();
    let f_g0a = ctx.scoped_term(&g0_a).unwrap().close().unwrap();
    let ctx = ctx
        .extend_hypothesis(ctx.scoped_term(&guarded_bicond).unwrap())
        .extend_hypothesis(ctx.scoped_term(&def_p(a)).unwrap());
    let prems = [
        SolverPremise { name: "g0_to_g1", fact: &f_g01, source: PremiseSource::Imported },
        SolverPremise { name: "g0_a", fact: &f_g0a, source: PremiseSource::Imported },
    ];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8192,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "standalone guarded FO biconditional with premise ground guard must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn quantified_classical_conjunction_distribution_replay() {
    // quantified classical conjunction `∀P:($i>$o). ((A(P) => (B(P) => ⊥)) => ⊥)`
    // must NOT have its outer `Imp(..., ⊥)` mis-peeled as a guard `QStep::Imp`!
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ho1 = CoreType::arrow(s2o.clone(), CoreType::Prop);
    let ho1_c = ho1.clone();
    let s2o_c = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 | 2 => Some(ho1_c.clone()), // m0, m1
            3 => Some(s2o_c.clone()),     // q
            _ => None,
        }),
    );
    let m0 = |p| T::app(T::Global(1), p);
    let m1 = |p| T::app(T::Global(2), p);
    let classical_and = |a: T, b: T| {
        T::Imp(
            Arc::new(T::Imp(
                Arc::new(a),
                Arc::new(T::Imp(Arc::new(b), Arc::new(T::Falsum))),
            )),
            Arc::new(T::Falsum),
        )
    };
    let prem_term = T::Forall(
        s2o,
        Arc::new(classical_and(m0(T::Bound(0)), m1(T::Bound(0)))),
    );
    let goal_term = m1(T::Global(3));
    let f_prem = ctx.scoped_term(&prem_term).unwrap().close().unwrap();
    let prems = [SolverPremise {
        name: "q_classical_conj",
        fact: &f_prem,
        source: PremiseSource::Imported,
    }];
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "quantified classical conjunction premise must distribute and replay (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn interleaved_ho_depth1_parametric_and_guarded_conjunct_shedding_replay() {
    // Exercises Round 21C strictly through `instantiate_interleaved_ho` (excluded from `ho_axioms`):
    // 1. Interleaved 2-HO axiom (`outer_sets = 0`, `saw_imp = true`, `should_exclude_from_ho_axioms = true`):
    //    `∀f:s2s. (g1(op(a)) ∧ Q(a)) => ∀g:s2s. tag1(f) => tag2(g) => R(f(a), g(a))`
    // 2. Parametric `hit.depth == 1` premise trigger `∀z:Set. tag1(λx:Set. op2(z, x))` -> binds
    //    `f := λx. op2(a, x)` ONLY via `guarded.rs` `hit.depth == 1` + `local_set_params`!
    // 3. `discharge_leading_guards`: proves `g1(op(a))` via sort-closure `∀x. g0(x) => g1(op(x))`
    //    + local hyp `g0(a)` and sheds `g1(op(a))` from `(g1(op(a)) ∧ Q(a)) => ...` while `Q(a)`
    //    comes from disjunctive `Q(a) ∨ K(a)` + `¬K(a)` in superposition!
    let s = CoreType::Set;
    let s2s = CoreType::arrow(s.clone(), s.clone());
    let s2s2s = CoreType::arrow(s.clone(), s2s.clone());
    let s2o = CoreType::arrow(s.clone(), CoreType::Prop);
    let s2s2o = CoreType::arrow(s.clone(), s2o.clone());
    let ho_tag = CoreType::arrow(s2s.clone(), CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let s2o_c = s2o.clone();
    let s2s2o_c = s2s2o.clone();
    let ho_tag_c = ho_tag.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),     // a
            2 => Some(s2s_c.clone()),     // op
            3 => Some(s2s_c.clone()),     // h (concrete Set->Set witness for g)
            4 => Some(s2o_c.clone()),     // g0
            5 => Some(s2o_c.clone()),     // g1
            6 => Some(s2o_c.clone()),     // Q
            7 => Some(s2o_c.clone()),     // K
            8 => Some(s2s2o_c.clone()),   // R : Set -> Set -> Prop
            9 => Some(s2s2s_c.clone()),   // op2 : Set -> Set -> Set
            10 => Some(ho_tag_c.clone()), // tag1 : (Set->Set) -> Prop
            11 => Some(ho_tag_c.clone()), // tag2 : (Set->Set) -> Prop
            _ => None,
        }),
    );
    let app1 = |g: u32, a: T| T::app(T::Global(g), a);
    let app2 = |g: u32, a: T, b: T| T::app(T::app(T::Global(g), a), b);
    let fa_s = |b: T| T::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: T, b: T| T::Imp(Arc::new(a), Arc::new(b));
    let and = |a: T, b: T| T::And(Arc::new(a), Arc::new(b));
    let or = |a: T, b: T| T::Or(Arc::new(a), Arc::new(b));
    let not = |a: T| T::Not(Arc::new(a));
    let a_c = T::Global(1);

    let ax_interleaved = T::Forall(
        s2s.clone(),
        Arc::new(imp(
            and(app1(5, app1(2, a_c.clone())), app1(6, a_c.clone())),
            T::Forall(
                s2s,
                Arc::new(imp(
                    app1(10, T::Bound(1)),
                    imp(
                        app1(11, T::Bound(0)),
                        app2(
                            8,
                            T::app(T::Bound(1), a_c.clone()),
                            T::app(T::Bound(0), a_c.clone()),
                        ),
                    ),
                )),
            ),
        )),
    );
    // Parametric depth-1 trigger premise: `∀z:Set. tag1(λx:Set. op2(z, x))`.
    let ax_param_tag1 = fa_s(app1(
        10,
        T::Lam(CoreType::Set, Arc::new(app2(9, T::Bound(1), T::Bound(0)))),
    ));
    let ax_tag2 = app1(11, T::Global(3));
    let ax_closure = fa_s(imp(app1(4, T::Bound(0)), app1(5, app1(2, T::Bound(0)))));
    let ax_disj = or(app1(6, a_c.clone()), app1(7, a_c.clone()));
    let ax_nk = not(app1(7, a_c.clone()));

    let f_interleaved = ctx.scoped_term(&ax_interleaved).unwrap().close().unwrap();
    let f_param_tag1 = ctx.scoped_term(&ax_param_tag1).unwrap().close().unwrap();
    let f_tag2 = ctx.scoped_term(&ax_tag2).unwrap().close().unwrap();
    let f_closure = ctx.scoped_term(&ax_closure).unwrap().close().unwrap();
    let f_disj = ctx.scoped_term(&ax_disj).unwrap().close().unwrap();
    let f_nk = ctx.scoped_term(&ax_nk).unwrap().close().unwrap();
    let prems = [
        SolverPremise { name: "interleaved", fact: &f_interleaved, source: PremiseSource::Imported },
        SolverPremise { name: "param_tag1", fact: &f_param_tag1, source: PremiseSource::Imported },
        SolverPremise { name: "tag2", fact: &f_tag2, source: PremiseSource::Imported },
        SolverPremise { name: "closure", fact: &f_closure, source: PremiseSource::Imported },
        SolverPremise { name: "disj", fact: &f_disj, source: PremiseSource::Imported },
        SolverPremise { name: "nk", fact: &f_nk, source: PremiseSource::Imported },
    ];
    let goal_term = imp(
        app1(4, a_c.clone()),
        app2(8, app2(9, a_c.clone(), a_c.clone()), app1(3, a_c)),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "parametric depth-1 InterleavedHo + sort-closure + conjunct shedding must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn arc_shared_compound_subterm_generalization_induction_replay() {
    // an `Arc`-shared repeated compound subterm `m = mul(a, b)` in
    // `add(m.clone(), O) = m` MUST still be counted twice (independent of heap pointer identity)
    // so `collect_goal_pred_abstractions` synthesizes `λn. add(n, O) = n` and Peano induction
    // proves the goal and replays cleanly!
    let s = CoreType::Set;
    let s2s = CoreType::arrow(s.clone(), s.clone());
    let s2s2s = CoreType::arrow(s.clone(), s2s.clone());
    let s2o = CoreType::arrow(s.clone(), CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),   // O
            2 => Some(s2s_c.clone()),   // S
            3 => Some(s2s2s_c.clone()), // add
            4 => Some(s2s2s_c.clone()), // mul (opaque compound head!)
            5 | 6 => Some(CoreType::Set), // a, b
            _ => None,
        }),
    );
    let app1 = |g: u32, a: T| T::app(T::Global(g), a);
    let app2 = |g: u32, a: T, b: T| T::app(T::app(T::Global(g), a), b);
    let eq_s = |a: T, b: T| T::Eq(CoreType::Set, Arc::new(a), Arc::new(b));
    let fa_s = |b: T| T::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: T, b: T| T::Imp(Arc::new(a), Arc::new(b));
    let zero = T::Global(1);

    let ax_ind = T::Forall(
        s2o,
        Arc::new(imp(
            T::app(T::Bound(0), zero.clone()),
            imp(
                fa_s(imp(
                    T::app(T::Bound(1), T::Bound(0)),
                    T::app(T::Bound(1), app1(2, T::Bound(0))),
                )),
                fa_s(T::app(T::Bound(1), T::Bound(0))),
            ),
        )),
    );
    let ax_add0 = fa_s(eq_s(app2(3, zero.clone(), T::Bound(0)), T::Bound(0)));
    let ax_add_s = fa_s(fa_s(eq_s(
        app2(3, app1(2, T::Bound(1)), T::Bound(0)),
        app1(2, app2(3, T::Bound(1), T::Bound(0))),
    )));

    let f_ind = ctx.scoped_term(&ax_ind).unwrap().close().unwrap();
    let f_add0 = ctx.scoped_term(&ax_add0).unwrap().close().unwrap();
    let f_add_s = ctx.scoped_term(&ax_add_s).unwrap().close().unwrap();
    let prems = [
        SolverPremise { name: "nat_ind", fact: &f_ind, source: PremiseSource::Imported },
        SolverPremise { name: "add_0", fact: &f_add0, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &f_add_s, source: PremiseSource::Imported },
    ];
    // Explicitly share the EXACT SAME `Arc<CanonicalTerm>` across both sides of the equality!
    let shared_m = Arc::new(app2(4, T::Global(5), T::Global(6)));
    let lhs = Arc::new(T::App(
        Arc::new(T::App(Arc::new(T::Global(3)), Arc::clone(&shared_m))),
        Arc::new(zero),
    ));
    let goal_term = T::Eq(CoreType::Set, lhs, shared_m);
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "Arc-shared repeated compound subterm must generalize via λn. add(n, O) = n (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn rewritten_goal_compound_generalization_induction_replay() {
    // Exercises Round 21D (`collect_rewritten_goal_induction_preds` + compound subterm
    // generalization): `iter(add(n, O), O) = n` rewrites via `∀x. iter(x, O) = x` to
    // `add(n, O) = n`, synthesizing `λn. add(n, O) = n` for Peano induction!
    let s = CoreType::Set;
    let s2s = CoreType::arrow(s.clone(), s.clone());
    let s2s2s = CoreType::arrow(s.clone(), s2s.clone());
    let s2o = CoreType::arrow(s.clone(), CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Set),   // O
            2 => Some(s2s_c.clone()),   // S
            3 => Some(s2s2s_c.clone()), // add
            4 => Some(s2s2s_c.clone()), // iter
            _ => None,
        }),
    );
    let app1 = |g: u32, a: T| T::app(T::Global(g), a);
    let app2 = |g: u32, a: T, b: T| T::app(T::app(T::Global(g), a), b);
    let eq_s = |a: T, b: T| T::Eq(CoreType::Set, Arc::new(a), Arc::new(b));
    let fa_s = |b: T| T::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: T, b: T| T::Imp(Arc::new(a), Arc::new(b));
    let zero = T::Global(1);

    let ax_ind = T::Forall(
        s2o,
        Arc::new(imp(
            T::app(T::Bound(0), zero.clone()),
            imp(
                fa_s(imp(
                    T::app(T::Bound(1), T::Bound(0)),
                    T::app(T::Bound(1), app1(2, T::Bound(0))),
                )),
                fa_s(T::app(T::Bound(1), T::Bound(0))),
            ),
        )),
    );
    let ax_iter0 = fa_s(eq_s(app2(4, T::Bound(0), zero.clone()), T::Bound(0)));
    let ax_add0 = fa_s(eq_s(app2(3, zero.clone(), T::Bound(0)), T::Bound(0)));
    let ax_add_s = fa_s(fa_s(eq_s(
        app2(3, app1(2, T::Bound(1)), T::Bound(0)),
        app1(2, app2(3, T::Bound(1), T::Bound(0))),
    )));

    let f_ind = ctx.scoped_term(&ax_ind).unwrap().close().unwrap();
    let f_iter0 = ctx.scoped_term(&ax_iter0).unwrap().close().unwrap();
    let f_add0 = ctx.scoped_term(&ax_add0).unwrap().close().unwrap();
    let f_add_s = ctx.scoped_term(&ax_add_s).unwrap().close().unwrap();
    let prems = [
        SolverPremise { name: "nat_ind", fact: &f_ind, source: PremiseSource::Imported },
        SolverPremise { name: "iter_0", fact: &f_iter0, source: PremiseSource::Imported },
        SolverPremise { name: "add_0", fact: &f_add0, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &f_add_s, source: PremiseSource::Imported },
    ];
    let goal_term = fa_s(eq_s(
        app2(4, app2(3, T::Bound(0), zero.clone()), zero),
        T::Bound(0),
    ));
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "rewritten-goal induction synthesis must prove iter(add(n, O), O) = n (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn choice_operator_witness_synthesis_replay() {
    // Exercises Round 21C Tier 1.5c explicit choice-operator witness synthesis:
    // Given `eps : ($i>$o)>$i` with Hilbert choice axiom `∀P. (∃y. P(y)) => P(eps(P))`,
    // proves `(∀x. ∃y. R(x, y)) => (∃f:($i>$i). ∀x. R(x, f(x)))` via `λx. eps(λy. R(x, y))`!
    let s = CoreType::Set;
    let s2s = CoreType::arrow(s.clone(), s.clone());
    let s2o = CoreType::arrow(s.clone(), CoreType::Prop);
    let s2s2o = CoreType::arrow(s.clone(), s2o.clone());
    let eps_ty = CoreType::arrow(s2o.clone(), s.clone());
    let eps_c = eps_ty.clone();
    let s2s2o_c = s2s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(eps_c.clone()),   // eps : ($i>$o)>$i
            2 => Some(s2s2o_c.clone()), // R : $i>$i>$o
            _ => None,
        }),
    );
    let fa_s = |b: T| T::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: T| T::Exists(CoreType::Set, Arc::new(b));
    let imp = |a: T, b: T| T::Imp(Arc::new(a), Arc::new(b));
    let rel = |x: T, y: T| T::app(T::app(T::Global(2), x), y);

    let ax_eps = T::Forall(
        s2o,
        Arc::new(imp(
            ex_s(T::app(T::Bound(1), T::Bound(0))),
            T::app(T::Bound(0), T::app(T::Global(1), T::Bound(0))),
        )),
    );
    let f_eps = ctx.scoped_term(&ax_eps).unwrap().close().unwrap();
    let prems = [SolverPremise {
        name: "eps_ax",
        fact: &f_eps,
        source: PremiseSource::Imported,
    }];
    let goal_term = imp(
        fa_s(ex_s(rel(T::Bound(1), T::Bound(0)))),
        T::Exists(
            s2s,
            Arc::new(fa_s(rel(T::Bound(0), T::app(T::Bound(1), T::Bound(0))))),
        ),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "choice-operator witness synthesis must prove AC Skolemization goal (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn wide_typeclass_ho_horn_chain_and_interleaved_10arg_replays() {
    // Models Isabelle `Bit_Operations.semiring_bit_operations` wide typeclass Horn chain:
    // 10 interleaved HO/Set parameters (`k = 10 > 6` old cap!) with 10 sort guards, chained
    // through 2 Horn intro rules (`cls_base -> cls_mid -> cls_full(10 args)`) and consumed by
    // a 10-parameter interleaved theorem whose 10 guards discharge in O(1) via `exact_prems`!
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    // Build a 10-arg HO predicate type: `(Set->Set)^8 -> Set -> Set -> Prop`
    let mut full_ty = CoreType::Prop;
    full_ty = CoreType::arrow(CoreType::Set, full_ty); // arg 9: z1
    full_ty = CoreType::arrow(CoreType::Set, full_ty); // arg 8: z0
    for _ in 0..8 {
        full_ty = CoreType::arrow(s2s.clone(), full_ty);
    }
    let mut mid_ty = CoreType::Prop;
    for _ in 0..4 {
        mid_ty = CoreType::arrow(s2s.clone(), mid_ty);
    }
    let mut tail_ty = CoreType::Prop;
    tail_ty = CoreType::arrow(CoreType::Set, tail_ty);
    tail_ty = CoreType::arrow(CoreType::Set, tail_ty);
    for _ in 0..4 {
        tail_ty = CoreType::arrow(s2s.clone(), tail_ty);
    }
    let base_ty = CoreType::arrow(s2s.clone(), CoreType::arrow(s2s.clone(), CoreType::Prop));
    let s2s_c = s2s.clone();
    let s2o_c = s2o.clone();
    let base_c = base_ty.clone();
    let mid_c = mid_ty.clone();
    let tail_c = tail_ty.clone();
    let full_c = full_ty.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(s2o_c.clone()),   // g : Set -> Prop
            10..=17 => Some(s2s_c.clone()), // f0..f7 : Set -> Set
            18 | 19 | 20 => Some(CoreType::Set), // z0, z1, a
            30 | 31 => Some(base_c.clone()),     // cls_base, cls_mid_ax
            32 => Some(mid_c.clone()),           // cls_mid
            33 => Some(tail_c.clone()),          // cls_full_ax
            34 => Some(full_c.clone()),          // cls_full
            _ => None,
        }),
    );
    let g = |x: T| T::app(T::Global(1), x);
    let fa_s = |b: T| T::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: T, b: T| T::Imp(Arc::new(a), Arc::new(b));
    let eq_s = |a: T, b: T| T::Eq(CoreType::Set, Arc::new(a), Arc::new(b));
    let fn_guard = |f: T| {
        let f_sh = felix_core::shift_canonical(1, 0, &f);
        fa_s(imp(g(T::Bound(0)), g(T::app(f_sh, T::Bound(0)))))
    };
    let apply_all = |head: u32, args: &[T]| -> T {
        args.iter()
            .fold(T::Global(head), |acc, a| T::app(acc, a.clone()))
    };
    let wrap_interleaved = |n_fn: usize, n_set: usize, mut body: T| -> T {
        for _ in 0..n_set {
            body = T::Forall(CoreType::Set, Arc::new(imp(g(T::Bound(0)), body)));
        }
        for _ in 0..n_fn {
            body = T::Forall(s2s.clone(), Arc::new(imp(fn_guard(T::Bound(0)), body)));
        }
        body
    };

    let mut fact_terms: Vec<T> = Vec::new();
    // Sort guards for f0..f7, z0, z1, a
    for fid in 10..=17u32 {
        fact_terms.push(fn_guard(T::Global(fid)));
    }
    fact_terms.push(g(T::Global(18)));
    fact_terms.push(g(T::Global(19)));
    fact_terms.push(g(T::Global(20)));
    // Ground base facts: cls_base(f0, f1), cls_mid_ax(f2, f3), cls_full_ax(f4, f5, f6, f7, z0, z1)
    fact_terms.push(apply_all(30, &[T::Global(10), T::Global(11)]));
    fact_terms.push(apply_all(31, &[T::Global(12), T::Global(13)]));
    fact_terms.push(apply_all(
        33,
        &[
            T::Global(14),
            T::Global(15),
            T::Global(16),
            T::Global(17),
            T::Global(18),
            T::Global(19),
        ],
    ));
    // Horn Rule 1 (4 fn args): cls_base(F0, F1) => cls_mid_ax(F2, F3) => cls_mid(F0, F1, F2, F3)
    let r1 = wrap_interleaved(
        4,
        0,
        imp(
            apply_all(30, &[T::Bound(3), T::Bound(2)]),
            imp(
                apply_all(31, &[T::Bound(1), T::Bound(0)]),
                apply_all(32, &[T::Bound(3), T::Bound(2), T::Bound(1), T::Bound(0)]),
            ),
        ),
    );
    fact_terms.push(r1);
    // Horn Rule 2 (10 args = 8 fn + 2 set!): cls_mid(F0..F3) => cls_full_ax(F4..F7, Z0, Z1) => cls_full(F0..F7, Z0, Z1)
    let b10: Vec<T> = (0..10).rev().map(T::Bound).collect();
    let r2 = wrap_interleaved(
        8,
        2,
        imp(
            apply_all(32, &b10[0..4]),
            imp(apply_all(33, &b10[4..10]), apply_all(34, &b10)),
        ),
    );
    fact_terms.push(r2);
    // 10-arg Interleaved Consumer Theorem (k = 10 > 6!):
    //   ∀F0..F7 Z0 Z1. (10 guards) => ∀x:Set. g(x) => cls_full(F0..F7, Z0, Z1) => F7(F0(x)) = Z1
    let b10_under_x: Vec<T> = (1..=10).rev().map(T::Bound).collect();
    let consumer = wrap_interleaved(
        8,
        2,
        fa_s(imp(
            g(T::Bound(0)),
            imp(
                apply_all(34, &b10_under_x),
                eq_s(
                    T::app(T::Bound(3), T::app(T::Bound(10), T::Bound(0))),
                    T::Bound(1),
                ),
            ),
        )),
    );
    fact_terms.push(consumer);

    let facts: Vec<_> = fact_terms
        .iter()
        .map(|t| felix_core::check_canonical_core(ctx.global_typing(), t).unwrap())
        .collect();
    let prems: Vec<_> = facts
        .iter()
        .map(|f| SolverPremise {
            name: "p",
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    let goal = ctx
        .scoped_term(&eq_s(
            T::app(T::Global(17), T::app(T::Global(10), T::Global(20))),
            T::Global(19),
        ))
        .unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 4_096,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut tracker, &mut rec) else {
        panic!(
            "wide 10-arg HO Horn chain + interleaved consumer must prove cleanly (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("replay");
    assert_eq!(replay.term(), goal.term());
}

#[test]
fn discharge_leading_guards_peels_vacuous_and_guarded_forall_set_replays() {
    // Directly exercises all three new `discharge_leading_guards` branches:
    // (a) Vacuous `∀z:Set. guard => conc` -> eliminates `∀z` via `Empty` and discharges `guard`.
    // (b) Non-vacuous `∀z:Set. guard => P(z)` -> opens `z` via Cut, discharges `guard`, re-closes `∀z. P(z)`.
    // (c) `now_vacuous` transition: `∀z:Set. g(z) => conc` with `∀x:Set. g(x)` -> opens `z`,
    //     discharges `g(z)` leaving vacuous `∀z. conc`, then loops to eliminate `∀z` via `Empty`!
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2o_c = s2o.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |id| match *id {
            1 => Some(CoreType::Prop),   // guard_fact
            2 => Some(CoreType::Prop),   // conc
            3 | 4 => Some(s2o_c.clone()), // P, g : Set -> Prop
            _ => None,
        }),
    );
    let guard_fact = felix_core::check_canonical_core(ctx.global_typing(), &T::Global(1)).unwrap();
    let vac_ax = felix_core::check_canonical_core(
        ctx.global_typing(),
        &T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(T::Global(1).into(), T::Global(2).into())),
        ),
    )
    .unwrap();
    let nonvac_ax = felix_core::check_canonical_core(
        ctx.global_typing(),
        &T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::Global(1).into(),
                T::app(T::Global(3), T::Bound(0)).into(),
            )),
        ),
    )
    .unwrap();
    let all_g = felix_core::check_canonical_core(
        ctx.global_typing(),
        &T::Forall(CoreType::Set, Arc::new(T::app(T::Global(4), T::Bound(0)))),
    )
    .unwrap();
    let now_vac_ax = felix_core::check_canonical_core(
        ctx.global_typing(),
        &T::Forall(
            CoreType::Set,
            Arc::new(T::Imp(
                T::app(T::Global(4), T::Bound(0)).into(),
                T::Global(2).into(),
            )),
        ),
    )
    .unwrap();
    let prems = [
        SolverPremise { name: "g", fact: &guard_fact, source: PremiseSource::Imported },
        SolverPremise { name: "vac", fact: &vac_ax, source: PremiseSource::Imported },
        SolverPremise { name: "nonvac", fact: &nonvac_ax, source: PremiseSource::Imported },
        SolverPremise { name: "all_g", fact: &all_g, source: PremiseSource::Imported },
        SolverPremise { name: "now_vac", fact: &now_vac_ax, source: PremiseSource::Imported },
    ];
    let round = Round {
        embedded_premises: prems.iter().map(|p| p.fact.term().clone()).collect(),
        prem_levels: vec![0; prems.len()],
        has_sine_filter: false,
        shadowed_premises: BTreeSet::new(),
        defs: Vec::new(),
        pure_macro_sources: BTreeSet::new(),
    };
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let mut credit = 0usize;
    let gidx = guarded::GuardIndex::build(&ctx, &round, &mut budget, &mut credit);

    // (a) Vacuous `∀z:Set. g => conc` -> `conc`
    let mut rec_a = ProofReconstructor::new(&ctx, &prems, 0, 1024);
    let vac_pf = rec_a.use_premise_in(&ctx, 1).unwrap();
    let res_a = guarded::discharge_leading_guards(&ctx, vac_pf, &gidx, &mut budget, &mut credit, &mut rec_a)
        .expect("vacuous Forall(Set) guard discharge");
    assert_eq!(res_a.statement().term(), &T::Global(2));
    assert!(rec_a.rejection().is_none());
    let imports_a: Vec<_> = rec_a
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let rep_a = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports_a,
        ctx.types(),
        ctx.hypotheses(),
        res_a.derivation(),
    )
    .expect("replay vacuous");
    assert_eq!(rep_a.term(), &T::Global(2));

    // (b) Non-vacuous `∀z:Set. g => P(z)` -> `∀z:Set. P(z)`
    let expected_b = T::Forall(CoreType::Set, Arc::new(T::app(T::Global(3), T::Bound(0))));
    let mut rec_b = ProofReconstructor::new(&ctx, &prems, 0, 1024);
    let nonvac_pf = rec_b.use_premise_in(&ctx, 2).unwrap();
    let res_b = guarded::discharge_leading_guards(&ctx, nonvac_pf, &gidx, &mut budget, &mut credit, &mut rec_b)
        .expect("non-vacuous Forall(Set) guard discharge");
    assert_eq!(res_b.statement().term(), &expected_b);
    assert!(rec_b.rejection().is_none());
    let imports_b: Vec<_> = rec_b
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let rep_b = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports_b,
        ctx.types(),
        ctx.hypotheses(),
        res_b.derivation(),
    )
    .expect("replay non-vacuous");
    assert_eq!(rep_b.term(), &expected_b);

    // (c) `now_vacuous` transition: `∀z:Set. g(z) => conc` + `∀x:Set. g(x)` -> `conc`
    let mut rec_c = ProofReconstructor::new(&ctx, &prems, 0, 1024);
    let now_vac_pf = rec_c.use_premise_in(&ctx, 4).unwrap();
    let res_c =
        guarded::discharge_leading_guards(&ctx, now_vac_pf, &gidx, &mut budget, &mut credit, &mut rec_c)
            .expect("now_vacuous Forall(Set) guard discharge");
    assert_eq!(res_c.statement().term(), &T::Global(2));
    assert!(rec_c.rejection().is_none());
    let imports_c: Vec<_> = rec_c
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let rep_c = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports_c,
        ctx.types(),
        ctx.hypotheses(),
        res_c.derivation(),
    )
    .expect("replay now_vacuous");
    assert_eq!(rep_c.term(), &T::Global(2));
}

#[test]
fn r35_ho_guard_index_local_quant_guard_and_eq_congruence_replay() {
    use felix_kernel::replay_derivation;
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let img_ty = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(s2s.clone()));
    // 1: g0:Set->Prop, 2: g1:Set->Prop, 3: g2:Set->Prop, 4: g3:Set->Prop,
    // 5: h:Set->Set, 6: img:(Set->Set)->Set->Set, 7: s0:Set
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=4 => Some(s2o.clone()),
        5 => Some(s2s.clone()),
        6 => Some(img_ty.clone()),
        7 => Some(CoreType::Set),
        _ => None,
    });
    let ctx = ProofContext::root(foundation, gt);
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let fa = |ty: CoreType, b: CanonicalTerm<u32>| CanonicalTerm::Forall(ty, Arc::new(b));
    let lam_s = |b: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    let g0 = CanonicalTerm::Global(1);
    let g1 = CanonicalTerm::Global(2);
    let g2 = CanonicalTerm::Global(3);
    let g3 = CanonicalTerm::Global(4);
    let h = CanonicalTerm::Global(5);
    let img = CanonicalTerm::Global(6);
    let s0 = CanonicalTerm::Global(7);

    // HO `guard_img`: ∀f:(Set->Set). (∀x. g0(x) => g1(f @ x)) => ∀s. g2(s) => g3(img @ f @ s)
    let guard_img = felix_core::check_canonical_core(
        ctx.global_typing(),
        &fa(
            s2s.clone(),
            imp(
                fa(
                    CoreType::Set,
                    imp(app(g0.clone(), b0.clone()), app(g1.clone(), app(b1.clone(), b0.clone()))),
                ),
                fa(
                    CoreType::Set,
                    imp(
                        app(g2.clone(), b0.clone()),
                        app(g3.clone(), app2(img.clone(), b1.clone(), b0.clone())),
                    ),
                ),
            ),
        ),
    )
    .unwrap();
    // `guard_h`: ∀x. g0(x) => g1(h @ x)
    let guard_h = felix_core::check_canonical_core(
        ctx.global_typing(),
        &fa(
            CoreType::Set,
            imp(app(g0.clone(), b0.clone()), app(g1.clone(), app(h.clone(), b0.clone()))),
        ),
    )
    .unwrap();
    let guard_s0 = felix_core::check_canonical_core(ctx.global_typing(), &app(g2, s0.clone())).unwrap();

    let prems = [
        SolverPremise { name: "guard_img", fact: &guard_img, source: PremiseSource::Imported },
        SolverPremise { name: "guard_h", fact: &guard_h, source: PremiseSource::Imported },
        SolverPremise { name: "guard_s0", fact: &guard_s0, source: PremiseSource::Imported },
    ];
    let round = Round {
        embedded_premises: prems.iter().map(|p| p.fact.term().clone()).collect(),
        prem_levels: vec![0; prems.len()],
        has_sine_filter: false,
        shadowed_premises: BTreeSet::new(),
        defs: Vec::new(),
        pure_macro_sources: BTreeSet::new(),
    };
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let mut credit = 0usize;
    let gidx = guarded::GuardIndex::build(&ctx, &round, &mut budget, &mut credit);

    // (a) Higher-order `guard_img` instantiated with `λx. h(x)` (β-normalizes antecedent!).
    let target_a = app(g3, app2(img, lam_s(app(h, b0.clone())), s0));
    let mut rec_a = ProofReconstructor::new(&ctx, &prems, 0, 2048);
    let pf_a = guarded::prove_guard_formula(&ctx, &target_a, 0, &gidx, 2, &mut budget, &mut credit, &mut rec_a)
        .expect("no reject")
        .expect("HO guard_img with Lam arg must prove");
    let imp_a: Vec<_> = rec_a
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    let rep_a = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imp_a,
        ctx.types(),
        ctx.hypotheses(),
        pf_a.derivation(),
    )
    .expect("replay HO guard_img");
    assert_eq!(rep_a.term(), &target_a);

    // (b) Arbitrary-`CoreType` `Forall` + direct `Imp` peeling + 1-step pushed local guard hyp:
    //     ∀f:(Set->Set). (∀x. g0(x) => g1(f @ x)) => ∀y. g0(y) => g1(f @ y)
    let target_b = fa(
        s2s,
        imp(
            fa(
                CoreType::Set,
                imp(app(g0.clone(), b0.clone()), app(g1.clone(), app(b1.clone(), b0.clone()))),
            ),
            fa(
                CoreType::Set,
                imp(app(g0.clone(), b0.clone()), app(g1, app(b1.clone(), b0.clone()))),
            ),
        ),
    );
    let mut rec_b = ProofReconstructor::new(&ctx, &prems, 0, 2048);
    let pf_b = guarded::prove_guard_formula(&ctx, &target_b, 0, &gidx, 2, &mut budget, &mut credit, &mut rec_b)
        .expect("no reject")
        .expect("pushed local quantified guard hyp must prove");
    let rep_b = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        pf_b.derivation(),
    )
    .expect("replay pushed local guard");
    assert_eq!(rep_b.term(), &target_b);

    // (c) Bounded local equality congruence (`Proper(respectful(=, <=>))` unfolded):
    //     ∀P:(Set->Prop). ∀x. g0(x) => ∀y. g0(y) => (x = y) => (P @ x <=> P @ y)
    let target_c = fa(
        s2o,
        fa(
            CoreType::Set,
            imp(
                app(g0.clone(), b0.clone()),
                fa(
                    CoreType::Set,
                    imp(
                        app(g0, b0.clone()),
                        imp(
                            eq_s(b1.clone(), b0.clone()),
                            iff(app(b2.clone(), b1), app(b2, b0)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let mut rec_c = ProofReconstructor::new(&ctx, &prems, 0, 2048);
    let pf_c = guarded::prove_guard_formula(&ctx, &target_c, 0, &gidx, 2, &mut budget, &mut credit, &mut rec_c)
        .expect("no reject")
        .expect("local equality congruence in prove_guard_formula must prove");
    let rep_c = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        pf_c.derivation(),
    )
    .expect("replay local eq congruence");
    assert_eq!(rep_c.term(), &target_c);
}

#[test]
fn projections_retain_grounded_set_slots_and_abs_fof_finish_proves_graph_typing() {
    use felix_core::{
        CoreIntrinsicTag,
        CoreType::{Prop, Set},
    };
    let s2s = CoreType::arrow(Set, Set);
    let s2s_gt = s2s.clone();
    let graph_ty = CoreType::arrow(Set, CoreType::arrow(s2s.clone(), Set));
    let bin_set_ty = CoreType::arrow(Set, CoreType::arrow(Set, Set));
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        10 => Some(graph_ty.clone()),   // graph : Set -> (Set -> Set) -> Set
        11 => Some(bin_set_ty.clone()), // funcs : Set -> Set -> Set
        12 | 13 => Some(Set),           // c3, c4 : Set
        14 | 16 => Some(s2s_gt.clone()), // f, g : Set -> Set
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let mem = |x, s| {
        T::app(
            T::app(T::Intrinsic(CoreIntrinsicTag::Member), x),
            s,
        )
    };
    let graph = |a, fun| T::app(T::app(T::Global(10), a), fun);
    let funcs = |a, b| T::app(T::app(T::Global(11), a), b);

    // Premise 0 (HO schema): ∀A:Set. ∀B:Set. ∀F:(Set->Set). (∀x. x ∈ A => F x ∈ B) => graph(A, F) ∈ funcs(A, B)
    let p0_term = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                s2s.clone(),
                T::imp(
                    T::forall(
                        Set,
                        T::imp(
                            mem(T::Bound(0), T::Bound(3)),
                            mem(T::app(T::Bound(1), T::Bound(0)), T::Bound(2)),
                        ),
                    ),
                    mem(
                        graph(T::Bound(2), T::Bound(0)),
                        funcs(T::Bound(2), T::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    // Premise 1 (FO fact): ∀x:Set. x ∈ c3 => g(f(x)) ∈ c4
    let p1_term = T::forall(
        Set,
        T::imp(
            mem(T::Bound(0), T::Global(12)),
            mem(
                T::app(T::Global(16), T::app(T::Global(14), T::Bound(0))),
                T::Global(13),
            ),
        ),
    );
    let p0 = ctx.scoped_term(&p0_term).unwrap().close().unwrap();
    let p1 = ctx.scoped_term(&p1_term).unwrap().close().unwrap();
    let lam = T::lam(Set, T::app(T::Global(16), T::app(T::Global(14), T::Bound(0))));
    let goal_term = mem(
        graph(T::Global(12), lam.clone()),
        funcs(T::Global(12), T::Global(13)),
    );
    let goal = ctx.scoped_term(&goal_term).unwrap();
    let prems = [
        SolverPremise {
            name: "graph_typing",
            fact: &p0,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gf_maps",
            fact: &p1,
            source: PremiseSource::Imported,
        },
    ];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    // 1. Verify `projections()` retains the trigger-matched `Set` slot `c3` alongside `lam`.
    let mut state = Reduction::new(&problem);
    let mut b = budget(4_096);
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state.prepare(&problem, &mut tauts, &mut b, &mut rec).unwrap();
    let rules = state.rules(&round);
    let cands = state.candidates(&round, &rules, &mut b).unwrap();
    let idx = occurrences::Index::build(
        cands.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let g_globs = BTreeSet::from([10u32, 11, 12, 13, 14, 16]);
    let g_bounds = BTreeSet::new();
    let ax = rules
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .expect("graph_typing HO axiom");
    let matches = state
        .trigger_matches(ax, &round, &cands, &g_globs, &g_bounds, Some(&idx), &mut b)
        .unwrap();
    let projs = matches.projections(ax, &cands, &mut b);
    assert!(
        !projs.is_empty(),
        "expected grounded Set-slot projection for graph(c3, lam)"
    );
    assert_eq!(
        projs[0],
        (0, vec![Some(T::Global(12)), None, Some(lam)]),
        "first projection must ground matched Set slot A=c3 and keep B quantified"
    );

    // 2. Verify `abs_fof_premise_subset` retains uninstantiated `Forall_HO` premise 0,
    //    and drops premise 0 ONLY after `instantiate` records it in `instantiated_ho_premises`.
    assert!(
        ax.has_quantified_antecedent,
        "graph_typing axiom must be classified as having a quantified antecedent"
    );
    assert!(
        projs.contains(&(0, vec![None, None, Some(T::lam(Set, T::app(T::Global(16), T::app(T::Global(14), T::Bound(0)))))])),
        "quantified-antecedent schema must also append universal proj_ungrounded fallback"
    );
    assert!(
        state.abs_fof_premise_subset(&problem).is_none(),
        "uninstantiated Forall_HO premise 0 must NOT be dropped by abs_fof_premise_subset"
    );
    state.instantiate(&round, &rules, &cands, Some(&idx), &mut b, &mut rec);
    let fo_keep = state
        .abs_fof_premise_subset(&problem)
        .expect("instantiated Forall_HO premise 0 must activate abs_fof subset");
    assert_eq!(fo_keep, vec![1]);

    // 3. Verify end-to-end `ho_reduce::run` proves the goal and kernel replay succeeds.
    let mut run_budget = budget(16_384);
    let mut run_rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut run_budget, &mut run_rec) else {
        panic!("ho_reduce must prove grounded-Set-slot graph typing");
    };
    let used = run_rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay of grounded-Set-slot proof must succeed");
    assert_eq!(replayed.term(), goal.term());
    let _ = Prop;
}

#[test]
fn eliminate_set_der_collapses_chained_set_equalities_and_shadows_premise() {
    use felix_core::CoreType::{Prop, Set};
    let s2s = CoreType::arrow(Set, Set);
    let ss2s = CoreType::arrow(Set, s2s.clone());
    let s2p = CoreType::arrow(Set, Prop);
    let ss2p = CoreType::arrow(Set, s2p.clone());
    let sss2p = CoreType::arrow(Set, ss2p.clone());
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        20 => Some(s2s.clone()),   // f : Set -> Set
        21 => Some(ss2s.clone()),  // g : Set -> Set -> Set
        22 => Some(s2p.clone()),   // P : Set -> Prop
        23 => Some(ss2p.clone()),  // Q : Set -> Set -> Prop
        24 => Some(sss2p.clone()), // R : Set -> Set -> Set -> Prop
        25 | 26 => Some(Set),      // a0, a3 : Set
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let f = |x| T::app(T::Global(20), x);
    let g = |x, y| T::app(T::app(T::Global(21), x), y);
    let p_pred = |x| T::app(T::Global(22), x);
    let q_pred = |x, y| T::app(T::app(T::Global(23), x), y);
    let r_pred = |x, y, z| T::app(T::app(T::app(T::Global(24), x), y), z);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Premise 0 (5 Set binders x0..x4, 3 chained/swapped Set equalities + 2 interleaved guards):
    // ∀x0 x1 x2 x3 x4. P(x0) => (x1 = f(x0)) => Q(x1, x3) => (g(x1, x3) = x2) => (x4 = f(x2)) => R(x0, x2, x4)
    let p0_term = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::forall(
                        Set,
                        T::imp(
                            p_pred(T::Bound(4)),
                            T::imp(
                                eq_s(T::Bound(3), f(T::Bound(4))),
                                T::imp(
                                    q_pred(T::Bound(3), T::Bound(1)),
                                    T::imp(
                                        eq_s(g(T::Bound(3), T::Bound(1)), T::Bound(2)),
                                        T::imp(
                                            eq_s(T::Bound(0), f(T::Bound(2))),
                                            r_pred(T::Bound(4), T::Bound(2), T::Bound(0)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert!(ho_der::has_set_der_candidate(&p0_term, false));

    // Cyclic definition guard: must never panic or loop!
    let cyclic = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::imp(
                        eq_s(T::Bound(3), f(T::Bound(2))),
                        T::imp(
                            eq_s(T::Bound(2), f(T::Bound(3))),
                            T::imp(
                                eq_s(T::Bound(1), f(T::Bound(0))),
                                p_pred(T::Bound(1)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let p0 = ctx.scoped_term(&p0_term).unwrap().close().unwrap();
    let p_cyc = ctx.scoped_term(&cyclic).unwrap().close().unwrap();
    let h1 = ctx.scoped_term(&p_pred(T::Global(25))).unwrap();
    let h2 = ctx
        .scoped_term(&q_pred(f(T::Global(25)), T::Global(26)))
        .unwrap();
    let work_ctx = ctx.extend_hypothesis(h1).extend_hypothesis(h2);
    let goal_term = r_pred(
        T::Global(25),
        g(f(T::Global(25)), T::Global(26)),
        f(g(f(T::Global(25)), T::Global(26))),
    );
    let goal = work_ctx.scoped_term(&goal_term).unwrap();
    let prems = [
        SolverPremise {
            name: "set_der_chain",
            fact: &p0,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "cyclic_guard",
            fact: &p_cyc,
            source: PremiseSource::Imported,
        },
    ];
    let problem = SolverProblem {
        ctx: &work_ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    // 1. Verify `prepare` runs `eliminate_set_der`, installs the 2-binder simplified lemma,
    //    shadows premise 0, and drops premise 0 from `abs_fof_premise_subset`.
    let mut state = Reduction::new(&problem);
    let mut b = budget(4_096);
    let mut rec = ProofReconstructor::new(&work_ctx, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state.prepare(&problem, &mut tauts, &mut b, &mut rec).unwrap();
    assert!(round.shadowed_premises.contains(&0));
    assert!(state.shadowed_premises.contains(&0));
    let expected_simplified = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                p_pred(T::Bound(1)),
                T::imp(
                    q_pred(f(T::Bound(1)), T::Bound(0)),
                    r_pred(
                        T::Bound(1),
                        g(f(T::Bound(1)), T::Bound(0)),
                        f(g(f(T::Bound(1)), T::Bound(0))),
                    ),
                ),
            ),
        ),
    );
    assert!(
        state.known_hyps.contains(&expected_simplified),
        "simplified 2-binder Set-DER lemma must be installed into work_ctx"
    );
    let fo_keep = state
        .abs_fof_premise_subset(&problem)
        .expect("shadowed Set-DER premise must activate subset");
    assert!(!fo_keep.contains(&0));

    // 2. Verify full `ho_reduce::run` proves the goal and kernel replay succeeds!
    let mut run_budget = budget(16_384);
    let mut run_rec = ProofReconstructor::new(&work_ctx, &prems, 0, 8_192);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut run_budget, &mut run_rec) else {
        panic!("ho_reduce with Set-DER must prove chained goal");
    };
    let used = run_rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let replayed = replay_derivation(
        work_ctx.foundation(),
        work_ctx.global_typing(),
        &imports,
        work_ctx.types(),
        work_ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay of Set-DER proof must succeed");
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn projections_rem_set_nones_zero_complete_ground_keeps_ungrounded_projection_and_replays() {
    use felix_core::CoreType::Set;
    let s2s = CoreType::arrow(Set, Set);
    let s2s_gt = s2s.clone();
    let app_ty = CoreType::arrow(Set, CoreType::arrow(s2s.clone(), Set));
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        30 => Some(app_ty.clone()), // op : Set -> (Set -> Set) -> Set
        31 => Some(s2s_gt.clone()), // f : Set -> Set
        32 | 33 => Some(Set),       // a, b : Set
        34 => Some(s2s_gt.clone()), // tag : Set -> Set
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let op = |a, fun| T::app(T::app(T::Global(30), a), fun);
    let f = |x| T::app(T::Global(31), x);
    let tag = |x| T::app(T::Global(34), x);
    let eq_s = |x, y| T::eq_term(Set, x, y);

    // Premise 0: ∀A:Set. ∀F:(Set->Set). op(A, F) = F(A)  (models Sep/Repl/graph_apply where
    // the trigger `op(A, F)` binds ALL `Set` slots so `rem_set_nones == 0` AND `complete_ground == true`).
    let p0_term = T::forall(
        Set,
        T::forall(
            s2s.clone(),
            eq_s(op(T::Bound(1), T::Bound(0)), T::app(T::Bound(0), T::Bound(1))),
        ),
    );
    // Premise 1: a = b; use η-normal `lam = λx. f(f(x))` so `beta_norm(lam) == lam`.
    let lam = T::lam(Set, f(f(T::Bound(0))));
    let p1_term = eq_s(T::Global(32), T::Global(33));
    let p0 = ctx.scoped_term(&p0_term).unwrap().close().unwrap();
    let p1 = ctx.scoped_term(&p1_term).unwrap().close().unwrap();
    let h_seen = ctx.scoped_term(&eq_s(op(T::Global(32), lam.clone()), tag(T::Global(32)))).unwrap();
    let work_ctx = ctx.extend_hypothesis(h_seen);
    // Goal uses `op(b, lam) = f(f(a))` (with `a = b` and `op(a, lam)` triggering complete_ground).
    let goal_term = eq_s(op(T::Global(33), lam.clone()), f(f(T::Global(32))));
    let goal = work_ctx.scoped_term(&goal_term).unwrap();
    let prems = [
        SolverPremise {
            name: "op_char",
            fact: &p0,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "a_eq_b",
            fact: &p1,
            source: PremiseSource::Imported,
        },
    ];
    let problem = SolverProblem {
        ctx: &work_ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    let mut state = Reduction::new(&problem);
    let mut b = budget(4_096);
    let mut rec = ProofReconstructor::new(&work_ctx, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state.prepare(&problem, &mut tauts, &mut b, &mut rec).unwrap();
    let rules = state.rules(&round);
    let cands = state.candidates(&round, &rules, &mut b).unwrap();
    let idx = occurrences::Index::build(
        cands.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let g_globs = BTreeSet::from([30u32, 31, 32, 33, 34]);
    let g_bounds = BTreeSet::new();
    let ax = rules
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .expect("op_char HO axiom");
    let matches = state
        .trigger_matches(ax, &round, &cands, &g_globs, &g_bounds, Some(&idx), &mut b)
        .unwrap();
    assert!(matches.complete_ground);
    let projs = matches.projections(ax, &cands, &mut b);
    assert!(
        projs.contains(&(0, vec![None, Some(lam.clone())])),
        "rem_set_nones == 0 with complete_ground == true must still emit universal ∀A:Set projection, got {projs:?}"
    );

    let mut run_budget = budget(16_384);
    let mut run_rec = ProofReconstructor::new(&work_ctx, &prems, 0, 8_192);
    let EngineResult::Proved { proof, .. } = run(&problem, &mut run_budget, &mut run_rec) else {
        panic!("ho_reduce must prove goal using ungrounded universal projection");
    };
    let used = run_rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let replayed = replay_derivation(
        work_ctx.foundation(),
        work_ctx.global_typing(),
        &imports,
        work_ctx.types(),
        work_ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay must succeed");
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn set_der_large_rhs_occ_le_2_and_goal_split_root_set_der_replays() {
    use felix_core::CoreType::{Prop, Set};
    let s2s = CoreType::arrow(Set, Set);
    let ss2s = CoreType::arrow(Set, s2s.clone());
    let s2p = CoreType::arrow(Set, Prop);
    let ss2p = CoreType::arrow(Set, s2p.clone());
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        40 => Some(s2s.clone()),  // f : Set -> Set
        41 => Some(ss2s.clone()), // g : Set -> Set -> Set
        42 => Some(s2p.clone()),  // P : Set -> Prop
        43 => Some(ss2p.clone()), // Q : Set -> Set -> Prop
        44 => Some(ss2p.clone()), // R : Set -> Set -> Prop
        45 => Some(Set),          // c0 : Set
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let f = |x| T::app(T::Global(40), x);
    let g = |x, y| T::app(T::app(T::Global(41), x), y);
    let p_pred = |x| T::app(T::Global(42), x);
    let q_pred = |x, y| T::app(T::app(T::Global(43), x), y);
    let r_pred = |x, y| T::app(T::app(T::Global(44), x), y);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Build a > 256 and <= 1024 node expression `big(x)` (~300 nodes via 100 nested `g(f(t), x)`).
    let make_big = |x: T| {
        let mut t = f(x.clone());
        for _ in 0..60 {
            t = g(f(t), x.clone());
        }
        t
    };
    let big_b3 = make_big(T::Bound(3));
    let sz_big = term_size_bounded(&big_b3, 1_100);
    assert!(
        (257..=1_024).contains(&sz_big),
        "expected big RHS in 257..=1024 nodes, got {sz_big}"
    );

    // Premise 0 (4 Set binders x0..x3):
    // ∀x0 x1 x2 x3. P(x0) => (x1 = big(x0)) => (x2 = f(x0)) => (x3 = g(x2, x2)) => (Q(x1, x3) ∧ R(x1, x3))
    // Note `x1` occurs TWICE (`occ == 2`) with a > 256 node RHS (`<= 1024`).
    let p0_term = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::imp(
                        p_pred(T::Bound(3)),
                        T::imp(
                            eq_s(T::Bound(2), big_b3),
                            T::imp(
                                eq_s(T::Bound(1), f(T::Bound(3))),
                                T::imp(
                                    eq_s(T::Bound(0), g(T::Bound(1), T::Bound(1))),
                                    T::and(
                                        q_pred(T::Bound(2), T::Bound(0)),
                                        r_pred(T::Bound(2), T::Bound(0)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let p0 = ctx.scoped_term(&p0_term).unwrap().close().unwrap();
    let h0 = ctx.scoped_term(&p_pred(T::Global(45))).unwrap();
    let work_ctx = ctx.extend_hypothesis(h0);
    let big_c0 = make_big(T::Global(45));
    let x3_c0 = g(f(T::Global(45)), f(T::Global(45)));
    let goal_term = T::and(
        q_pred(big_c0.clone(), x3_c0.clone()),
        r_pred(big_c0, x3_c0),
    );
    let goal = work_ctx.scoped_term(&goal_term).unwrap();
    let prems = [SolverPremise {
        name: "large_set_der",
        fact: &p0,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &work_ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    // 1. Verify `apply_root_set_der` eliminates the > 256 node occ==2 variable in Tier-3
    //    (while Tier-2 keeps the conservative <= 256 cap) and shadows prem 0.
    let mut b_der_t2 = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec_der_t2 = ProofReconstructor::new(&work_ctx, &prems, 0, 8_192);
    assert!(
        ho_der::apply_root_set_der(&work_ctx, &prems, &mut b_der_t2, &mut rec_der_t2).is_some(),
        "Tier-2 still eliminates compact x2/x3 while leaving > 256-node x1 as binder"
    );
    let mut b_der = BudgetTracker::new_tier3(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec_der = ProofReconstructor::new(&work_ctx, &prems, 0, 8_192);
    let (der_ctx, cuts, kept) =
        ho_der::apply_root_set_der(&work_ctx, &prems, &mut b_der, &mut rec_der)
            .expect("Tier-3 apply_root_set_der must handle occ <= 2 RHS in 257..=1024 nodes");
    assert_eq!(cuts.len(), 1);
    assert!(kept.is_empty());
    assert_eq!(der_ctx.hypotheses().len(), work_ctx.hypotheses().len() + 1);
    // In Tier-3, x1 (large RHS) was also eliminated so only 1 binder (x0) remains.
    assert!(
        matches!(
            cuts[0].0.term(),
            T::Forall(Set, body) if !matches!(body.as_ref(), T::Forall(..))
        ),
        "Tier-3 Set-DER should collapse all 3 definitional binders (x1, x2, x3) down to 1 binder"
    );

    // 2. Verify Tier-3 `goal_split::run` applies root Set-DER once and proves both conjuncts cleanly.
    let mut b_gs = BudgetTracker::new_tier3(SolverBudget {
        max_work: 16_384,
        ..Default::default()
    });
    let mut rec_gs = ProofReconstructor::new(&work_ctx, &prems, 0, 16_384);
    let EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&problem, &mut b_gs, &mut rec_gs)
    else {
        panic!("goal_split with root Set-DER must prove multi-conjunct goal");
    };
    let used = rec_gs.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let replayed = replay_derivation(
        work_ctx.foundation(),
        work_ctx.global_typing(),
        &imports,
        work_ctx.types(),
        work_ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay of goal_split root Set-DER proof must succeed");
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn bug_d_non_quant_ant_rem_set_nones_gt_zero_emits_ungrounded_and_compact_progress_runs_front() {
    use felix_core::{
        CoreIntrinsicTag,
        CoreType::{Prop, Set},
    };
    let s2s = CoreType::arrow(Set, Set);
    let s2s_gt = s2s.clone();
    let repl_ty = CoreType::arrow(Set, CoreType::arrow(s2s.clone(), Set));
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        50 => Some(repl_ty.clone()), // repl : Set -> (Set -> Set) -> Set
        51 => Some(s2s_gt.clone()),  // f : Set -> Set
        52 | 53 | 54 => Some(Set),   // a, b, y : Set
        55 => Some(CoreType::arrow(Set, Prop)), // P : Set -> Prop
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let mem = |x, s| T::app(T::app(T::Intrinsic(CoreIntrinsicTag::Member), x), s);
    let repl = |a, fun| T::app(T::app(T::Global(50), a), fun);
    let f = |x| T::app(T::Global(51), x);
    let eq_s = |x, y| T::eq_term(Set, x, y);

    // 1. ReplacementCharacteristic-like 3-slot axiom `[Set_0, Set_1, (Set->Set)_2]`:
    //    `∀A:Set. ∀y:Set. ∀F:(Set->Set). (y ∈ repl(A, F)) <=> (∃x:Set. x ∈ A ∧ y = F x)`
    //    Notice trigger `repl(A, F)` binds A (`Set_0`) and F (`(Set->Set)_2`), leaving `y` (`Set_1`)
    //    unbound -> `rem_set_nones == 1 > 0`! Because `has_quantified_antecedent == false`,
    //    `projections()` MUST emit `(0, [None, None, Some(lam)])` (`proj_ungrounded`)!
    let p0_term = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                s2s.clone(),
                T::eq_term(
                    Prop,
                    mem(T::Bound(1), repl(T::Bound(2), T::Bound(0))),
                    T::exists(
                        Set,
                        T::and(
                            mem(T::Bound(0), T::Bound(3)),
                            eq_s(T::Bound(2), T::app(T::Bound(1), T::Bound(0))),
                        ),
                    ),
                ),
            ),
        ),
    );
    let lam = T::lam(Set, f(f(T::Bound(0))));
    let p0 = ctx.scoped_term(&p0_term).unwrap().close().unwrap();
    let h_eq = ctx.scoped_term(&eq_s(T::Global(52), T::Global(53))).unwrap();
    let h_mem = ctx.scoped_term(&mem(T::Global(54), T::Global(52))).unwrap();
    let h_seen = ctx
        .scoped_term(&T::app(T::Global(55), repl(T::Global(52), lam.clone())))
        .unwrap();
    let work_ctx = ctx
        .extend_hypothesis(h_eq)
        .extend_hypothesis(h_mem)
        .extend_hypothesis(h_seen);
    let goal_term = mem(f(f(T::Global(54))), repl(T::Global(53), lam.clone()));
    let goal = work_ctx.scoped_term(&goal_term).unwrap();
    let prems = [SolverPremise {
        name: "repl_char",
        fact: &p0,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &work_ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };

    let mut state = Reduction::new(&problem);
    let mut b = budget(4_096);
    let mut rec = ProofReconstructor::new(&work_ctx, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state.prepare(&problem, &mut tauts, &mut b, &mut rec).unwrap();
    let rules = state.rules(&round);
    let cands = state.candidates(&round, &rules, &mut b).unwrap();
    let idx = occurrences::Index::build(
        cands.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let g_globs = BTreeSet::from([50u32, 51, 52, 53, 54, 55]);
    let g_bounds = BTreeSet::new();
    let ax = rules
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .expect("repl_char HO axiom");
    assert!(
        !ax.has_quantified_antecedent,
        "ReplacementCharacteristic-like Eq(Prop) axiom must have has_quantified_antecedent == false"
    );
    let matches = state
        .trigger_matches(ax, &round, &cands, &g_globs, &g_bounds, Some(&idx), &mut b)
        .unwrap();
    let projs = matches.projections(ax, &cands, &mut b);
    assert_eq!(
        projs.first(),
        Some(&(0, vec![None, None, Some(lam.clone())])),
        "non-quantified-antecedent axiom with rem_set_nones==1 must emit universal proj_ungrounded first"
    );

    // 2. Verify `Compact` profile STILL runs `direct`/`congruence` in `finish.rs` when
    //    `ho_reduce` progressed (e.g. unfolding a lambda def directly onto a matching hypothesis).
    let def_term = T::eq_term(s2s.clone(), T::Global(51), T::lam(Set, T::Bound(0)));
    let def_fact = ctx.scoped_term(&def_term).unwrap().close().unwrap();
    let h_id = ctx.scoped_term(&T::app(T::Global(55), T::Global(52))).unwrap();
    let c_ctx = ctx.extend_hypothesis(h_id);
    let c_goal = c_ctx.scoped_term(&T::app(T::Global(55), f(T::Global(52)))).unwrap();
    let c_prems = [SolverPremise {
        name: "f_is_id",
        fact: &def_fact,
        source: PremiseSource::Imported,
    }];
    let c_prob = SolverProblem {
        ctx: &c_ctx,
        goal: &c_goal,
        premises: &c_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_cmp = budget(4_096);
    b_cmp.profile = crate::engines::SearchProfile::Compact;
    let mut rec_cmp = ProofReconstructor::new(&c_ctx, &c_prems, 0, 2_048);
    let EngineResult::Proved {
        proof,
        clauses_generated,
        ..
    } = run_after_front(&c_prob, &mut b_cmp, &mut rec_cmp)
    else {
        panic!("Compact ho_reduce after unfolding must still run direct/congruence");
    };
    assert_eq!(
        clauses_generated, 0,
        "after unfolding under Compact, direct must close in 0 clauses"
    );
    let used = rec_cmp.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| c_prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        c_ctx.foundation(),
        c_ctx.global_typing(),
        &imports,
        c_ctx.types(),
        c_ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay must succeed");
    assert_eq!(rep.term(), c_goal.term());
}

#[test]
fn bug_b_set_der_size_non_explosion_guard_and_tier1_goal_split_preserve_original_premise() {
    use felix_core::CoreType::{Prop, Set};
    let s2s = CoreType::arrow(Set, Set);
    let ss2s = CoreType::arrow(Set, s2s.clone());
    let s2p = CoreType::arrow(Set, Prop);
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        60 => Some(s2s.clone()),  // f : Set -> Set
        61 => Some(ss2s.clone()), // g : Set -> Set -> Set
        62 => Some(s2p.clone()),  // P : Set -> Prop
        63 => Some(Set),          // c0 : Set
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let f = |x| T::app(T::Global(60), x);
    let g = |x, y| T::app(T::app(T::Global(61), x), y);
    let p_pred = |x| T::app(T::Global(62), x);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Construct a cascading 4-binder Set-DER premise where x1 = g(x0,x0), x2 = g(x1,x1),
    // x3 = g(x2,x2) and conclusion repeats x3 6 times (so eliminating x1..x3 explodes > 2x + 64!).
    let mut big_concl = p_pred(T::Bound(0));
    for _ in 0..10 {
        big_concl = T::and(p_pred(T::Bound(0)), big_concl);
    }
    let exploding = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::imp(
                        eq_s(T::Bound(2), g(f(T::Bound(3)), f(T::Bound(3)))),
                        T::imp(
                            eq_s(T::Bound(1), g(T::Bound(2), T::Bound(2))),
                            T::imp(eq_s(T::Bound(0), g(T::Bound(1), T::Bound(1))), big_concl),
                        ),
                    ),
                ),
            ),
        ),
    );
    let p_exp = ctx.scoped_term(&exploding).unwrap().close().unwrap();
    let prems = [SolverPremise {
        name: "exploding_set_der",
        fact: &p_exp,
        source: PremiseSource::Imported,
    }];
    let mut b_t3 = BudgetTracker::new_tier3(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
    assert!(
        ho_der::apply_root_set_der(&ctx, &prems, &mut b_t3, &mut rec).is_none(),
        "Set-DER 2x+64 non-explosion guard must reject exploding substitutions and not shadow prem[0]"
    );
    assert!(
        rec.used_premises_slice().is_empty(),
        "rejected Set-DER must leave reconstructor untouched"
    );

    // Also verify pure-FO (`higher == false`) Set-DER premise is NEVER routed to `ho_reduce`!
    let goal = ctx.scoped_term(&p_pred(T::Global(63))).unwrap();
    let fo_prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(has_set_der_premise(&fo_prob, false));
    for tier2 in [false, true] {
        let pass =
            crate::strategy::Pass::select_view_classified(&fo_prob, tier2, Some(false), Some(false));
        assert_ne!(
            pass.name, ENGINE_NAME,
            "pure-FO Set-DER problem must NEVER be routed to ho_reduce (tier2={tier2})"
        );
    }

    // Verify `tier3` threading in `has_set_der_candidate` and post-substitution `occ` handling:
    // 1. A 4-binder premise whose only 2 definitional RHSs are `854..=1024` nodes with
    //    `occ == 2` (`sz * 3 > 2560`, multi-use) returns `false` for `tier3 = false`
    //    and `true` for `tier3 = true` (`#45` polish + R40A product-bounded `Set-DER`).
    let mut med = f(T::Bound(3));
    for _ in 0..150 {
        med = g(f(med), T::Bound(3));
    }
    assert!(term_size_bounded(&med, 1_100) > 853 && term_size_bounded(&med, 1_100) <= 1_024);
    let t3_only_der = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::imp(
                        eq_s(T::Bound(2), med.clone()),
                        T::imp(
                            eq_s(T::Bound(1), med),
                            T::and(
                                T::and(p_pred(T::Bound(2)), p_pred(T::Bound(2))),
                                T::and(p_pred(T::Bound(1)), p_pred(T::Bound(1))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert!(
        !ho_der::has_set_der_candidate(&t3_only_der, false),
        "Tier-2 has_set_der_candidate must reject multi-use (occ >= 2) > 256-node RHSs"
    );
    assert!(
        ho_der::has_set_der_candidate(&t3_only_der, true),
        "Tier-3 has_set_der_candidate must accept <= 1024-node RHSs"
    );

    // 2. A small (`<= 48` node) witness `x2 = g(x1, x1)`
    //    occurring `>= 4` times whose post-substitution size grows into `49..=256` after
    //    `x1 = ...` MUST still be eliminated in Tier-2!
    let mut medium_x1 = f(T::Bound(3));
    for _ in 0..8 {
        medium_x1 = g(f(medium_x1), T::Bound(3));
    }
    let sz_m1 = term_size_bounded(&medium_x1, 300);
    assert!((30..=100).contains(&sz_m1));
    let mut conjs = p_pred(T::Bound(1));
    for _ in 0..4 {
        conjs = T::and(p_pred(T::Bound(1)), conjs);
    }
    let chained_occ4 = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::imp(
                        eq_s(T::Bound(2), medium_x1),
                        T::imp(eq_s(T::Bound(1), g(T::Bound(2), T::Bound(2))), conjs),
                    ),
                ),
            ),
        ),
    );
    let p_occ4 = ctx.scoped_term(&chained_occ4).unwrap().close().unwrap();
    let occ4_prems = [SolverPremise {
        name: "chained_occ4",
        fact: &p_occ4,
        source: PremiseSource::Imported,
    }];
    let occ4_prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &occ4_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut state = Reduction::new(&occ4_prob);
    let mut b_t2 = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec_t2 = ProofReconstructor::new(&ctx, &occ4_prems, 0, 8_192);
    let mut tauts = None;
    let round = state
        .prepare(&occ4_prob, &mut tauts, &mut b_t2, &mut rec_t2)
        .unwrap();
    assert!(
        round.shadowed_premises.contains(&0),
        "small witness growing into 49..=256 with occ >= 4 must still eliminate in Tier-2"
    );
}

#[test]
fn r381_nested_local_env_d_projection_compact_grounded_only_and_goal_connected_bounds() {
    use felix_core::{
        CoreIntrinsicTag,
        CoreType::{Prop, Set},
    };
    let s2s = CoreType::arrow(Set, Set);
    let s2s_gt = s2s.clone();
    let graph_ty = CoreType::arrow(Set, CoreType::arrow(s2s.clone(), Set));
    let bin_set_ty = CoreType::arrow(Set, CoreType::arrow(Set, Set));
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        70 => Some(graph_ty.clone()),   // graph : Set -> (Set -> Set) -> Set
        71 => Some(bin_set_ty.clone()), // funcs : Set -> Set -> Set
        72 => Some(s2s_gt.clone()),     // f : Set -> Set
        73 => Some(bin_set_ty.clone()), // apply : Set -> Set -> Set
        74 => Some(Set),                // R : Set
        75 => Some(CoreType::arrow(Set, Prop)), // P : Set -> Prop
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let mem = |x, s| T::app(T::app(T::Intrinsic(CoreIntrinsicTag::Member), x), s);
    let graph = |a, fun| T::app(T::app(T::Global(70), a), fun);
    let funcs = |a, b| T::app(T::app(T::Global(71), a), b);
    let f = |x| T::app(T::Global(72), x);
    let apply = |a, b| T::app(T::app(T::Global(73), a), b);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Quantified-antecedent schema `graph_typing`:
    // ∀A:Set. ∀B:Set. ∀F:(Set->Set). (∀x. x ∈ A => F x ∈ B) => graph(A, F) ∈ funcs(A, B)
    let p0_term = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                s2s.clone(),
                T::imp(
                    T::forall(
                        Set,
                        T::imp(
                            mem(T::Bound(0), T::Bound(3)),
                            mem(T::app(T::Bound(1), T::Bound(0)), T::Bound(2)),
                        ),
                    ),
                    mem(
                        graph(T::Bound(2), T::Bound(0)),
                        funcs(T::Bound(2), T::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    let p0 = root.scoped_term(&p0_term).unwrap().close().unwrap();

    // 1. Nested local `graph(funcs(c0, R), λv. graph(c0, λi. apply(v, i)))`:
    //    `env_d == 0` outer match AND `env_d == 1` local inner match (`!complete_ground`).
    //    Verify:
    //    (a) `projections()` emits BOTH the closed `(0, ...)` outer projection AND the
    //        parameterized `(1, ...)` local inner projection!
    //    (b) Under `Compact`, quantified-antecedent `rem_set_nones > 0` emits ONLY `proj_grounded`
    //        (NO `proj_ungrounded` Skolem doubling).
    let ctx_n = root.extend_binder(Set); // Bound(0) = c0
    // Use η-normal inner body `apply(f(i), v)` so `beta_norm(inner_lam) == inner_lam`.
    let inner_lam = T::lam(Set, apply(f(T::Bound(0)), T::Bound(1)));
    let inner_graph = graph(T::Bound(1), inner_lam.clone());
    let outer_lam = T::lam(Set, inner_graph);
    let outer_graph = graph(funcs(T::Bound(0), T::Global(74)), outer_lam.clone());
    let h_nested = ctx_n
        .scoped_term(&T::app(T::Global(75), outer_graph))
        .unwrap();
    let ctx_n = ctx_n.extend_hypothesis(h_nested);
    let g_n = ctx_n
        .scoped_term(&T::app(T::Global(75), T::Global(74)))
        .unwrap();
    let prems = [SolverPremise {
        name: "graph_typing",
        fact: &p0,
        source: PremiseSource::Imported,
    }];
    let prob_n = SolverProblem {
        ctx: &ctx_n,
        goal: &g_n,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut state = Reduction::new(&prob_n);
    let mut b_cmp = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    b_cmp.profile = crate::engines::SearchProfile::Compact;
    let mut rec = ProofReconstructor::new(&ctx_n, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state
        .prepare(&prob_n, &mut tauts, &mut b_cmp, &mut rec)
        .unwrap();
    let rules = state.rules(&round);
    let cands = state.candidates(&round, &rules, &mut b_cmp).unwrap();
    let idx = occurrences::Index::build(
        cands.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let ax = rules
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .unwrap();
    let g_globs = BTreeSet::from([74u32, 75]);
    let g_bounds = BTreeSet::new();
    let matches = state
        .trigger_matches(ax, &round, &cands, &g_globs, &g_bounds, Some(&idx), &mut b_cmp)
        .unwrap();
    assert!(!matches.complete_ground);
    let projs_cmp = matches.projections(ax, &cands, &mut b_cmp);
    assert!(
        projs_cmp.contains(&(0, vec![Some(funcs(T::Bound(0), T::Global(74))), None, Some(outer_lam.clone())])),
        "outer env_d=0 grounded projection must be emitted"
    );
    assert!(
        projs_cmp.contains(&(1, vec![Some(T::Bound(1)), None, Some(inner_lam)])),
        "nested local env_d=1 parameterized projection must ALSO be emitted alongside env_d=0"
    );
    assert!(
        !projs_cmp.contains(&(0, vec![None, None, Some(outer_lam.clone())])),
        "Compact profile must NOT double clauses with proj_ungrounded on quantified-antecedent schema"
    );
    let mut b_opq = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    b_opq.profile = crate::engines::SearchProfile::Opaque;
    let projs_opq = matches.projections(ax, &cands, &mut b_opq);
    assert!(
        !projs_opq.contains(&(0, vec![None, None, Some(outer_lam)])),
        "Opaque profile must also avoid doubling clauses with proj_ungrounded on quantified-antecedent schema"
    );

    // 2. 2-hop `goal_connected_bounds` ranking:
    //    4 Set binders: Bound(3)=c_unrelated, Bound(2)=c_target, Bound(1)=c_mid, Bound(0)=c_goal.
    //    Local hyps: c_goal = f(c_mid), c_mid = f(c_target),
    //      small unrelated graph(c_unrelated, λx. apply(x, R)) (touches generic global `apply`),
    //      larger goal-connected graph(c_target, λx. apply(f(f(x)), c_target)).
    //    Goal mentions c_goal and `apply`: goal-connected `c_target` match MUST rank ahead of
    //    the smaller unrelated `c_unrelated` match!
    let ctx_b = root
        .extend_binder(Set) // Bound(3) = c_unrelated
        .extend_binder(Set) // Bound(2) = c_target
        .extend_binder(Set) // Bound(1) = c_mid
        .extend_binder(Set); // Bound(0) = c_goal
    let lam_unrel = T::lam(Set, apply(T::Bound(0), T::Global(74)));
    let lam_conn = T::lam(Set, apply(f(f(T::Bound(0))), T::Bound(3))); // Bound(3) under lam = Bound(2) = c_target
    let h1 = ctx_b
        .scoped_term(&eq_s(T::Bound(0), f(T::Bound(1))))
        .unwrap();
    let h2 = ctx_b
        .scoped_term(&eq_s(T::Bound(1), f(T::Bound(2))))
        .unwrap();
    let h3 = ctx_b
        .scoped_term(&T::app(T::Global(75), graph(T::Bound(3), lam_unrel)))
        .unwrap();
    let h4 = ctx_b
        .scoped_term(&T::app(
            T::Global(75),
            graph(T::Bound(2), lam_conn.clone()),
        ))
        .unwrap();
    let ctx_b = ctx_b
        .extend_hypothesis(h1)
        .extend_hypothesis(h2)
        .extend_hypothesis(h3)
        .extend_hypothesis(h4);
    let goal_b = ctx_b
        .scoped_term(&T::app(T::Global(75), apply(T::Bound(0), T::Global(74))))
        .unwrap();
    let prob_b = SolverProblem {
        ctx: &ctx_b,
        goal: &goal_b,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut state_b = Reduction::new(&prob_b);
    let mut b2 = budget(4_096);
    let mut rec_b = ProofReconstructor::new(&ctx_b, &prems, 0, 4_096);
    let mut tauts_b = None;
    let round_b = state_b
        .prepare(&prob_b, &mut tauts_b, &mut b2, &mut rec_b)
        .unwrap();
    let rules_b = state_b.rules(&round_b);
    let cands_b = state_b.candidates(&round_b, &rules_b, &mut b2).unwrap();
    let idx_b = occurrences::Index::build(
        cands_b.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let ax_b = rules_b
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .unwrap();
    let g_globs_b = BTreeSet::from([73u32, 74, 75]);
    let connected_bounds =
        instantiate::goal_connected_bounds(&state_b.work_ctx, state_b.work_goal.term());
    assert!(
        connected_bounds.contains(&0)
            && connected_bounds.contains(&1)
            && connected_bounds.contains(&2)
            && !connected_bounds.contains(&3),
        "2-hop goal_connected_bounds must include c_goal(0), c_mid(1), c_target(2) and exclude c_unrelated(3), got {connected_bounds:?}"
    );
    let matches_b = state_b
        .trigger_matches(
            ax_b,
            &round_b,
            &cands_b,
            &g_globs_b,
            &connected_bounds,
            Some(&idx_b),
            &mut b2,
        )
        .unwrap();
    let projs_b = matches_b.projections(ax_b, &cands_b, &mut b2);
    assert_eq!(
        projs_b.first(),
        Some(&(0, vec![Some(T::Bound(2)), None, Some(lam_conn)])),
        "2-hop goal-connected graph must rank #1 ahead of smaller unrelated graph sharing generic `apply`"
    );
}

#[test]
fn r40a_set_der_zero_growth_single_use_and_tier3_product_bound_replay() {
    use CoreType::Set;
    let s2s = CoreType::arrow(Set, Set);
    let ss2s = CoreType::arrow(Set, s2s.clone());
    let s2p = CoreType::arrow(Set, CoreType::Prop);
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        1 => Some(Set),
        2 => Some(s2s.clone()),
        3 => Some(ss2s.clone()),
        4 => Some(s2p.clone()),
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let f = |x| T::app(T::Global(2), x);
    let op = |a, b| T::app(T::app(T::Global(3), a), b);
    let p = |x| T::app(T::Global(4), x);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Build a medium-large RHS (~480 nodes: 257..=1024) referencing outer `Bound(3)` (slot 0).
    let mut big_rhs = T::Bound(3);
    for _ in 0..80 {
        big_rhs = op(f(big_rhs), T::Global(1));
    }
    let big_sz = term_size_bounded(&big_rhs, 1025);
    assert!(
        big_sz > 256 && big_sz <= 600,
        "expected RHS size in (256, 600], got {big_sz}"
    );

    // 1. Single-use (`occ == 1`) zero-growth rule in Tier-2 (`tier3 == false`):
    //    ∀a b c d:Set. (b = big_rhs(a)) => (c = f(a)) => (d = f(c)) => P(op(b, d))
    let f_single = T::forall(
        Set, // a = Bound(3)
        T::forall(
            Set, // b = Bound(2), occ == 1
            T::forall(
                Set, // c = Bound(1)
                T::forall(
                    Set, // d = Bound(0)
                    T::imp(
                        eq_s(T::Bound(2), big_rhs.clone()),
                        T::imp(
                            eq_s(T::Bound(1), f(T::Bound(3))),
                            T::imp(
                                eq_s(T::Bound(0), f(T::Bound(1))),
                                p(op(T::Bound(2), T::Bound(0))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert!(
        ho_der::has_set_der_candidate(&f_single, false),
        "single-use occ<=1 RHS in 257..=1024 must qualify for Set-DER in Tier-2"
    );
    let p_single = root.scoped_term(&f_single).unwrap().close().unwrap();
    let goal_single_t = T::forall(
        Set,
        p(op(
            // big_rhs with Bound(3) replaced by Bound(0)
            {
                let mut r = T::Bound(0);
                for _ in 0..80 {
                    r = op(f(r), T::Global(1));
                }
                r
            },
            f(f(T::Bound(0))),
        )),
    );
    let goal_single = root.scoped_term(&goal_single_t).unwrap();
    let prems_single = [SolverPremise {
        name: "single_use_der",
        fact: &p_single,
        source: PremiseSource::Imported,
    }];
    let prob_single = SolverProblem {
        ctx: &root,
        goal: &goal_single,
        premises: &prems_single,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_t2 = BudgetTracker::new_tier2(SolverBudget {
        max_work: 8_192,
        ..Default::default()
    });
    let mut rec_s = ProofReconstructor::new(&root, &prems_single, 0, 8_192);
    let EngineResult::Proved { proof: pf_s, .. } = run(&prob_single, &mut b_t2, &mut rec_s) else {
        panic!("Tier-2 ho_reduce must eliminate single-use occ<=1 300-node Set-DER and prove");
    };
    let used = rec_s.into_used_premises();
    let imports: Vec<_> = used
        .iter()
        .map(|&i| prems_single[i].fact.clone())
        .collect();
    let replayed = replay_derivation(
        root.foundation(),
        root.global_typing(),
        &imports,
        root.types(),
        root.hypotheses(),
        pf_s.derivation(),
    )
    .expect("kernel replay must succeed");
    assert_eq!(replayed.term(), goal_single.term());

    // 2. Product-bounded triple-use (`occ == 3`, `big_sz * 3 <= 2560`, `big_sz > 256`) is
    //    restricted strictly to Tier-3 (`tier3 == true`) so Tier-2 `apply_root_set_der`
    //    avoids large reconstruction costs.
    let f_triple = T::forall(
        Set, // a = Bound(3)
        T::forall(
            Set, // b = Bound(2), occ == 3 in conclusion
            T::forall(
                Set, // c = Bound(1), occ == 3 in conclusion
                T::forall(
                    Set, // d = Bound(0)
                    T::imp(
                        eq_s(T::Bound(2), big_rhs.clone()),
                        T::imp(
                            eq_s(T::Bound(1), big_rhs),
                            p(op(
                                op(T::Bound(2), T::Bound(2)),
                                op(T::Bound(2), op(T::Bound(1), op(T::Bound(1), T::Bound(1)))),
                            )),
                        ),
                    ),
                ),
            ),
        ),
    );
    assert!(
        !ho_der::has_set_der_candidate(&f_triple, false),
        "Tier-2 has_set_der_candidate must reject multi-use occ==3 > 256-node RHS"
    );
    assert!(
        ho_der::has_set_der_candidate(&f_triple, true),
        "Tier-3 has_set_der_candidate must accept product-bounded occ==3 RHS (sz*3 <= 2560)"
    );
}

#[test]
fn r40a_projections_retains_non_local_premise_env_d_alongside_local_env_d0() {
    use CoreType::Set;
    let s2s = CoreType::arrow(Set, Set);
    let ss2s = CoreType::arrow(Set, s2s.clone());
    let s2p = CoreType::arrow(Set, CoreType::Prop);
    let graph_ty = CoreType::arrow(Set, CoreType::arrow(s2s.clone(), Set));
    let s2s_ty = s2s.clone();
    let s2s_def_ty = s2s.clone();
    let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
        70 => Some(graph_ty.clone()),   // graph : Set -> (Set -> Set) -> Set
        71 => Some(ss2s.clone()),       // funcs / apply : Set -> Set -> Set
        72 => Some(s2s_ty.clone()),     // f : Set -> Set
        73 => Some(Set),                // c_const : Set
        74 => Some(s2p.clone()),        // Q : Set -> Prop
        75 | 76 => Some(s2s_def_ty.clone()), // relevant_def, unrelated_def : Set -> Set
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let graph = |a, fun| T::app(T::app(T::Global(70), a), fun);
    let apply = |a, b| T::app(T::app(T::Global(71), a), b);
    let f = |x| T::app(T::Global(72), x);
    let q = |x| T::app(T::Global(74), x);
    let rel_def = |x| T::app(T::Global(75), x);
    let unrel_def = |x| T::app(T::Global(76), x);
    let eq_s = |a, b| T::eq_term(Set, a, b);

    // Premise 0: `∀A:Set. ∀B:Set. ∀F:(Set->Set). Q(graph(A, F)) => Q(B)` (3-slot mixed HO axiom
    // with trigger `graph(A, F)` leaving `B` unbound -> `!complete_ground`, `graph_apply` shape).
    let p0_t = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                s2s,
                T::imp(q(graph(T::Bound(2), T::Bound(0))), q(T::Bound(1))),
            ),
        ),
    );
    let p0 = root.scoped_term(&p0_t).unwrap().close().unwrap();

    // Premise 1 (relevant `EqDef` defining premise, `env_d == 1`):
    //   `∀u:Set. rel_def(u) = graph(u, λi. apply(f(i), u))` (head `Global(75)` appears in local hyp).
    let prem_inner_lam = T::lam(Set, apply(f(T::Bound(0)), T::Bound(1)));
    let p1_t = T::forall(
        Set,
        eq_s(rel_def(T::Bound(0)), graph(T::Bound(0), prem_inner_lam.clone())),
    );
    let p1 = root.scoped_term(&p1_t).unwrap().close().unwrap();

    // Premise 2 (unrelated `EqDef` premise whose head `Global(76)` does NOT occur locally):
    //   `∀u:Set. unrel_def(u) = graph(u, λi. apply(f(f(i)), u))` (already η-normal so prepare
    //   does not lift it into a local normalized hypothesis).
    let unrel_lam = T::lam(Set, apply(f(f(T::Bound(0))), T::Bound(1)));
    let p2_t = T::forall(
        Set,
        eq_s(unrel_def(T::Bound(0)), graph(T::Bound(0), unrel_lam.clone())),
    );
    let p2 = root.scoped_term(&p2_t).unwrap().close().unwrap();

    // Local distractor hypothesis (`env_d == 0`): `Q(graph(c0, λx. f(f(x))))` + local mention of `rel_def(c0)`.
    let ctx = root.extend_binder(Set);
    let local_lam = T::lam(Set, f(f(T::Bound(0))));
    let h_dist = ctx
        .scoped_term(&q(graph(T::Bound(0), local_lam.clone())))
        .unwrap();
    let h_rel = ctx.scoped_term(&q(rel_def(T::Bound(0)))).unwrap();
    let ctx = ctx.extend_hypothesis(h_dist).extend_hypothesis(h_rel);
    let goal = ctx.scoped_term(&q(T::Global(73))).unwrap();
    let prems = [
        SolverPremise {
            name: "ho_graph_ax",
            fact: &p0,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "prem_rel_def",
            fact: &p1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "prem_unrel_def",
            fact: &p2,
            source: PremiseSource::Imported,
        },
    ];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut state = Reduction::new(&prob);
    let mut b_t2 = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
    let mut tauts = None;
    let round = state
        .prepare(&prob, &mut tauts, &mut b_t2, &mut rec)
        .unwrap();
    let rules = state.rules(&round);
    let cands = state.candidates(&round, &rules, &mut b_t2).unwrap();
    let idx = occurrences::Index::build(
        cands.scan_formulas.iter().enumerate(),
        occurrences::Scope::Triggers,
        |_| Some(()),
    )
    .unwrap();
    let ax = rules
        .ho_axioms
        .iter()
        .find(|a| a.source == FactRef::Premise(0))
        .unwrap();
    let matches = state
        .trigger_matches(
            ax,
            &round,
            &cands,
            &BTreeSet::from([73u32, 74]),
            &BTreeSet::new(),
            Some(&idx),
            &mut b_t2,
        )
        .unwrap();
    assert!(!matches.complete_ground);
    // Tier-2 default retains local env_d==0 AND relevant EqDef premise (`rel_def`, capped at 2)
    // while EXCLUDING unrelated non-local premises (`unrel_def`)!
    let projs_t2 = matches.projections(ax, &cands, &mut b_t2);
    assert_eq!(
        projs_t2,
        vec![
            (0, vec![None, None, Some(local_lam.clone())]),
            (1, vec![None, None, Some(prem_inner_lam.clone())]),
        ],
        "Tier-2 must retain relevant EqDef premise and exclude unrelated non-local premise"
    );
    // Tier-3 retains trailing non-local premise projections with `relevant_premise` prioritized
    // ahead of unrelated non-local premises.
    let mut b_t3 = BudgetTracker::new_tier3(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let projs_t3 = matches.projections(ax, &cands, &mut b_t3);
    assert_eq!(
        projs_t3.first(),
        Some(&(0, vec![None, None, Some(local_lam)])),
        "closed local env_d==0 projection must keep #1 priority in Tier-3"
    );
    let rel_pos = projs_t3
        .iter()
        .position(|p| p == &(1, vec![None, None, Some(prem_inner_lam.clone())]))
        .expect("Tier-3 must retain relevant defining premise env_d==1 projection");
    let unrel_pos = projs_t3
        .iter()
        .position(|p| p == &(1, vec![None, None, Some(unrel_lam.clone())]))
        .expect("Tier-3 retains trailing non-local premise projection within cap 4");
    assert!(
        rel_pos < unrel_pos,
        "relevant EqDef premise must rank ahead of unrelated non-local premise in Tier-3"
    );
}

#[test]
fn r42a_prepare_large_context_relative_unpack_cap_unpacks_past_128_hyps() {
    let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    // Construct a 130-hypothesis context (past the old hardcoded `< 128` cap)
    // containing a conjunctive hypothesis `Global(1) ∧ Global(2)` at the top.
    for id in 100u32..229u32 {
        let h = ctx.scoped_term(&T::Global(id)).unwrap();
        ctx = ctx.extend_hypothesis(h);
    }
    let conj_h = ctx
        .scoped_term(&T::and(T::Global(1), T::Global(2)))
        .unwrap();
    ctx = ctx.extend_hypothesis(conj_h);
    assert_eq!(ctx.hypotheses().len(), 130);
    let goal = ctx.scoped_term(&T::Global(2)).unwrap();
    let prob = local_problem(&ctx, &goal);
    let mut state = Reduction::new(&prob);
    let mut b = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
    let mut tauts = None;
    let _round = state.prepare(&prob, &mut tauts, &mut b, &mut rec).unwrap();
    assert!(
        state
            .work_ctx
            .hypotheses()
            .iter()
            .any(|h| *h.term() == T::Global(2)),
        "relative max_unpack_hyps = root_hyps + 48 must unpack conjunctive hyps even when root_hyps >= 128"
    );
    let mut b2 = BudgetTracker::new_tier2(SolverBudget {
        max_work: 4_096,
        ..Default::default()
    });
    let mut rec2 = ProofReconstructor::new(&ctx, &[], 0, 4_096);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut b2, &mut rec2) else {
        panic!("ho_reduce must prove Global(2) from 130-hyp context");
    };
    assert_replayed(&ctx, &proof, goal.term());
}

#[test]
fn r43a_finish_prop_inst_cap_at_2500_rem_reaches_768_and_replays() {
    let cap_for = |rem: usize| (rem / 4).clamp(768, 2_048).min(rem / 2).max(rem.min(512));
    assert_eq!(cap_for(2_500), 768);
    assert_eq!(cap_for(4_000), 1_000);
    assert_eq!(cap_for(1_200), 600);
    assert_eq!(cap_for(400), 400);

    // End-to-end replay check: `ho_reduce` with a capped ~2_600 budget proves via `prop_inst`
    // in `finish.rs` (zero clauses!) where old `rem / 6 -> 512` would starve!
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
        1..=300 => Some(CoreType::Set),
        500 | 501 => Some(s2p.clone()),
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let p = |x| T::app(T::Global(500), x);
    let q = |x| T::app(T::Global(501), x);
    let rule = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(p(T::Bound(0)), q(T::Bound(0))),
        ))
        .unwrap()
        .close()
        .unwrap();
    let mut ctx = root;
    for c in 1..=200u32 {
        let h = ctx.scoped_term(&p(T::Global(c))).unwrap();
        ctx = ctx.extend_hypothesis(h);
    }
    // Wrap goal in a β-redex so `ho_reduce` progresses (`ever_progressed == true`) and
    // enters `finish.rs`'s `prop_inst` pass under `run_after_front`!
    let goal = ctx
        .scoped_term(&T::app(T::lam(CoreType::Set, q(T::Bound(0))), T::Global(1)))
        .unwrap();
    let prems = [SolverPremise {
        name: "p_imp_q",
        fact: &rule,
        source: PremiseSource::Imported,
    }];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new(SolverBudget {
        max_work: 3_000,
        max_clauses: 0,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
    let EngineResult::Proved {
        proof,
        clauses_generated,
        ..
    } = run_after_front(&prob, &mut b, &mut rec)
    else {
        panic!("ho_reduce finish prop_inst cap >= 768 at rem ~2500 must prove with 0 clauses");
    };
    assert_eq!(clauses_generated, 0);
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay must succeed");
    assert_eq!(rep.term(), goal.term());
}

#[test]
fn r44a_ho_reduce_indgen_active_occurrence_and_subset_generalization_replays() {
    // Classic tail-recursive accumulator theorem where standard all-occurrence induction
    // `λn. R(n) => R(tadd(n, n))` FAILS the step case (`tadd(s(k), s(k)) = tadd(k, s(s(k)))`
    // cannot use `IH: R(tadd(k, k))`), while Vampire-style active-occurrence + universalized-
    // passive `indgen` (`λz. ∀y. R(y) => R(tadd(z, y))`) proves it directly and replays 0-TCB!
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2p_c = s2p.clone();
    let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
        1 => Some(CoreType::Set),  // z : Set
        2 => Some(s2s.clone()),    // s : Set -> Set
        3 => Some(ss2s.clone()),   // tadd : Set -> Set -> Set
        4 => Some(s2p_c.clone()),  // R : Set -> Prop
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let z = T::Global(1);
    let s = |x| T::app(T::Global(2), x);
    let tadd = |x, y| T::app(T::app(T::Global(3), x), y);
    let r = |x| T::app(T::Global(4), x);

    // Nat induction schema: ∀P:(Set->Prop). P(z) -> (∀k. P(k) -> P(s(k))) -> ∀n. P(n)
    let ind_schema = root
        .scoped_term(&T::forall(
            s2p.clone(),
            T::imp(
                T::app(T::Bound(0), z.clone()),
                T::imp(
                    T::forall(
                        CoreType::Set,
                        T::imp(
                            T::app(T::Bound(1), T::Bound(0)),
                            T::app(T::Bound(1), s(T::Bound(0))),
                        ),
                    ),
                    T::forall(CoreType::Set, T::app(T::Bound(1), T::Bound(0))),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // tadd(z, y) = y
    let tadd_z = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::eq_term(CoreType::Set, tadd(z.clone(), T::Bound(0)), T::Bound(0)),
        ))
        .unwrap()
        .close()
        .unwrap();
    // tadd(s(x), y) = tadd(x, s(y))
    let tadd_s = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::forall(
                CoreType::Set,
                T::eq_term(
                    CoreType::Set,
                    tadd(s(T::Bound(1)), T::Bound(0)),
                    tadd(T::Bound(1), s(T::Bound(0))),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // ∀y. R(y) -> R(s(y))
    let r_step = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(r(T::Bound(0)), r(s(T::Bound(0)))),
        ))
        .unwrap()
        .close()
        .unwrap();

    let prems = [
        SolverPremise {
            name: "nat_ind",
            fact: &ind_schema,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "tadd_z",
            fact: &tadd_z,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "tadd_s",
            fact: &tadd_s,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "r_step",
            fact: &r_step,
            source: PremiseSource::Imported,
        },
    ];
    let goal = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(r(T::Bound(0)), r(tadd(T::Bound(0), T::Bound(0)))),
        ))
        .unwrap();
    let prob = SolverProblem {
        ctx: &root,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&root, &prems, 0, 16_384);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut b, &mut rec) else {
        panic!("ho_reduce active-occurrence + universalized-passive indgen must prove ∀n. R(n) -> R(tadd(n, n))");
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        root.foundation(),
        root.global_typing(),
        &imports,
        root.types(),
        root.hypotheses(),
        proof.derivation(),
    )
    .expect("indgen proof must replay cleanly through felix-kernel");
    assert_eq!(rep.term(), goal.term());
}

#[test]
fn r45a_ho_reduce_binary_relational_induction_replays() {
    // Models Isabelle `Transitive_Closure.trancl_mono` (2-ary `P : Set -> Set -> Prop` schema
    // with `V_r` parameter between targets and `P`, PLUS 0-TCB pair-exhaustion bridge on `v_p__`).
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let ss2p = CoreType::arrow(CoreType::Set, s2p.clone());
    let ss2s = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let s2p_c = s2p.clone();
    let ss2p_c = ss2p.clone();
    let ss2s_c = ss2s.clone();
    let s2s_c = s2s.clone();
    let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
        1 | 2 => Some(s2p_c.clone()),   // g_s0 (pair sort), g_s1 (elem sort)
        3 | 4 => Some(ss2p_c.clone()),  // subseteq, member
        5 => Some(ss2s_c.clone()),      // Pair
        6 => Some(s2s_c.clone()),       // trancl
        10..=12 => Some(CoreType::Set), // v_p__, v_r__, v_s__
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let gs0 = |x| T::app(T::Global(1), x);
    let gs1 = |x| T::app(T::Global(2), x);
    let leq = |a, b| T::app(T::app(T::Global(3), a), b);
    let mem = |x, s| T::app(T::app(T::Global(4), x), s);
    let pair = |a, b| T::app(T::app(T::Global(5), a), b);
    let trancl = |r| T::app(T::Global(6), r);
    let vp = T::Global(10);
    let vr = T::Global(11);
    let vs = T::Global(12);

    // guard_pair: ∀a b. g_s1(a) -> g_s1(b) -> g_s0(Pair(a, b))
    let guard_pair = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs1(T::Bound(0)),
                T::forall(
                    CoreType::Set,
                    T::imp(gs1(T::Bound(0)), gs0(pair(T::Bound(1), T::Bound(0)))),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let guard_vp = root.scoped_term(&gs0(vp.clone())).unwrap().close().unwrap();
    // subsetD: ∀A B c. g_s0(c) -> leq(A, B) -> mem(c, A) -> mem(c, B)
    let subset_d = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::forall(
                CoreType::Set,
                T::forall(
                    CoreType::Set,
                    T::imp(
                        gs0(T::Bound(0)),
                        T::imp(
                            leq(T::Bound(2), T::Bound(1)),
                            T::imp(mem(T::Bound(0), T::Bound(2)), mem(T::Bound(0), T::Bound(1))),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // prod_exhaust: ∀y. g_s0(y) -> ~(∀a. g_s1(a) -> ∀b. g_s1(b) -> ~(y = Pair(a, b)))
    let prod_exhaust = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs0(T::Bound(0)),
                T::not(T::forall(
                    CoreType::Set,
                    T::imp(
                        gs1(T::Bound(0)),
                        T::forall(
                            CoreType::Set,
                            T::imp(
                                gs1(T::Bound(0)),
                                T::not(T::eq_term(
                                    CoreType::Set,
                                    T::Bound(2),
                                    pair(T::Bound(1), T::Bound(0)),
                                )),
                            ),
                        ),
                    ),
                )),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // trancl_induct: ∀x1. g_s1(x1) -> ∀x2. g_s1(x2) -> ∀r. ∀P:(Set->Set->Prop).
    //   mem(Pair(x1, x2), trancl(r)) -> Base -> Step -> P x1 x2
    let trancl_induct = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs1(T::Bound(0)),
                T::forall(
                    CoreType::Set,
                    T::imp(
                        gs1(T::Bound(0)),
                        T::forall(
                            CoreType::Set,
                            T::forall(
                                ss2p.clone(),
                                T::imp(
                                    mem(pair(T::Bound(3), T::Bound(2)), trancl(T::Bound(1))),
                                    T::imp(
                                        // Base: ∀a. g_s1(a) -> ∀b. g_s1(b) -> mem(Pair(a,b), r) -> P a b
                                        T::forall(
                                            CoreType::Set,
                                            T::imp(
                                                gs1(T::Bound(0)),
                                                T::forall(
                                                    CoreType::Set,
                                                    T::imp(
                                                        gs1(T::Bound(0)),
                                                        T::imp(
                                                            mem(
                                                                pair(T::Bound(1), T::Bound(0)),
                                                                T::Bound(3),
                                                            ),
                                                            T::app(
                                                                T::app(T::Bound(2), T::Bound(1)),
                                                                T::Bound(0),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        T::imp(
                                            // Step: ∀a b c. g_s1(a)->g_s1(b)->g_s1(c)->mem(Pair(a,b),trancl(r))->P a b->mem(Pair(b,c),r)->P a c
                                            T::forall(
                                                CoreType::Set,
                                                T::imp(
                                                    gs1(T::Bound(0)),
                                                    T::forall(
                                                        CoreType::Set,
                                                        T::imp(
                                                            gs1(T::Bound(0)),
                                                            T::forall(
                                                                CoreType::Set,
                                                                T::imp(
                                                                    gs1(T::Bound(0)),
                                                                    T::imp(
                                                                        mem(
                                                                            pair(
                                                                                T::Bound(2),
                                                                                T::Bound(1),
                                                                            ),
                                                                            trancl(T::Bound(4)),
                                                                        ),
                                                                        T::imp(
                                                                            T::app(
                                                                                T::app(
                                                                                    T::Bound(3),
                                                                                    T::Bound(2),
                                                                                ),
                                                                                T::Bound(1),
                                                                            ),
                                                                            T::imp(
                                                                                mem(
                                                                                    pair(
                                                                                        T::Bound(1),
                                                                                        T::Bound(0),
                                                                                    ),
                                                                                    T::Bound(4),
                                                                                ),
                                                                                T::app(
                                                                                    T::app(
                                                                                        T::Bound(3),
                                                                                        T::Bound(2),
                                                                                    ),
                                                                                    T::Bound(0),
                                                                                ),
                                                                            ),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            T::app(T::app(T::Bound(0), T::Bound(3)), T::Bound(2)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // r_into_trancl: ∀a b r. g_s1(a) -> g_s1(b) -> mem(Pair(a, b), r) -> mem(Pair(a, b), trancl(r))
    let r_into_trancl = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs1(T::Bound(0)),
                T::forall(
                    CoreType::Set,
                    T::imp(
                        gs1(T::Bound(0)),
                        T::forall(
                            CoreType::Set,
                            T::imp(
                                mem(pair(T::Bound(2), T::Bound(1)), T::Bound(0)),
                                mem(pair(T::Bound(2), T::Bound(1)), trancl(T::Bound(0))),
                            ),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    // trancl_into_trancl: ∀a b r c. g_s1(a)->g_s1(b)->g_s1(c)->mem(Pair(a,b),trancl(r))->mem(Pair(b,c),r)->mem(Pair(a,c),trancl(r))
    let trancl_into_trancl = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs1(T::Bound(0)),
                T::forall(
                    CoreType::Set,
                    T::imp(
                        gs1(T::Bound(0)),
                        T::forall(
                            CoreType::Set,
                            T::forall(
                                CoreType::Set,
                                T::imp(
                                    gs1(T::Bound(0)),
                                    T::imp(
                                        mem(pair(T::Bound(3), T::Bound(2)), trancl(T::Bound(1))),
                                        T::imp(
                                            mem(pair(T::Bound(2), T::Bound(0)), T::Bound(1)),
                                            mem(
                                                pair(T::Bound(3), T::Bound(0)),
                                                trancl(T::Bound(1)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let conj_0 = root
        .scoped_term(&mem(vp.clone(), trancl(vr.clone())))
        .unwrap()
        .close()
        .unwrap();
    let conj_1 = root
        .scoped_term(&leq(vr.clone(), vs.clone()))
        .unwrap()
        .close()
        .unwrap();

    let prems = [
        SolverPremise { name: "guard_pair", fact: &guard_pair, source: PremiseSource::Imported },
        SolverPremise { name: "guard_vp", fact: &guard_vp, source: PremiseSource::Imported },
        SolverPremise { name: "subset_d", fact: &subset_d, source: PremiseSource::Imported },
        SolverPremise { name: "prod_exhaust", fact: &prod_exhaust, source: PremiseSource::Imported },
        SolverPremise { name: "trancl_induct", fact: &trancl_induct, source: PremiseSource::Imported },
        SolverPremise { name: "r_into_trancl", fact: &r_into_trancl, source: PremiseSource::Imported },
        SolverPremise { name: "trancl_into_trancl", fact: &trancl_into_trancl, source: PremiseSource::Imported },
        SolverPremise { name: "conj_0", fact: &conj_0, source: PremiseSource::Imported },
        SolverPremise { name: "conj_1", fact: &conj_1, source: PremiseSource::Imported },
    ];
    let goal = root.scoped_term(&mem(vp, trancl(vs))).unwrap();
    let prob = SolverProblem {
        ctx: &root,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&root, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut b, &mut rec) else {
        panic!("2-ary relational induction + pair-exhaustion bridge must prove trancl_mono");
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        root.foundation(),
        root.global_typing(),
        &imports,
        root.types(),
        root.hypotheses(),
        proof.derivation(),
    )
    .expect("trancl_mono binary induction proof must replay 0-TCB");
    assert_eq!(rep.term(), goal.term());
}

#[test]
fn r45a_ho_reduce_skolem_global_multivar_generalization_replays() {
    // Skolemized multi-constant Isabelle goal:
    //   g_s1(v_xs__), g_s2(v_n__), ok(v_n__) |- ok(fold_step(v_xs__, v_n__))
    // where `fold_step(Nil, n) = n`, `fold_step(Cons(x, xs), n) = fold_step(xs, s(n))`,
    // `∀n. g_s2(n) -> ok(n) -> ok(s(n))`. Freezing `v_n__` fails the Step case; generalizing
    // companion Skolem constant `v_n__` into `λxs. ∀n. g_s2(n) -> ok(n) -> ok(fold_step(xs, n))`
    // proves cleanly and replays 0-TCB!
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2p_c = s2p.clone();
    let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
        1 | 2 | 3 => Some(s2p_c.clone()), // g_s1 (list), g_s2 (nat), ok
        4 => Some(CoreType::Set),         // Nil
        5 | 6 => Some(ss2s.clone()),      // Cons, fold_step
        7 => Some(s2s.clone()),           // s
        10 | 11 => Some(CoreType::Set),   // v_xs__, v_n__
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let gs1 = |x| T::app(T::Global(1), x);
    let gs2 = |x| T::app(T::Global(2), x);
    let ok = |x| T::app(T::Global(3), x);
    let nil = T::Global(4);
    let cons = |x, xs| T::app(T::app(T::Global(5), x), xs);
    let fstep = |xs, n| T::app(T::app(T::Global(6), xs), n);
    let s = |n| T::app(T::Global(7), n);
    let vxs = T::Global(10);
    let vn = T::Global(11);

    let guard_s = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(gs2(T::Bound(0)), gs2(s(T::Bound(0)))),
        ))
        .unwrap()
        .close()
        .unwrap();
    let guard_vxs = root.scoped_term(&gs1(vxs.clone())).unwrap().close().unwrap();
    let guard_vn = root.scoped_term(&gs2(vn.clone())).unwrap().close().unwrap();
    let conj_ok = root.scoped_term(&ok(vn.clone())).unwrap().close().unwrap();
    let list_ind = root
        .scoped_term(&T::forall(
            s2p.clone(),
            T::forall(
                CoreType::Set,
                T::imp(
                    gs1(T::Bound(0)),
                    T::imp(
                        T::app(T::Bound(1), nil.clone()),
                        T::imp(
                            T::forall(
                                CoreType::Set,
                                T::forall(
                                    CoreType::Set,
                                    T::imp(
                                        gs1(T::Bound(0)),
                                        T::imp(
                                            T::app(T::Bound(3), T::Bound(0)),
                                            T::app(T::Bound(3), cons(T::Bound(1), T::Bound(0))),
                                        ),
                                    ),
                                ),
                            ),
                            T::app(T::Bound(1), T::Bound(0)),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let fstep_nil = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(
                gs2(T::Bound(0)),
                T::eq_term(CoreType::Set, fstep(nil.clone(), T::Bound(0)), T::Bound(0)),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let fstep_cons = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::forall(
                CoreType::Set,
                T::imp(
                    gs1(T::Bound(0)),
                    T::forall(
                        CoreType::Set,
                        T::imp(
                            gs2(T::Bound(0)),
                            T::eq_term(
                                CoreType::Set,
                                fstep(cons(T::Bound(2), T::Bound(1)), T::Bound(0)),
                                fstep(T::Bound(1), s(T::Bound(0))),
                            ),
                        ),
                    ),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let ok_step = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(gs2(T::Bound(0)), T::imp(ok(T::Bound(0)), ok(s(T::Bound(0))))),
        ))
        .unwrap()
        .close()
        .unwrap();

    let prems = [
        SolverPremise { name: "guard_s", fact: &guard_s, source: PremiseSource::Imported },
        SolverPremise { name: "guard_vxs", fact: &guard_vxs, source: PremiseSource::Imported },
        SolverPremise { name: "guard_vn", fact: &guard_vn, source: PremiseSource::Imported },
        SolverPremise { name: "conj_ok", fact: &conj_ok, source: PremiseSource::Imported },
        SolverPremise { name: "list_ind", fact: &list_ind, source: PremiseSource::Imported },
        SolverPremise { name: "fstep_nil", fact: &fstep_nil, source: PremiseSource::Imported },
        SolverPremise { name: "fstep_cons", fact: &fstep_cons, source: PremiseSource::Imported },
        SolverPremise { name: "ok_step", fact: &ok_step, source: PremiseSource::Imported },
    ];
    let goal = root.scoped_term(&ok(fstep(vxs, vn))).unwrap();
    let prob = SolverProblem {
        ctx: &root,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&root, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut b, &mut rec) else {
        panic!("Skolem companion generalization must prove ok(fold_step(v_xs__, v_n__))");
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        root.foundation(),
        root.global_typing(),
        &imports,
        root.types(),
        root.hypotheses(),
        proof.derivation(),
    )
    .expect("Skolem multivar induction proof must replay 0-TCB");
    assert_eq!(rep.term(), goal.term());
}

#[test]
fn r45a_ho_reduce_schema_cap_strong_and_active_compound_subterm_replays() {
    // Part A: 8 dummy sort-guarded induction schemas precede the real Nat schema (#9 > old cap 6),
    // AND the goal `ok(add(g(c), z))` has `g(c)` occurring ONCE directly in `add`'s active
    // recursive arg 0 (testing Tier-3 single-occurrence active compound subterm generalization!).
    let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
    let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
    let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let s2s_c = s2s.clone();
    let ss2s_c = ss2s.clone();
    let s2p_c = s2p.clone();
    let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
        1 | 2 => Some(CoreType::Set),    // z, c
        3 | 4 => Some(s2s_c.clone()),    // s, g
        5 => Some(ss2s_c.clone()),       // add
        6 => Some(s2p_c.clone()),        // ok
        10..=25 => Some(s2p_c.clone()),  // dummy sort guards g_d0..g_d7
        _ => None,
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let z = T::Global(1);
    let c = T::Global(2);
    let s = |x| T::app(T::Global(3), x);
    let g_fn = |x| T::app(T::Global(4), x);
    let add = |x, y| T::app(T::app(T::Global(5), x), y);
    let ok = |x| T::app(T::Global(6), x);

    // 8 dummy guarded induction schemas (impossible guards g_d0..g_d7) preceding the real schema!
    let mut dummy_facts = Vec::new();
    for d_id in 10..18u32 {
        let dg = |x| T::app(T::Global(d_id), x);
        let ds = root
            .scoped_term(&T::forall(
                s2p.clone(),
                T::forall(
                    CoreType::Set,
                    T::imp(
                        dg(T::Bound(0)),
                        T::imp(
                            T::app(T::Bound(1), z.clone()),
                            T::imp(
                                T::forall(
                                    CoreType::Set,
                                    T::imp(
                                        T::app(T::Bound(2), T::Bound(0)),
                                        T::app(T::Bound(2), s(T::Bound(0))),
                                    ),
                                ),
                                T::app(T::Bound(1), T::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        dummy_facts.push(ds);
    }

    let real_ind = root
        .scoped_term(&T::forall(
            s2p.clone(),
            T::imp(
                T::app(T::Bound(0), z.clone()),
                T::imp(
                    T::forall(
                        CoreType::Set,
                        T::imp(
                            T::app(T::Bound(1), T::Bound(0)),
                            T::app(T::Bound(1), s(T::Bound(0))),
                        ),
                    ),
                    T::forall(CoreType::Set, T::app(T::Bound(1), T::Bound(0))),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let add_z = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::eq_term(CoreType::Set, add(z.clone(), T::Bound(0)), T::Bound(0)),
        ))
        .unwrap()
        .close()
        .unwrap();
    let add_s = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::forall(
                CoreType::Set,
                T::eq_term(
                    CoreType::Set,
                    add(s(T::Bound(1)), T::Bound(0)),
                    s(add(T::Bound(1), T::Bound(0))),
                ),
            ),
        ))
        .unwrap()
        .close()
        .unwrap();
    let ok_z = root.scoped_term(&ok(z.clone())).unwrap().close().unwrap();
    let ok_s = root
        .scoped_term(&T::forall(
            CoreType::Set,
            T::imp(ok(T::Bound(0)), ok(s(T::Bound(0)))),
        ))
        .unwrap()
        .close()
        .unwrap();

    let mut prems: Vec<SolverPremise<'_, u32>> = dummy_facts
        .iter()
        .map(|f| SolverPremise {
            name: "dummy_ind",
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    prems.push(SolverPremise { name: "real_ind", fact: &real_ind, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "add_z", fact: &add_z, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "add_s", fact: &add_s, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "ok_z", fact: &ok_z, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "ok_s", fact: &ok_s, source: PremiseSource::Imported });

    // Goal: `ok(add(g(c), z))` — `g(c)` occurs ONCE, directly in `add`'s active recursive arg 0!
    // (Note: `ok(c)` is NOT given, so inducting on `c` fails Base/Step; only single-occurrence
    // active compound generalization `λn. ok(add(n, z))` applied to `g(c)` closes it!)
    let goal = root.scoped_term(&ok(add(g_fn(c), z))).unwrap();
    let prob = SolverProblem {
        ctx: &root,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new_tier3(SolverBudget {
        max_work: 65_536,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&root, &prems, 0, 32_768);
    let EngineResult::Proved { proof, .. } = run(&prob, &mut b, &mut rec) else {
        panic!("schema cap 12 + Tier-3 single-occurrence active compound subterm generalization must prove ok(add(g(c), z))");
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
    let rep = replay_derivation(
        root.foundation(),
        root.global_typing(),
        &imports,
        root.types(),
        root.hypotheses(),
        proof.derivation(),
    )
    .expect("single-occurrence active compound induction proof must replay 0-TCB");
    assert_eq!(rep.term(), goal.term());

    // Also verify Pillar 3 parser upgrades: 5 parameters (`MAX_PARAM_BINDERS = 6`),
    // post-target parameter (`f` after `x`), post-`P` `ParamGuard`, and strong/WF discovery
    // (`is_strong = true` with 0 base branches, unlocking `ccpo.iterates.induct` shape).
    let s2p_t = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let wf_schema_term = T::forall(
        CoreType::Set, // slot 0: p0 (Sup)
        T::forall(
            CoreType::Set, // slot 1: p1 (le)
            T::forall(
                CoreType::Set, // slot 2: p2 (lt)
                T::forall(
                    CoreType::Set, // slot 3: x (target)
                    T::forall(
                        CoreType::Set, // slot 4: p3 (f, post-target param!)
                        T::forall(
                            CoreType::Set, // slot 5: p4 (extra 5th param!)
                            T::forall(
                                s2p_t.clone(), // slot 6: P
                                T::imp(
                                    // ParamGuard AFTER P covering p0, p1, p2, p3, p4
                                    T::app(
                                        T::Global(10),
                                        add(
                                            add(add(T::Bound(6), T::Bound(5)), T::Bound(4)),
                                            add(T::Bound(2), T::Bound(1)),
                                        ),
                                    ),
                                    T::imp(
                                        // TargetGuard on x
                                        T::app(T::Global(11), T::Bound(3)),
                                        T::imp(
                                            // Strong/WF step branch: ∀M. (∀y. ok(y) -> P y) -> P (g(M))
                                            T::forall(
                                                CoreType::Set,
                                                T::imp(
                                                    T::forall(
                                                        CoreType::Set,
                                                        T::imp(
                                                            ok(T::Bound(0)),
                                                            T::app(T::Bound(2), T::Bound(0)),
                                                        ),
                                                    ),
                                                    T::app(T::Bound(1), g_fn(T::Bound(0))),
                                                ),
                                            ),
                                            T::app(T::Bound(0), T::Bound(3)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let parsed_wf = induction::parse_induction_schema(
        FactRef::Premise(0),
        &wf_schema_term,
        &s2p_t,
    )
    .expect("5-param post-target-param strong/WF schema must parse");
    assert!(parsed_wf.is_strong);
    assert_eq!(parsed_wf.param_tys.len(), 5);
    assert_eq!(parsed_wf.param_slots, vec![0, 1, 2, 4, 5]);
    assert_eq!(parsed_wf.p_slot, 6);
}
