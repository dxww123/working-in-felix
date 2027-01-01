use super::*;
use felix_core::{
    check_scoped_canonical_core, checked_foundation, CanonicalTerm, CoreContext, CoreIntrinsicTag,
    CoreType, FoundationAxiomTag, GlobalTyping,
};
use felix_kernel::{
    foundation_proof, replay_closed_derivation, replay_derivation, witness_conversion_checked,
    ConversionWitnessResult, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};

use crate::identity::ObjectClosure;

fn prove_and_replay(
    closure: &ObjectClosure,
    imports: &[FrozenCheckedCore<GlobalId>],
    goal_term: &CanonicalTerm<GlobalId>,
) {
    let foundation = checked_foundation().unwrap();
    let gt = closure.global_typing();
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), goal_term).unwrap();
    let closed = scoped.close().unwrap();
    let indexed_imports: Vec<(ImportIx, FrozenCheckedCore<GlobalId>)> = imports
        .iter()
        .enumerate()
        .map(|(i, f)| (ImportIx(i), f.clone()))
        .collect();
    let built =
        obvious_prove_with_imports(&ctx, &indexed_imports, &scoped, ObviousLimits::default())
            .expect("obvious_prove_with_imports must prove goal");
    let replayed = replay_closed_derivation(&foundation, &gt, imports, built.derivation(), &closed)
        .expect("independent kernel replay must succeed");
    assert_eq!(replayed, closed);
}

#[test]
fn obvious_universal_instantiation_and_matching_from_imports_replays() {
    let mut closure = ObjectClosure::new();
    let r_ty = CoreType::arrow(
        CoreType::Set,
        CoreType::arrow(CoreType::Set, CoreType::Prop),
    );
    let r_id = closure.register("R", r_ty, None);
    let gt = closure.global_typing();

    let r = |x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(r_id), x), y)
    };

    // Import 0: forall x, y, z:Set. R(x, y) -> R(y, z) -> R(x, z)
    let trans_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    r(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                    CanonicalTerm::imp(
                        r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        r(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let trans_fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &trans_term)
        .unwrap()
        .close()
        .unwrap();

    // Goal: forall a, b, c:Set. (R(a, b) /\ R(b, c)) -> R(a, c)
    let goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::and(
                        r(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                    r(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );

    prove_and_replay(&closure, &[trans_fact], &goal);
}

#[test]
fn obvious_equality_symmetry_transitivity_congruence_and_rewriting_replays() {
    let mut closure = ObjectClosure::new();
    let f_id = closure.register("f", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);

    // Goal 1: forall a, b, c:Set. (a = b) -> (c = b) -> (f(a) = f(c))
    let eq_cong_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(2),
                        CanonicalTerm::Bound(1),
                    ),
                    CanonicalTerm::imp(
                        CanonicalTerm::eq_term(
                            CoreType::Set,
                            CanonicalTerm::Bound(0),
                            CanonicalTerm::Bound(1),
                        ),
                        CanonicalTerm::eq_term(
                            CoreType::Set,
                            CanonicalTerm::app(
                                CanonicalTerm::Global(f_id),
                                CanonicalTerm::Bound(2),
                            ),
                            CanonicalTerm::app(
                                CanonicalTerm::Global(f_id),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &eq_cong_goal);

    // Goal 2: forall a, b, c:Set. P(a) -> (a = b) -> (c = b) -> P(c)
    let rewrite_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(2)),
                    CanonicalTerm::imp(
                        CanonicalTerm::eq_term(
                            CoreType::Set,
                            CanonicalTerm::Bound(2),
                            CanonicalTerm::Bound(1),
                        ),
                        CanonicalTerm::imp(
                            CanonicalTerm::eq_term(
                                CoreType::Set,
                                CanonicalTerm::Bound(0),
                                CanonicalTerm::Bound(1),
                            ),
                            CanonicalTerm::app(
                                CanonicalTerm::Global(p_id),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &rewrite_goal);
}

#[test]
fn obvious_prop_equality_unfolding_and_extensionality_replays() {
    let mut closure = ObjectClosure::new();
    let d_id = closure.register("D", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let a_id = closure.register("A", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let b_id = closure.register("B", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let gt = closure.global_typing();

    // Import 0 (definition): forall x:Set. D(x) =_Prop (A(x) /\ B(x))
    let def_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::eq_term(
            CoreType::Prop,
            CanonicalTerm::app(CanonicalTerm::Global(d_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::and(
                CanonicalTerm::app(CanonicalTerm::Global(a_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(b_id), CanonicalTerm::Bound(0)),
            ),
        ),
    );
    let def_fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &def_term)
        .unwrap()
        .close()
        .unwrap();

    // Goal 1 (definition unfolding): forall x:Set. (B(x) /\ A(x)) -> D(x)
    let unfold_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::and(
                CanonicalTerm::app(CanonicalTerm::Global(b_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(a_id), CanonicalTerm::Bound(0)),
            ),
            CanonicalTerm::app(CanonicalTerm::Global(d_id), CanonicalTerm::Bound(0)),
        ),
    );
    prove_and_replay(&closure, &[def_fact], &unfold_goal);

    // Goal 2 (PropositionalExtensionality): forall P, Q:Prop. (P /\ Q) =_Prop (Q /\ P)
    let p = CanonicalTerm::Bound(1);
    let q = CanonicalTerm::Bound(0);
    let ext_goal = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::forall(
            CoreType::Prop,
            CanonicalTerm::eq_term(
                CoreType::Prop,
                CanonicalTerm::and(p.clone(), q.clone()),
                CanonicalTerm::and(q, p),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &ext_goal);
}

#[test]
fn obvious_classical_refutation_peirce_lem_contrapositive_demorgan_replays() {
    let closure = ObjectClosure::new();
    let p = CanonicalTerm::Bound(1);
    let q = CanonicalTerm::Bound(0);

    // 1. Law of Excluded Middle: forall P:Prop. P \/ ~P
    let lem = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::or(
            CanonicalTerm::Bound(0),
            CanonicalTerm::not(CanonicalTerm::Bound(0)),
        ),
    );
    prove_and_replay(&closure, &[], &lem);

    // 2. Peirce's Law: forall P, Q:Prop. ((P -> Q) -> P) -> P
    let peirce = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::forall(
            CoreType::Prop,
            CanonicalTerm::imp(
                CanonicalTerm::imp(CanonicalTerm::imp(p.clone(), q.clone()), p.clone()),
                p.clone(),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &peirce);

    // 3. Classical contrapositive converse: forall P, Q:Prop. (~Q -> ~P) -> (P -> Q)
    let contra = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::forall(
            CoreType::Prop,
            CanonicalTerm::imp(
                CanonicalTerm::imp(CanonicalTerm::not(q.clone()), CanonicalTerm::not(p.clone())),
                CanonicalTerm::imp(p.clone(), q.clone()),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &contra);

    // 4. De Morgan: forall P, Q:Prop. ~(P /\ Q) -> (~P \/ ~Q)
    let demorgan = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::forall(
            CoreType::Prop,
            CanonicalTerm::imp(
                CanonicalTerm::not(CanonicalTerm::and(p.clone(), q.clone())),
                CanonicalTerm::or(CanonicalTerm::not(p), CanonicalTerm::not(q)),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &demorgan);
}

#[test]
fn obvious_cantor_mutual_negation_contradiction_replays() {
    let closure = ObjectClosure::new();
    let p = CanonicalTerm::Bound(0);
    // forall P:Prop. (P -> ~P) -> (~P -> P) -> Falsum
    let cantor = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::imp(
            CanonicalTerm::imp(p.clone(), CanonicalTerm::not(p.clone())),
            CanonicalTerm::imp(
                CanonicalTerm::imp(CanonicalTerm::not(p.clone()), p),
                CanonicalTerm::Falsum,
            ),
        ),
    );
    prove_and_replay(&closure, &[], &cantor);
}

#[test]
fn obvious_existential_intro_and_elim_replays() {
    let closure = ObjectClosure::new();
    let pred_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);

    // 1. forall a:Set. exists x:Set. x = a
    let ex_refl = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(1),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &ex_refl);

    // 2. forall P, Q:(Set->Prop). (exists x. P x) -> (forall y. P y -> Q y) -> (exists z. Q z)
    let ex_elim = CanonicalTerm::forall(
        pred_ty.clone(),
        CanonicalTerm::forall(
            pred_ty,
            CanonicalTerm::imp(
                CanonicalTerm::exists(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                ),
                CanonicalTerm::imp(
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::imp(
                            CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                            CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                    CanonicalTerm::exists(
                        CoreType::Set,
                        CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &ex_elim);
}

#[test]
fn obvious_beta_eta_conversion_and_pool_exhaustion_replays() {
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let f_id = closure.register("f", CoreType::arrow(CoreType::Set, CoreType::Set), None);

    // 1. Beta conversion: forall a:Set. ((\x:Set. P x) a) -> P a
    let beta_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(
                CanonicalTerm::lam(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
                ),
                CanonicalTerm::Bound(0),
            ),
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
        ),
    );
    prove_and_replay(&closure, &[], &beta_goal);

    // 2. Eta equality: (\x:Set. f x) = f
    let eta_goal = CanonicalTerm::eq_term(
        CoreType::arrow(CoreType::Set, CoreType::Set),
        CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(f_id), CanonicalTerm::Bound(0)),
        ),
        CanonicalTerm::Global(f_id),
    );
    prove_and_replay(&closure, &[], &eta_goal);

    // 3. Zero conversion pool rejects non-trivial conversion with ConversionPoolLimit exhaustion.
    let foundation = checked_foundation().unwrap();
    let gt = closure.global_typing();
    let ctx = ProofContext::root(foundation, gt.clone());
    let scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &eta_goal).unwrap();
    let zero_limits = ObviousLimits {
        max_depth: 4,
        conversion_pool: ConversionPool::new(0),
    };
    let err = obvious_prove(&ctx, &scoped, zero_limits).unwrap_err();
    assert!(
        err.is_work_exhausted(),
        "expected ResourceExhausted under zero conversion pool, got {err:?}"
    );
}

#[test]
fn obvious_interleaved_forall_imp_and_selective_multipos_rewriting_replays() {
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let q_id = closure.register(
        "Q",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let r_id = closure.register(
        "R",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let gt = closure.global_typing();

    let p = |x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(p_id), x);
    let q = |x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(q_id), x), y)
    };
    let r = |x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(r_id), x), y)
    };

    // 1. Interleaved spine import:
    //    forall x:Set. P(x) -> (forall y:Set. Q(x, y) -> R(x, y))
    let interleaved_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            p(CanonicalTerm::Bound(0)),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    q(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    let interleaved_fact =
        check_scoped_canonical_core(&gt, &CoreContext::empty(), &interleaved_term)
            .unwrap()
            .close()
            .unwrap();

    // Goal: forall a, b:Set. P(a) -> Q(a, b) -> R(a, b)
    let goal1 = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                p(CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    q(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[interleaved_fact], &goal1);

    // 2. Selective single-occurrence rewriting (`R(a, a)` + `b = a` => `R(a, b)`):
    let goal2 = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(0),
                        CanonicalTerm::Bound(1),
                    ),
                    r(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &goal2);

    // 3. Multi-position rewriting (`R(a, c)` + `a = b` + `c = d` => `R(b, d)`):
    let goal3 = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        r(CanonicalTerm::Bound(3), CanonicalTerm::Bound(1)),
                        CanonicalTerm::imp(
                            CanonicalTerm::eq_term(
                                CoreType::Set,
                                CanonicalTerm::Bound(3),
                                CanonicalTerm::Bound(2),
                            ),
                            CanonicalTerm::imp(
                                CanonicalTerm::eq_term(
                                    CoreType::Set,
                                    CanonicalTerm::Bound(1),
                                    CanonicalTerm::Bound(0),
                                ),
                                r(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &goal3);
}

#[test]
fn obvious_discharges_real_library_obv_steps_reducing_atp_obligations() {
    let count_atp = |rel_path: &str| -> usize {
        let path = crate::test_support::library_root().join(rel_path);
        let graph = felix_syntax::resolve_source_graph(&path).unwrap();
        let mut exported_lexicons: std::collections::HashMap<
            std::path::PathBuf,
            felix_syntax::Lexicon,
        > = std::collections::HashMap::new();
        let mut driver = crate::declaration::ModuleDriver::new();
        for module in &graph.modules {
            let mut lexicon = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported_lexicons.get(dep) {
                    lexicon
                        .merge_from(dl)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            let mut blocks = Vec::with_capacity(module.scan.chunks.len());
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    &mut lexicon,
                    chunk,
                    fixity,
                )
                .expect("fixture syntax must be unambiguous")
                {
                    parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
            let is_prelude =
                module.path.file_name().and_then(|s| s.to_str()) == Some("prelude.tex");
            driver.check_blocks(&blocks, is_prelude).unwrap();
            if is_prelude {
                // Isolate Obvious on downstream diagnostics after a certified prelude.
                assert!(driver.final_prelude().is_some());
                driver.set_internal_solver_config(felix_solver::SolverConfig::default());
            }
        }
        driver.emitted_requests().len()
    };

    // All previous bounds included the same 12 unproved prelude goals.
    for (name, bound) in [
        ("set.tex", 99),
        ("relation.tex", 308),
        ("function.tex", 483),
        ("nat.tex", 593),
    ] {
        let requests = count_atp(name);
        assert!(
            requests <= bound,
            "{name} emitted {requests} requests (max {bound})"
        );
    }
}

#[test]
fn obvious_set_extensionality_requires_citation_and_replays_when_cited() {
    // Matches Haskell `Driver.hs:3463`: `Obvious` NEVER silently injects `SetExtensionality`
    // without an explicit citation; once cited, `MembershipExtensionality(1)` discharges & replays it.
    let foundation = checked_foundation().unwrap();
    let closure = ObjectClosure::new();
    let gt = closure.global_typing();
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let mem = |x: CanonicalTerm<GlobalId>, s: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
            s,
        )
    };
    // Goal: forall A, B:Set. (forall x:Set. (x in A) =_Prop (x in B)) -> A = B
    let goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::eq_term(
                        CoreType::Prop,
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    ),
                ),
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
            ),
        ),
    );
    let scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal).unwrap();
    assert!(
        obvious_prove_with_imports(&ctx, &[], &scoped, ObviousLimits::default()).is_err(),
        "uncited SetExtensionality must NOT be accepted by Obvious"
    );
    let setext_fact = foundation_proof(&ctx, FoundationAxiomTag::SetExtensionality)
        .statement()
        .close()
        .unwrap();
    prove_and_replay(&closure, &[setext_fact], &goal);
}

#[test]
fn obvious_ordered_pair_injectivity_requires_citation_and_conjunctive_exists_replays() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let q_id = closure.register("Q", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let gt = closure.global_typing();
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let pair = |a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair), a),
            b,
        )
    };
    // 1. OrderedPairInjective: forall a,b,c,d:Set. (a, b) = (c, d) -> (a = c /\ b = d)
    let pair_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        CanonicalTerm::eq_term(
                            CoreType::Set,
                            pair(CanonicalTerm::Bound(3), CanonicalTerm::Bound(2)),
                            pair(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                        CanonicalTerm::and(
                            CanonicalTerm::eq_term(
                                CoreType::Set,
                                CanonicalTerm::Bound(3),
                                CanonicalTerm::Bound(1),
                            ),
                            CanonicalTerm::eq_term(
                                CoreType::Set,
                                CanonicalTerm::Bound(2),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let pair_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &pair_goal).unwrap();
    assert!(
        obvious_prove_with_imports(&ctx, &[], &pair_scoped, ObviousLimits::default()).is_err(),
        "uncited OrderedPairInjective must NOT be silently injected by Obvious"
    );
    let pair_ax = foundation_proof(&ctx, FoundationAxiomTag::OrderedPairInjective)
        .statement()
        .close()
        .unwrap();
    prove_and_replay(&closure, &[pair_ax], &pair_goal);

    // 2. Conjunctive existential witness discovery:
    //    forall a:Set. P(a) -> Q(a) -> exists x:Set. P(x) /\ Q(x)
    let ex_goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::exists(
                    CoreType::Set,
                    CanonicalTerm::and(
                        CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
                        CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    prove_and_replay(&closure, &[], &ex_goal);
}

#[test]
fn obvious_with_notions_discharges_converse_transitive_closure_side_condition_and_replays() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let rel_id = closure.register(
        "relation",
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        None,
    );
    let conv_id = closure.register(
        "converse",
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let fld_id = closure.register("fld", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let times_id = closure.register(
        "times",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let tc_id = closure.register("tc", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let sub_id = closure.register(
        "subseteq",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let trans_id = closure.register(
        "transitive",
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        None,
    );
    let gt = closure.global_typing();

    let rel = |r: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(rel_id), r);
    let conv = |r: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(conv_id), r);
    let fld = |r: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(fld_id), r);
    let times = |a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(times_id), a), b)
    };
    let tc = |r: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(tc_id), r);
    let sub = |a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(sub_id), a), b)
    };
    let trans = |r: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(trans_id), r);

    let r1 = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                rel(CanonicalTerm::Bound(0)),
                sub(
                    CanonicalTerm::Bound(0),
                    times(fld(CanonicalTerm::Bound(0)), fld(CanonicalTerm::Bound(0))),
                ),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    let r2 = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    sub(
                        CanonicalTerm::Bound(1),
                        times(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                    ),
                    sub(
                        conv(CanonicalTerm::Bound(1)),
                        times(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    let r3 = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    sub(
                        CanonicalTerm::Bound(1),
                        times(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                    ),
                    rel(CanonicalTerm::Bound(1)),
                ),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();

    let mut notions = NotionRegistry::new();
    notions.classify_and_register("relation_is_binary_relation_on_field", r1);
    notions.classify_and_register("converse_binary_relation_on", r2);
    notions.classify_and_register("binary_relation_is_relation", r3);

    let tc_least_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                rel(CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    trans(CanonicalTerm::Bound(0)),
                    CanonicalTerm::imp(
                        sub(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        sub(tc(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let tc_least = check_scoped_canonical_core(&gt, &CoreContext::empty(), &tc_least_term)
        .unwrap()
        .close()
        .unwrap();

    let goal_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                rel(CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    trans(CanonicalTerm::Bound(0)),
                    CanonicalTerm::imp(
                        sub(conv(CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                        sub(tc(conv(CanonicalTerm::Bound(1))), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let mut auto_imports = vec![tc_least.clone()];
    let cited = vec![(ImportIx(0), tc_least)];
    let built = obvious_prove_with_notions(
        &ctx,
        &cited,
        &notions,
        &mut auto_imports,
        &goal_scoped,
        ObviousLimits::default(),
    )
    .expect(
        "obvious_prove_with_notions must discharge 3-step relation(converse(R)) via NotionRegistry",
    );

    let replayed = replay_closed_derivation(
        &foundation,
        &gt,
        &auto_imports,
        built.derivation(),
        &goal_closed,
    )
    .expect("independent kernel replay must succeed with all 3 auto-interned notion rules");
    assert_eq!(replayed, goal_closed);
    assert_eq!(auto_imports.len(), 4);
}

#[test]
fn obvious_conversion_executes_once_within_exact_conversion_pool() {
    let foundation = checked_foundation().unwrap();
    let pred_id = GlobalId(0);
    let gt = GlobalTyping::from_lookup(move |g: &GlobalId| {
        (*g == pred_id).then_some(CoreType::arrow(CoreType::Set, CoreType::Prop))
    });
    let root = ProofContext::root(foundation, gt.clone());

    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let pred = CanonicalTerm::Global(pred_id);
    let id_empty = CanonicalTerm::app(
        CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(0)),
        empty.clone(),
    );
    let lam_app = CanonicalTerm::app(pred.clone(), id_empty);
    let reduced = CanonicalTerm::app(pred, empty);
    let hyp_sc = root.scoped_term(&lam_app).unwrap();
    let goal_sc = root.scoped_term(&reduced).unwrap();

    let rep = witness_conversion_checked(
        &gt,
        PRODUCTION_CONVERSION_OPERATION_LIMIT,
        &hyp_sc,
        &goal_sc,
    );
    let exact_cost = rep.cost().amount();
    assert!(
        exact_cost >= 2,
        "beta conversion must have nontrivial positive cost, got {exact_cost}"
    );
    assert!(matches!(
        rep.into_result(),
        Ok(ConversionWitnessResult::Convertible(_))
    ));

    let ctx = root.extend_hypothesis(hyp_sc);

    let exact_limits = ObviousLimits {
        conversion_pool: ConversionPool::new(exact_cost),
        ..ObviousLimits::default()
    };
    let built = obvious_prove(&ctx, &goal_sc, exact_limits)
        .expect("obvious_prove must discharge beta-convertible goal with exact 1x pool");
    assert_eq!(built.statement(), &goal_sc);

    let short_limits = ObviousLimits {
        conversion_pool: ConversionPool::new(exact_cost - 1),
        ..ObviousLimits::default()
    };
    let err = obvious_prove(&ctx, &goal_sc, short_limits).unwrap_err();
    assert!(
        err.is_work_exhausted(),
        "expected ResourceExhausted when pool is exact_cost - 1, got {err:?}"
    );
}

#[test]
fn r3_g3_10_11_auto_imports_rollback_and_deep_terms_are_stack_safe() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let s_id = closure.register("s", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let a_id = closure.register("a", CoreType::Set, None);
    let b_id = closure.register("b", CoreType::Set, None);
    let q_id = closure.register("Q", CoreType::Prop, None);
    let r_id = closure.register("R", CoreType::Prop, None);
    let gt = closure.global_typing();
    let root = ProofContext::root(foundation.clone(), gt.clone());

    // 1. Deep term interning/rewriting & shifted equality run iteratively on a 512 KiB stack.
    let handle = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn({
            let foundation = foundation.clone();
            let gt = gt.clone();
            move || {
                let root = ProofContext::root(foundation, gt);
                let mut lhs = CanonicalTerm::Global(a_id);
                let mut rhs = CanonicalTerm::Global(b_id);
                for _ in 0..2048 {
                    lhs = CanonicalTerm::app(CanonicalTerm::Global(s_id), lhs);
                    rhs = CanonicalTerm::app(CanonicalTerm::Global(s_id), rhs);
                }
                let mut work = 100_000usize;
                let eq_res = template::terms_equal_shifted_charged(
                    &lhs,
                    0,
                    &rhs,
                    &mut work,
                    ObviousLimit::FocusedWorkLimit,
                );
                assert_eq!(eq_res, Ok(false));

                let mut tight = 20usize;
                let tight_res = template::terms_equal_shifted_charged(
                    &lhs,
                    0,
                    &rhs,
                    &mut tight,
                    ObviousLimit::FocusedWorkLimit,
                );
                assert_eq!(
                    tight_res,
                    Err(ObviousError::ResourceExhausted(
                        ObviousLimit::FocusedWorkLimit
                    ))
                );

                // Choice::Forest 4000-deep iterative retire on 512 KiB stack.
                let mut forest: choice::Forest<u32, u32> = choice::Forest::new();
                assert!(forest.insert_producer(0, 1, 0));
                for i in 1..4000u64 {
                    assert!(forest.insert(i, choice::Owner::OwnedChoice(i - 1), i as u32));
                }
                assert_eq!(forest.retire(0), 4000);
                assert!(forest.is_empty());

                // Moderate-depth full rewrite proof still succeeds on 512 KiB stack.
                let eq_ab = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Global(a_id),
                    CanonicalTerm::Global(b_id),
                );
                let mut s_lhs = CanonicalTerm::Global(a_id);
                let mut s_rhs = CanonicalTerm::Global(b_id);
                for _ in 0..32 {
                    s_lhs = CanonicalTerm::app(CanonicalTerm::Global(s_id), s_lhs);
                    s_rhs = CanonicalTerm::app(CanonicalTerm::Global(s_id), s_rhs);
                }
                let sp_lhs = CanonicalTerm::app(CanonicalTerm::Global(p_id), s_lhs);
                let sp_rhs = CanonicalTerm::app(CanonicalTerm::Global(p_id), s_rhs);
                let sctx = root
                    .extend_hypothesis(root.scoped_term(&eq_ab).unwrap())
                    .extend_hypothesis(root.scoped_term(&sp_lhs).unwrap());
                let sgoal = sctx.scoped_term(&sp_rhs).unwrap();
                let built = obvious_prove(&sctx, &sgoal, ObviousLimits::default())
                    .expect("rewrite P(s^32(a)) -> P(s^32(b)) must succeed on 512 KiB stack");
                assert_eq!(built.statement(), &sgoal);
            }
        })
        .expect("spawn 512 KiB thread");
    handle.join().unwrap();

    // 2. R3-G3-10: Failed left disjunct must truncate speculative notion auto_imports.
    let mut notions = NotionRegistry::new();
    let q_frozen = felix_core::check_canonical_core(&gt, &CanonicalTerm::Global(q_id)).unwrap();
    notions.classify_and_register("tainted_q", q_frozen);
    let left_branch = CanonicalTerm::and(CanonicalTerm::Global(q_id), CanonicalTerm::Falsum);
    let goal_term = CanonicalTerm::or(left_branch, CanonicalTerm::Global(r_id));
    let hyp_r = root.scoped_term(&CanonicalTerm::Global(r_id)).unwrap();
    let ctx = root.extend_hypothesis(hyp_r);
    let goal_sc = ctx.scoped_term(&goal_term).unwrap();
    let mut auto_imports = Vec::new();
    let proof = obvious_prove_with_notions(
        &ctx,
        &[],
        &notions,
        &mut auto_imports,
        &goal_sc,
        ObviousLimits::default(),
    )
    .expect("right disjunct R must prove goal");
    assert_eq!(proof.statement(), &goal_sc);
    assert!(
        auto_imports.is_empty(),
        "R3-G3-10: failed left disjunct MUST truncate speculative notion auto_imports, got {} stale entries",
        auto_imports.len()
    );
}

#[test]
fn r9_g3_11_tight_focused_work_budget_exhausts_cleanly() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let q_id = closure.register("Q", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let gt = closure.global_typing();
    let root = ProofContext::root(foundation, gt);

    let px = CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(1));
    let qy = CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0));
    let qx = CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(1));
    let mut prem = qy;
    for _ in 0..100 {
        prem = CanonicalTerm::and(px.clone(), prem);
    }
    let rule_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(CoreType::Set, CanonicalTerm::imp(prem, qx)),
    );
    let mut ctx = root;
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&rule_term).unwrap());
    let mut cur_t = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    for _ in 0..30 {
        let fact = CanonicalTerm::app(CanonicalTerm::Global(p_id), cur_t.clone());
        let sc = ctx.scoped_term(&fact).unwrap();
        ctx = ctx.extend_hypothesis(sc);
        cur_t = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                cur_t.clone(),
            ),
            cur_t,
        );
    }
    let goal_term = CanonicalTerm::app(
        CanonicalTerm::Global(q_id),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
    );
    let goal_sc = ctx.scoped_term(&goal_term).unwrap();
    let tight_budget = ObviousBudget {
        focused_work_limit: 40,
        refutation_work_limit: 40,
        ..ObviousBudget::default()
    };
    let report = obvious_prove_detailed(ObviousRequest {
        ctx: &ctx,
        imports: &[],
        definition_map: None,
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: None,
        goal: &goal_sc,
        requirement: ProofRequirement::AnyObviousProof,
        budget: tight_budget,
        policy: SearchPolicy::production(),
        max_depth: 4,
    });
    assert!(
        report
            .result
            .as_ref()
            .is_err_and(ObviousError::is_work_exhausted),
        "tight budget must exhaust cleanly with ResourceExhausted, got {:?}",
        report.result
    );
}

#[test]
fn obvious_extended_rule_projection_conjunction_under_forall_replays() {
    // Mirrors `obvious-extended-rules.tex` (`obvious_projected_cases`):
    // rule: ∀x. ((P(x) ∧ R(x) → S(x)) ∧ (Q(x) ∧ R(x) → S(x)))
    // goal: ∀a. (P(a) ∨ Q(a)) → R(a) → S(a)
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let q_id = closure.register("Q", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let r_id = closure.register("R", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let s_id = closure.register("S", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let gt = closure.global_typing();
    let app = |g, x| CanonicalTerm::app(CanonicalTerm::Global(g), x);

    let x = CanonicalTerm::Bound(0);
    let rule = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::and(
            CanonicalTerm::imp(
                CanonicalTerm::and(app(p_id, x.clone()), app(r_id, x.clone())),
                app(s_id, x.clone()),
            ),
            CanonicalTerm::imp(
                CanonicalTerm::and(app(q_id, x.clone()), app(r_id, x.clone())),
                app(s_id, x.clone()),
            ),
        ),
    );
    let rule_fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &rule)
        .unwrap()
        .close()
        .unwrap();

    let goal = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::or(app(p_id, x.clone()), app(q_id, x.clone())),
            CanonicalTerm::imp(app(r_id, x.clone()), app(s_id, x)),
        ),
    );
    prove_and_replay(&closure, &[rule_fact], &goal);
}

#[test]
fn obvious_hinted_universals_with_64_noise_hypotheses_replays() {
    // ∀x. (A(x) ∨ B(x)) with 64 unrelated noise hypotheses, plus ¬A(c) ⊢ B(c).
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let a_id = closure.register("A", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let b_id = closure.register("B", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let n_id = closure.register("N", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let c_id = closure.register("c", CoreType::Set, None);
    let mut noise_consts = Vec::new();
    for i in 0..64 {
        noise_consts.push(closure.register(format!("k{i}"), CoreType::Set, None));
    }
    let gt = closure.global_typing();
    let mut ctx = ProofContext::root(foundation.clone(), gt.clone());

    for &k in &noise_consts {
        let nf = CanonicalTerm::app(CanonicalTerm::Global(n_id), CanonicalTerm::Global(k));
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&nf).unwrap());
    }
    let univ = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::or(
            CanonicalTerm::app(CanonicalTerm::Global(a_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::app(CanonicalTerm::Global(b_id), CanonicalTerm::Bound(0)),
        ),
    );
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&univ).unwrap());
    let neg_ac = CanonicalTerm::not(CanonicalTerm::app(
        CanonicalTerm::Global(a_id),
        CanonicalTerm::Global(c_id),
    ));
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&neg_ac).unwrap());

    let goal_term = CanonicalTerm::app(CanonicalTerm::Global(b_id), CanonicalTerm::Global(c_id));
    let goal_sc = ctx.scoped_term(&goal_term).unwrap();
    let built = obvious_prove(&ctx, &goal_sc, ObviousLimits::default())
        .expect("HintedUniversals(32, 128) must focus on c despite 64 noise terms");
    let replayed = replay_derivation(
        &foundation,
        &gt,
        &[],
        ctx.types(),
        ctx.hypotheses(),
        built.derivation(),
    )
    .expect("kernel replay must succeed");
    assert_eq!(replayed, goal_sc);
}

#[test]
fn obvious_supplied_existentials_with_64_noise_and_canonical_def_requirement() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let d_id = closure.register("D", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let e_id = closure.register("E", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let f_id = closure.register(
        "f",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let a_id = closure.register("a", CoreType::Set, None);
    let b_id = closure.register("b", CoreType::Set, None);
    let gt = closure.global_typing();

    // 1. MustUseCanonicalDefinition rejects `∅ = ∅` and unused def, accepts genuine def unfold.
    let def_d = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Prop,
                CanonicalTerm::app(CanonicalTerm::Global(d_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(e_id), CanonicalTerm::Bound(0)),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    let mut def_map = DefinitionViewMap::new();
    def_map.insert(d_id, vec![def_d]);

    let root = ProofContext::root(foundation.clone(), gt.clone());
    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let refl_goal = root
        .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, empty.clone(), empty))
        .unwrap();
    let mut auto_imports = Vec::new();
    let rep_reject = obvious_prove_detailed(ObviousRequest {
        ctx: &root,
        imports: &[],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(&mut auto_imports),
        goal: &refl_goal,
        requirement: ProofRequirement::MustUseCanonicalDefinition,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 6,
    });
    assert_eq!(
        rep_reject.result,
        Err(ObviousError::CanonicalDefinitionEvidenceRequired)
    );
    assert!(auto_imports.is_empty());

    // Genuine canonical definition unfold succeeds and replays: E(a) ⊢ D(a).
    let ctx_ea = root.extend_hypothesis(
        root.scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(e_id),
            CanonicalTerm::Global(a_id),
        ))
        .unwrap(),
    );
    let da_goal = ctx_ea
        .scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(d_id),
            CanonicalTerm::Global(a_id),
        ))
        .unwrap();
    let rep_ok = obvious_prove_detailed(ObviousRequest {
        ctx: &ctx_ea,
        imports: &[],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(&mut auto_imports),
        goal: &da_goal,
        requirement: ProofRequirement::MustUseCanonicalDefinition,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 6,
    });
    let built = rep_ok
        .result
        .expect("canonical definition unfold must succeed");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &auto_imports,
            ctx_ea.types(),
            ctx_ea.hypotheses(),
            built.derivation(),
        )
        .unwrap(),
        da_goal
    );

    // 2. DefinitionExactView higher-order congruence: `f = λx,y. x` proves `P(f(a, b))` from `P(a)`!
    let f_exact = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::eq_term(
            CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
            CanonicalTerm::Global(f_id),
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(1)),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    assert_eq!(
        classify_definition_view_kind(f_exact.term()),
        DefinitionViewKind::Exact
    );
    let mut f_map = DefinitionViewMap::new();
    f_map.insert(f_id, vec![f_exact]);
    let ctx_pa = root.extend_hypothesis(
        root.scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(p_id),
            CanonicalTerm::Global(a_id),
        ))
        .unwrap(),
    );
    let p_fab = ctx_pa
        .scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(p_id),
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(f_id), CanonicalTerm::Global(a_id)),
                CanonicalTerm::Global(b_id),
            ),
        ))
        .unwrap();
    let mut f_auto = Vec::new();
    let built_exact = obvious_prove_with_definition_views(
        &ctx_pa,
        &[],
        &f_map,
        &mut f_auto,
        &p_fab,
        ObviousLimits::default(),
    )
    .expect("Exact definition view + PredicateArgument must prove P(f(a, b)) from P(a)");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &f_auto,
            ctx_pa.types(),
            ctx_pa.hypotheses(),
            built_exact.derivation(),
        )
        .unwrap(),
        p_fab
    );

    // 3. SuppliedExistentials(2) with 64 noise hypotheses:
    //    (∃x. ∃y. x = y ∧ P(y)) ⊢ ∃z. P(z)
    let mut ctx_ex = root;
    for _ in 0..64 {
        let eq_aa = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Global(a_id),
            CanonicalTerm::Global(a_id),
        );
        ctx_ex = ctx_ex.extend_hypothesis(ctx_ex.scoped_term(&eq_aa).unwrap());
    }
    let nested_ex = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            ),
        ),
    );
    ctx_ex = ctx_ex.extend_hypothesis(ctx_ex.scoped_term(&nested_ex).unwrap());
    let goal_ex = ctx_ex
        .scoped_term(&CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
        ))
        .unwrap();
    let built_ex = obvious_prove(&ctx_ex, &goal_ex, ObviousLimits::default())
        .expect("SuppliedExistentials(2) must open nested existentials past 64 noise hyps");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &[],
            ctx_ex.types(),
            ctx_ex.hypotheses(),
            built_ex.derivation(),
        )
        .unwrap(),
        goal_ex
    );
}

#[test]
fn obvious_r14_cited_unfold_alias_norm_multi_witness_and_no_dead_beta_canon() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let q_id = closure.register("Q", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let d_id = closure.register("D", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let r_id = closure.register(
        "R",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(
                CoreType::Set,
                CoreType::arrow(CoreType::Set, CoreType::Prop),
            ),
        ),
        None,
    );
    let p2_id = closure.register(
        "P2",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let f1_id = closure.register("f1", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let f3_id = closure.register(
        "f3",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        ),
        None,
    );
    let gen_id = closure.register(
        "gen",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        ),
        None,
    );
    let a_id = closure.register("a", CoreType::Set, None);
    let b_id = closure.register("b", CoreType::Set, None);
    let c_id = closure.register("c", CoreType::Set, None);
    let g_id = closure.register("g", CoreType::Set, None);
    let h_id = closure.register("h", CoreType::Set, None);
    let k_id = closure.register("k", CoreType::Set, None);
    let gt = closure.global_typing();
    let root = ProofContext::root(foundation.clone(), gt.clone());
    let freeze = |t: &CanonicalTerm<GlobalId>| {
        check_scoped_canonical_core(&gt, &CoreContext::empty(), t)
            .unwrap()
            .close()
            .unwrap()
    };

    // (a) FocusedCitedDefinitions: 0-ary cited P(c) unfolds via ∀x. P(x) = Q(x) to prove Q(c).
    let def_p = freeze(&CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::eq_term(
            CoreType::Prop,
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
        ),
    ));
    let fact_pc = freeze(&CanonicalTerm::app(
        CanonicalTerm::Global(p_id),
        CanonicalTerm::Global(c_id),
    ));
    let mut def_map = DefinitionViewMap::new();
    def_map.insert(p_id, vec![def_p]);
    let mut auto_imports = vec![fact_pc.clone()];
    let goal_qc = root
        .scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(q_id),
            CanonicalTerm::Global(c_id),
        ))
        .unwrap();
    let rep_a = obvious_prove_detailed(ObviousRequest {
        ctx: &root,
        imports: &[(ImportIx(0), fact_pc)],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(&mut auto_imports),
        goal: &goal_qc,
        requirement: ProofRequirement::AnyObviousProof,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 6,
    });
    let pf_a = rep_a
        .result
        .expect("0-ary cited predicate definition must unfold to prove Q(c)");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &auto_imports,
            root.types(),
            root.hypotheses(),
            pf_a.derivation()
        )
        .unwrap(),
        goal_qc
    );

    // (b) complete_focused_subst_via_cited_rules: R(s, ?x, ?g) -> D(s) paired with R(gen(g, a, b), a, g).
    let rule_rd = freeze(&CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Global(r_id),
                                CanonicalTerm::Bound(2),
                            ),
                            CanonicalTerm::Bound(1),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::app(CanonicalTerm::Global(d_id), CanonicalTerm::Bound(2)),
                ),
            ),
        ),
    ));
    let gen_gab = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Global(gen_id), CanonicalTerm::Global(g_id)),
            CanonicalTerm::Global(a_id),
        ),
        CanonicalTerm::Global(b_id),
    );
    let fact_r = freeze(&CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Global(r_id), gen_gab.clone()),
            CanonicalTerm::Global(a_id),
        ),
        CanonicalTerm::Global(g_id),
    ));
    let goal_d = root
        .scoped_term(&CanonicalTerm::app(CanonicalTerm::Global(d_id), gen_gab))
        .unwrap();
    let imps_b = vec![fact_r.clone(), rule_rd.clone()];
    let pf_b = obvious_prove_with_imports(
        &root,
        &[(ImportIx(0), fact_r), (ImportIx(1), rule_rd)],
        &goal_d,
        ObviousLimits::default(),
    )
    .expect("cited conclusion template must fill unbound existential-in-premise slots");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &imps_b,
            root.types(),
            root.hypotheses(),
            pf_b.derivation()
        )
        .unwrap(),
        goal_d
    );

    // (c) try_alias_normalized_backward_chain: local C = k + cited ∀x. P2(f1(k), x) ⊢ P2(f1(C), a).
    let rule_p2 = freeze(&CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Global(p2_id),
                CanonicalTerm::app(CanonicalTerm::Global(f1_id), CanonicalTerm::Global(k_id)),
            ),
            CanonicalTerm::Bound(0),
        ),
    ));
    let ctx_alias = root.extend_binder(CoreType::Set).extend_hypothesis(
        root.extend_binder(CoreType::Set)
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Global(k_id),
            ))
            .unwrap(),
    );
    let goal_p2 = ctx_alias
        .scoped_term(&CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Global(p2_id),
                CanonicalTerm::app(CanonicalTerm::Global(f1_id), CanonicalTerm::Bound(0)),
            ),
            CanonicalTerm::Global(a_id),
        ))
        .unwrap();
    let pf_c = obvious_prove_with_imports(
        &ctx_alias,
        &[(ImportIx(0), rule_p2.clone())],
        &goal_p2,
        ObviousLimits::default(),
    )
    .expect("alias-normalized backward chain must prove P2(f1(C), a)");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &[rule_p2],
            ctx_alias.types(),
            ctx_alias.hypotheses(),
            pf_c.derivation(),
        )
        .unwrap(),
        goal_p2
    );

    // A cited rule for R(f(x), f(y)) must match R(u, v) using both Let
    // equalities, even when no refutation search is available.
    let app = |t| CanonicalTerm::app(CanonicalTerm::Global(f1_id), t);
    let rel = |x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(p2_id), x), y);
    let rule = freeze(&CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            rel(app(CanonicalTerm::Bound(1)), app(CanonicalTerm::Bound(0))),
        ),
    ));
    let vars = root
        .extend_binder(CoreType::Set)
        .extend_binder(CoreType::Set);
    let binding = |i, g| {
        vars.scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(i),
            app(CanonicalTerm::Global(g)),
        ))
        .unwrap()
    };
    let first = vars.extend_hypothesis(binding(1, a_id));
    let both = first.extend_hypothesis(binding(0, b_id));
    let goal = vars
        .scoped_term(&rel(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)))
        .unwrap();
    let prove = |ctx: &ProofContext<GlobalId>, positions: &[usize]| {
        obvious_prove_detailed(ObviousRequest {
            ctx,
            imports: &[(ImportIx(0), rule.clone())],
            definition_map: None,
            definition_views: &[],
            local_def_outer_positions: positions,
            notions: None,
            auto_imports: None,
            goal: &goal,
            requirement: ProofRequirement::AnyObviousProof,
            budget: ObviousBudget {
                refutation_work_limit: 0,
                ..ObviousBudget::default()
            },
            policy: SearchPolicy::production(),
            max_depth: 1,
        })
        .result
    };
    assert!(prove(&first, &[0]).is_err());
    let proof = prove(&both, &[0, 1]).unwrap();
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &[rule],
            both.types(),
            both.hypotheses(),
            proof.derivation(),
        )
        .unwrap(),
        goal
    );

    // (d) Multi-witness equality hints: f3(g, a, b) = c ⊢ ∃x, y. f3(g, x, y) = c,
    //     and mismatched ground arg h ≠ g stays rejected.
    let f3_gab = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Global(f3_id), CanonicalTerm::Global(g_id)),
            CanonicalTerm::Global(a_id),
        ),
        CanonicalTerm::Global(b_id),
    );
    let ctx_mw = root.extend_hypothesis(
        root.scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            f3_gab,
            CanonicalTerm::Global(c_id),
        ))
        .unwrap(),
    );
    let goal_mw = ctx_mw
        .scoped_term(&CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Global(f3_id),
                                CanonicalTerm::Global(g_id),
                            ),
                            CanonicalTerm::Bound(1),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Global(c_id),
                ),
            ),
        ))
        .unwrap();
    let pf_d = obvious_prove(&ctx_mw, &goal_mw, ObviousLimits::default())
        .expect("multi-witness equality hint must solve ∃x, y. f3(g, x, y) = c");
    assert_eq!(
        replay_derivation(
            &foundation,
            &gt,
            &[],
            ctx_mw.types(),
            ctx_mw.hypotheses(),
            pf_d.derivation()
        )
        .unwrap(),
        goal_mw
    );
    let bad_mw = ctx_mw
        .scoped_term(&CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Global(f3_id),
                            CanonicalTerm::Global(h_id),
                        ),
                        CanonicalTerm::Global(a_id),
                    ),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Global(c_id),
            ),
        ))
        .unwrap();
    assert!(obvious_prove(&ctx_mw, &bad_mw, ObviousLimits::default()).is_err());

    // (e) MustUseCanonicalDefinition rejects reflexive local-def bounce `∅ = z = ∅`
    //     and dead-beta-redex unused hypothesis unfolding `P(a), z = ∅ ⊬ ∅ = ∅`.
    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let ctx_dead = root
        .extend_binder(CoreType::Set)
        .extend_hypothesis(
            root.extend_binder(CoreType::Set)
                .scoped_term(&CanonicalTerm::app(
                    CanonicalTerm::Global(p_id),
                    CanonicalTerm::Global(a_id),
                ))
                .unwrap(),
        )
        .extend_hypothesis(
            root.extend_binder(CoreType::Set)
                .scoped_term(&CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    empty.clone(),
                ))
                .unwrap(),
        );
    let goal_refl = ctx_dead
        .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, empty.clone(), empty))
        .unwrap();
    let mut dead_auto = Vec::new();
    let rep_dead = obvious_prove_detailed(ObviousRequest {
        ctx: &ctx_dead,
        imports: &[],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[1],
        notions: None,
        auto_imports: Some(&mut dead_auto),
        goal: &goal_refl,
        requirement: ProofRequirement::MustUseCanonicalDefinition,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 6,
    });
    assert_eq!(
        rep_dead.result,
        Err(ObviousError::CanonicalDefinitionEvidenceRequired),
        "unused P(a) unfold and local-def z=∅ bounce must not satisfy MustUseCanonicalDefinition"
    );
    assert!(dead_auto.is_empty());
}

#[test]
fn obvious_r14_g3_f1_f2_f6_f7_f8_f10_g6_p2_10_and_g7_p2_8_regressions() {
    use super::equality::EqualityState;
    use super::match_term::compile_projected_rules;
    use super::search::{FormulaId, TermId};
    use std::collections::BTreeMap;

    // 1. G3-F1: non-reflexive detour bounce (`x -> ∅ -> z -> ∅`) and canonical self-loop (`c = c`)
    //    must NEVER satisfy `equality_supported_path` (`MustUseCanonicalDefinition`).
    let mut eq = EqualityState::<u32>::new(4);
    let (tx, tempty, tz) = (TermId(0), TermId(1), TermId(2));
    let mut work = 10_000usize;
    assert!(eq
        .record_equality(tx, tempty, 1, false, true, &mut work)
        .unwrap()
        .is_none());
    assert!(eq
        .record_equality(tz, tempty, 2, true, true, &mut work)
        .unwrap()
        .is_none());
    assert!(eq
        .record_equality(tx, tx, 3, true, true, &mut work)
        .unwrap()
        .is_none());
    assert!(
        eq.equality_supported_path(tx, tempty, &mut work)
            .unwrap()
            .is_none(),
        "R14-G3-F1: non-reflexive x = ∅ must not bounce through unused canonical z = ∅ or self-loop"
    );
    // Genuine simple canonical path `x -> ∅ -> z` MUST succeed!
    let p_xz = eq
        .equality_supported_path(tx, tz, &mut work)
        .unwrap()
        .expect("genuine canonical path x = z must succeed");
    assert!(p_xz.steps.iter().any(|s| s.is_canonical));

    // 2. G7-P2-8: circular `class_members` enumerates all merged elements in O(min(|class|, cap)),
    //    and `record_polarity` / `merge_class_watchers_and_check` preserve watcher maps on clash.
    let members = eq.class_members(tx, 8);
    assert_eq!(members.len(), 3);
    assert!(members.contains(&tx) && members.contains(&tempty) && members.contains(&tz));
    let mut eq2 = EqualityState::<u32>::new(2);
    let mut w2 = 1_000usize;
    assert!(eq2
        .record_polarity(TermId(0), FormulaId(0), true, 10, false, false, &mut w2)
        .unwrap()
        .is_none());
    assert!(eq2
        .record_polarity(TermId(1), FormulaId(1), false, 11, false, false, &mut w2)
        .unwrap()
        .is_none());
    assert!(eq2
        .record_equality(TermId(0), TermId(1), 12, false, false, &mut w2)
        .unwrap()
        .is_some());

    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = closure.register("P", CoreType::arrow(CoreType::Set, CoreType::Prop), None);
    let foo_body = CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
    );
    let foo_frozen = felix_core::check_canonical_core(&closure.global_typing(), &foo_body).unwrap();
    let foo_id = closure.register(
        "Foo",
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        Some(foo_frozen),
    );
    let a_id = closure.register("a", CoreType::Set, None);
    let q_id = closure.register("Q", CoreType::Prop, None);
    let r_id = closure.register("R", CoreType::Prop, None);
    let or_def_body = CanonicalTerm::or(CanonicalTerm::Global(q_id), CanonicalTerm::Global(r_id));
    let or_def_frozen =
        felix_core::check_canonical_core(&closure.global_typing(), &or_def_body).unwrap();
    let or_def_id = closure.register("OrDef", CoreType::Prop, Some(or_def_frozen));
    let gt = closure.global_typing();
    let root = ProofContext::root(foundation.clone(), gt.clone());

    let foo_eq = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Prop,
                CanonicalTerm::app(CanonicalTerm::Global(foo_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            ),
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    let or_eq = check_scoped_canonical_core(
        &gt,
        &CoreContext::empty(),
        &CanonicalTerm::eq_term(
            CoreType::Prop,
            CanonicalTerm::Global(or_def_id),
            or_def_body,
        ),
    )
    .unwrap()
    .close()
    .unwrap();
    let mut def_map: BTreeMap<GlobalId, Vec<FrozenCheckedCore<GlobalId>>> = BTreeMap::new();
    def_map.insert(foo_id, vec![foo_eq]);
    def_map.insert(or_def_id, vec![or_eq]);

    // 3. G3-F2: dead-beta-redex canonical laundering on `Foo(a) ⊢ ∃y:Set. y = y by definition`
    //    and `Foo(a) ⊢ (∃y:Set. y = y) ∧ ⊤ by definition` MUST be rejected!
    let ctx_foo = root.extend_hypothesis(
        root.scoped_term(&CanonicalTerm::app(
            CanonicalTerm::Global(foo_id),
            CanonicalTerm::Global(a_id),
        ))
        .unwrap(),
    );
    let ex_refl = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(0),
            CanonicalTerm::Bound(0),
        ),
    );
    for g_term in [
        ex_refl.clone(),
        CanonicalTerm::and(ex_refl, CanonicalTerm::Truth),
    ] {
        let g_sc = ctx_foo.scoped_term(&g_term).unwrap();
        let mut auto = Vec::new();
        let rep = obvious_prove_detailed(ObviousRequest {
            ctx: &ctx_foo,
            imports: &[],
            definition_map: Some(&def_map),
            definition_views: &[],
            local_def_outer_positions: &[],
            notions: None,
            auto_imports: Some(&mut auto),
            goal: &g_sc,
            requirement: ProofRequirement::MustUseCanonicalDefinition,
            budget: ObviousBudget::default(),
            policy: SearchPolicy::production(),
            max_depth: 6,
        });
        assert_eq!(
            rep.result,
            Err(ObviousError::CanonicalDefinitionEvidenceRequired),
            "R14-G3-F2: unused Foo(a) unfold must not launder canonical evidence"
        );
    }

    // 4. G3-F10: beta split of canonical definition `OrDef := Q ∨ R` propagates canonical support
    //    so `OrDef, Q → P(a), R → P(a) ⊢ P(a) by definition` succeeds and replays in kernel!
    let pa = CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Global(a_id));
    let ctx_or = root
        .extend_hypothesis(root.scoped_term(&CanonicalTerm::Global(or_def_id)).unwrap())
        .extend_hypothesis(
            root.scoped_term(&CanonicalTerm::imp(CanonicalTerm::Global(q_id), pa.clone()))
                .unwrap(),
        )
        .extend_hypothesis(
            root.scoped_term(&CanonicalTerm::imp(CanonicalTerm::Global(r_id), pa.clone()))
                .unwrap(),
        );
    let g_pa = ctx_or.scoped_term(&pa).unwrap();
    let mut or_auto = Vec::new();
    let rep_or = obvious_prove_detailed(ObviousRequest {
        ctx: &ctx_or,
        imports: &[],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(&mut or_auto),
        goal: &g_pa,
        requirement: ProofRequirement::MustUseCanonicalDefinition,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 6,
    });
    let pf_or = rep_or
        .result
        .expect("R14-G3-F10: canonical beta split OrDef -> Q ∨ R must preserve canonical support");
    assert!(
        !or_auto.is_empty(),
        "canonical OrDef view must be imported and used"
    );
    let closed_or = replay_derivation(
        &foundation,
        &gt,
        &or_auto,
        ctx_or.types(),
        ctx_or.hypotheses(),
        pf_or.derivation(),
    )
    .unwrap();
    assert_eq!(closed_or, g_pa);

    // 5. G3-F8: diamond `And` DAG in `compile_projected_rules` terminates instantly (no 2^N hang).
    let mut dag = CanonicalTerm::Global(q_id);
    for _ in 0..45 {
        let arc = std::sync::Arc::new(dag);
        dag = CanonicalTerm::And(std::sync::Arc::clone(&arc), arc);
    }
    let rules = compile_projected_rules(&dag, 64);
    assert!(rules.len() <= 64);

    // 6. G3-F6: diamond `And` DAG goal under `by definition` terminates quickly without 2^N hang.
    let mut t_dag = CanonicalTerm::Truth;
    for _ in 0..35 {
        let arc = std::sync::Arc::new(t_dag);
        t_dag = CanonicalTerm::And(std::sync::Arc::clone(&arc), arc);
    }
    let g_tdag = root.scoped_term(&t_dag).unwrap();
    let mut tdag_auto = Vec::new();
    let tight = ObviousBudget {
        focused_work_limit: 8_192,
        refutation_work_limit: 8_192,
        ..Default::default()
    };
    let rep_tdag = obvious_prove_detailed(ObviousRequest {
        ctx: &root,
        imports: &[],
        definition_map: Some(&def_map),
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(&mut tdag_auto),
        goal: &g_tdag,
        requirement: ProofRequirement::MustUseCanonicalDefinition,
        budget: tight,
        policy: SearchPolicy::production(),
        max_depth: 4,
    });
    assert!(rep_tdag.result.is_err());

    // 7. G6-P2-10: 65-deep universal `∀x_1..x_{65}:Set. x_1 = x_1` succeeds without artificial 64-binder cap.
    let mut deep_fa = CanonicalTerm::eq_term(
        CoreType::Set,
        CanonicalTerm::Bound(64),
        CanonicalTerm::Bound(64),
    );
    for _ in 0..65 {
        deep_fa = CanonicalTerm::forall(CoreType::Set, deep_fa);
    }
    prove_and_replay(&closure, &[], &deep_fa);
}

/// The second f(x) is already interned, yet its visit must still debit one unit.
#[test]
fn catalogue_retains_postorder_admissions_and_partial_work() {
    use super::search::{Catalogue, TermId};
    use CanonicalTerm::Global;
    let app = CanonicalTerm::app;
    let mut closure = ObjectClosure::new();
    let r = closure.register(
        "R",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let f = closure.register("f", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let x = closure.register("x", CoreType::Set, None);
    let ctx = ProofContext::root(checked_foundation().unwrap(), closure.global_typing());
    let fx = app(Global(f), Global(x));
    let target = ctx
        .scoped_term(&app(app(Global(r), fx.clone()), fx))
        .unwrap();

    let steps = [3, 5, 6, 7, 8, 10];
    for cap in 0..=6 {
        for budget in 0..=11 {
            let mut cat = Catalogue::new(cap);
            let mut work = budget;
            let kind = ObviousLimit::RefutationWorkLimit;
            let result = cat.intern_term_recursive(&ctx, &target, &mut work, kind);
            let charged = budget.min(steps.get(cap).copied().unwrap_or(10));
            assert_eq!(work, budget - charged);
            assert_eq!(
                cat.term_count(),
                steps.iter().take(cap).filter(|&&n| n <= charged).count()
            );
            if cap < 6 && charged == steps[cap] {
                assert_eq!(
                    result,
                    Err(ObviousError::ResourceExhausted(
                        ObviousLimit::GroundTermLimit
                    ))
                );
            } else if charged < 10 {
                assert_eq!(result, Err(ObviousError::ResourceExhausted(kind)));
            } else {
                assert_eq!(result, Ok(TermId(5)));
                assert_eq!(
                    cat.app_terms(),
                    &[
                        (TermId(3), TermId(1), TermId(2)),
                        (TermId(4), TermId(0), TermId(3)),
                        (TermId(5), TermId(4), TermId(3)),
                    ]
                );
                assert_eq!(
                    cat.intern_term_recursive(&ctx, &target, &mut work, kind),
                    result
                );
                assert_eq!(work, budget - charged);
            }
        }
    }
}

#[test]
fn catalogued_matches_preserve_substitutions_and_fuel() {
    use super::equality::EqualityState;
    use super::match_term::{ematch_catalogued, ematch_pattern};
    use super::search::Catalogue;
    use CanonicalTerm::{Bound, Global};
    let app = CanonicalTerm::app;
    let mut closure = ObjectClosure::new();
    let f = closure.register("f", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let x = closure.register("x", CoreType::Set, None);
    let ctx = ProofContext::root(checked_foundation().unwrap(), closure.global_typing());
    let fx = app(Global(f), Global(x));
    let target = ctx.scoped_term(&app(Global(f), fx.clone())).unwrap();
    let mut cat = Catalogue::new(16);
    let mut work = 1024;
    let root = cat
        .intern_term_recursive(&ctx, &target, &mut work, ObviousLimit::RefutationWorkLimit)
        .unwrap();
    let x_id = cat.lookup_term(&Global(x)).unwrap();
    let fx_id = cat.lookup_term(&fx).unwrap();
    let mut eq = EqualityState::<u32>::new(cat.term_count());
    eq.record_equality(x_id, fx_id, 1, false, false, &mut work)
        .unwrap();
    for id in [x_id, fx_id, root] {
        for p in [
            Bound(0),
            app(Global(f), Bound(0)),
            app(Bound(1), app(Global(f), Bound(0))),
        ] {
            for budget in 0..=12 {
                for initial in [[None, None], [None, Some(x_id)], [None, Some(root)]] {
                    let (mut a, mut b) = (initial, initial);
                    let (mut wa, mut wb) = (budget, budget);
                    let direct =
                        ematch_pattern(&p, &cat.term(id).term, 2, &cat, &eq, &mut a, &mut wa);
                    let indexed = ematch_catalogued(&p, id, 2, &cat, &eq, &mut b, &mut wb);
                    assert_eq!((direct, a, wa), (indexed, b, wb));
                }
            }
        }
    }
}

#[test]
fn catalogued_alternate_uses_its_own_argument_and_exact_fuel() {
    use super::equality::EqualityState;
    use super::match_term::ematch_catalogued;
    use super::search::Catalogue;
    use CanonicalTerm::{Bound, Global};

    let mut closure = ObjectClosure::new();
    let ty = CoreType::arrow(CoreType::Set, CoreType::Set);
    let f = closure.register("f", ty.clone(), None);
    let g = closure.register("g", ty, None);
    let x = closure.register("x", CoreType::Set, None);
    let y = closure.register("y", CoreType::Set, None);
    let ctx = ProofContext::root(checked_foundation().unwrap(), closure.global_typing());
    let mut cat = Catalogue::new(16);
    let mut work = 128;
    let kind = ObviousLimit::RefutationWorkLimit;
    let fx = ctx
        .scoped_term(&CanonicalTerm::app(Global(f), Global(x)))
        .unwrap();
    let gy = ctx
        .scoped_term(&CanonicalTerm::app(Global(g), Global(y)))
        .unwrap();
    let fx_id = cat
        .intern_term_recursive(&ctx, &fx, &mut work, kind)
        .unwrap();
    let gy_id = cat
        .intern_term_recursive(&ctx, &gy, &mut work, kind)
        .unwrap();
    let x_id = cat.lookup_term(&Global(x)).unwrap();
    let y_id = cat.lookup_term(&Global(y)).unwrap();
    let mut eq = EqualityState::<u32>::new(cat.term_count());
    eq.record_equality(fx_id, gy_id, 1, false, false, &mut work)
        .unwrap();
    assert!(!eq.are_equal(x_id, y_id));

    // Visit the application, reject f, match g, then bind the argument of g.
    let pattern = CanonicalTerm::app(Global(g), Bound(0));
    for (mut fuel, expected) in [(3, None), (4, Some(y_id))] {
        let mut subst = [None];
        let matched = ematch_catalogued(&pattern, fx_id, 1, &cat, &eq, &mut subst, &mut fuel);
        assert_eq!((matched, subst, fuel), (expected.is_some(), [expected], 0));
    }
}

#[test]
fn catalogued_match_cannot_capture_lambda_local_as_ambient_binder() {
    use super::equality::EqualityState;
    use super::match_term::ematch_catalogued;
    use super::search::Catalogue;
    use CanonicalTerm::Bound;

    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        ObjectClosure::new().global_typing(),
    )
    .extend_binder(CoreType::Set);
    let mut cat = Catalogue::new(16);
    let mut work = 128;
    let kind = ObviousLimit::RefutationWorkLimit;
    cat.seed_context_binders(&ctx, &mut work, kind).unwrap();
    let ambient = cat.lookup_term(&Bound(0)).unwrap();
    let pattern = CanonicalTerm::lam(CoreType::Set, Bound(1));
    for (index, expected) in [(0, None), (1, Some(ambient))] {
        let lambda = ctx
            .scoped_term(&CanonicalTerm::lam(CoreType::Set, Bound(index)))
            .unwrap();
        let id = cat
            .intern_term_recursive(&ctx, &lambda, &mut work, kind)
            .unwrap();
        let eq = EqualityState::<u32>::new(cat.term_count());
        let mut subst = [None];
        let mut fuel = 2;
        let matched = ematch_catalogued(&pattern, id, 1, &cat, &eq, &mut subst, &mut fuel);
        assert_eq!((matched, subst, fuel), (expected.is_some(), [expected], 0));
    }
}
