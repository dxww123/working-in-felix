use super::*;
use felix_core::{
    check_scoped_canonical_core, checked_foundation, CoreContext, CoreIntrinsicTag, CoreType,
};
use felix_kernel::replay_closed_derivation;

use crate::identity::ObjectClosure;

fn make_pred(closure: &mut ObjectClosure, name: &str, arity: usize) -> GlobalId {
    let mut ty = CoreType::Prop;
    for _ in 0..arity {
        ty = CoreType::arrow(CoreType::Set, ty);
    }
    closure.register(name, ty, None)
}

#[test]
fn indexed_provider_chain_uses_aliases_before_enumerating_free_parameters() {
    let mut objects = ObjectClosure::new();
    let ordered = make_pred(&mut objects, "ordered", 1);
    let topology = make_pred(&mut objects, "topology", 1);
    let measurable = make_pred(&mut objects, "measurable", 1);
    let order = objects.register("order", CoreType::Set, None);
    let unary = CoreType::arrow(CoreType::Set, CoreType::Set);
    let top = objects.register("top", unary.clone(), None);
    let borel = objects.register("borel", unary, None);
    let unrelated: Vec<_> = (0..8)
        .map(|i| make_pred(&mut objects, &format!("unrelated{i}"), 2))
        .collect();
    let gt = objects.global_typing();
    let mut registry = NotionRegistry::new();
    let app = |f, x| CanonicalTerm::app(CanonicalTerm::Global(f), x);
    let mut register = |name: &str, term| {
        let fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &term)
            .unwrap()
            .close()
            .unwrap();
        registry.classify_and_register(name, fact);
    };
    register("order", app(ordered, CanonicalTerm::Global(order)));
    let x = CanonicalTerm::Bound(0);
    for (name, prerequisite, operation, result) in [
        ("order_topology", ordered, top, topology),
        ("borel_space", topology, borel, measurable),
    ] {
        register(
            name,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    app(prerequisite, x.clone()),
                    app(result, app(operation, x.clone())),
                ),
            ),
        );
    }
    // A rule R(x, y) -> measurable(x) has no known R rows. Trying every
    // possible y for each such rule would consume the whole query budget.
    for (i, r) in unrelated.into_iter().enumerate() {
        register(
            &format!("other{i}"),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        CanonicalTerm::app(app(r, x.clone()), CanonicalTerm::Bound(1)),
                        app(measurable, x.clone()),
                    ),
                ),
            ),
        );
    }
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    for _ in 0..32 {
        ctx = ctx.extend_binder(CoreType::Set);
    }
    // P = order, Z = borel(top(P)).
    let p = CanonicalTerm::Bound(1);
    let z = CanonicalTerm::Bound(0);
    for (alias, value) in [
        (p.clone(), CanonicalTerm::Global(order)),
        (z.clone(), app(borel, app(top, p))),
    ] {
        let eq = ctx
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, alias, value))
            .unwrap();
        ctx = ctx.extend_hypothesis(eq);
    }
    let goal = ctx.scoped_term(&app(measurable, z)).unwrap();
    let mut imports = Vec::new();
    let limits = FormationSearchLimits {
        max_inference_inspections: 256,
        ..FormationSearchLimits::default()
    };
    prove_by_notion_auto_import_with_limits(&gt, &registry, &ctx, &mut imports, &goal, 8, limits)
        .expect("two provider steps and an aliased closed fact fit the indexed search budget");
    assert_eq!(imports.len(), 3);
}

#[test]
fn notion_proves_chained_backward_and_view_rules_with_kernel_replay() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = make_pred(&mut closure, "P", 1);
    let q_id = make_pred(&mut closure, "Q", 2);
    let r_id = make_pred(&mut closure, "R", 1);
    let f_id = closure.register("f", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let gt = closure.global_typing();

    // Rule 1 (NotionView): forall x:Set. P(x) -> Q(x, f(x))
    let r1_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(f_id), CanonicalTerm::Bound(0)),
            ),
        ),
    );
    let r1 = check_scoped_canonical_core(&gt, &CoreContext::empty(), &r1_term)
        .unwrap()
        .close()
        .unwrap();

    // Rule 2 (BackwardNotion, non-positional!): forall x,y:Set. P(x) -> Q(x, y) -> R(y)
    let r2_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::app(CanonicalTerm::Global(r_id), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    let r2 = check_scoped_canonical_core(&gt, &CoreContext::empty(), &r2_term)
        .unwrap()
        .close()
        .unwrap();

    let mut registry = NotionRegistry::new();
    registry.classify_and_register("r1", r1.clone());
    registry.classify_and_register("r2", r2.clone());
    assert_eq!(registry.total_rules(), 2);

    // Goal: forall a:Set. P(a) -> R(f(a))
    let goal_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::app(
                CanonicalTerm::Global(r_id),
                CanonicalTerm::app(CanonicalTerm::Global(f_id), CanonicalTerm::Bound(0)),
            ),
        ),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let pctx = ProofContext::root(foundation.clone(), gt.clone());
    let imports = vec![r1, r2];
    let built = prove_by_notion(&gt, &registry, &pctx, &imports, &goal_scoped, 6)
        .expect("prove_by_notion must discharge chained non-positional rules");

    let replayed =
        replay_closed_derivation(&foundation, &gt, &imports, built.derivation(), &goal_closed)
            .expect("kernel replay must succeed");
    assert_eq!(replayed, goal_closed);
}

#[test]
fn notion_proves_nullary_provider_and_beta_conversion_with_kernel_replay() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let is_set = make_pred(&mut closure, "IsSmall", 1);
    let gt = closure.global_typing();

    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let fact_term = CanonicalTerm::app(CanonicalTerm::Global(is_set), empty.clone());
    let fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &fact_term)
        .unwrap()
        .close()
        .unwrap();

    let mut registry = NotionRegistry::new();
    registry.classify_and_register("empty_small", fact.clone());

    // Goal: (\x:Set. IsSmall(x)) Empty /\ (Empty = Empty)
    let redex = CanonicalTerm::app(
        CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(is_set), CanonicalTerm::Bound(0)),
        ),
        empty.clone(),
    );
    let goal_term = CanonicalTerm::and(
        redex,
        CanonicalTerm::eq_term(CoreType::Set, empty.clone(), empty),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let pctx = ProofContext::root(foundation.clone(), gt.clone());
    let imports = vec![fact];
    let built = prove_by_notion(&gt, &registry, &pctx, &imports, &goal_scoped, 4)
        .expect("prove_by_notion must handle conjunction + beta conversion + nullary rule");

    let replayed =
        replay_closed_derivation(&foundation, &gt, &imports, built.derivation(), &goal_closed)
            .expect("kernel replay must succeed");
    assert_eq!(replayed, goal_closed);
}

#[test]
fn notion_proves_interleaved_forall_imp_rule_with_kernel_replay() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let p_id = make_pred(&mut closure, "P", 1);
    let q_id = make_pred(&mut closure, "Q", 2);
    let r_id = make_pred(&mut closure, "R", 2);
    let gt = closure.global_typing();

    // Interleaved rule: forall x:Set. P(x) -> (forall y:Set. Q(x, y) -> R(x, y))
    let rule_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(r_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            ),
        ),
    );
    let rule_fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &rule_term)
        .unwrap()
        .close()
        .unwrap();

    let mut registry = NotionRegistry::new();
    registry.classify_and_register("interleaved_r", rule_fact.clone());
    assert_eq!(registry.rules_for(&NotionHeadKey(r_id)).len(), 1);

    // Goal: forall a, b:Set. P(a) -> Q(a, b) -> R(a, b)
    let goal_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(r_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            ),
        ),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let pctx = ProofContext::root(foundation.clone(), gt.clone());
    let imports = vec![rule_fact];
    let built = prove_by_notion(&gt, &registry, &pctx, &imports, &goal_scoped, 6)
        .expect("prove_by_notion must discharge interleaved forall/imp rule");
    let replayed =
        replay_closed_derivation(&foundation, &gt, &imports, built.derivation(), &goal_closed)
            .expect("kernel replay must succeed");
    assert_eq!(replayed, goal_closed);
}

#[test]
fn notion_proves_magma_welldef_forward_view_plus_funs_apply_with_kernel_replay() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let magma_id = make_pred(&mut closure, "magma", 1);
    let carrier_id = closure.register(
        "carrier",
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let mul_id = closure.register("mul", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let funs_id = closure.register(
        "funs",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let times_id = closure.register(
        "times",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let apply_id = closure.register(
        "apply",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let gt = closure.global_typing();

    let mem = |x: CanonicalTerm<GlobalId>, s: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
            s,
        )
    };
    let pair = |a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair), a),
            b,
        )
    };
    let app2 = |g: GlobalId, a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(g), a), b)
    };

    let magma_mul_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(magma_id), CanonicalTerm::Bound(0)),
            mem(
                CanonicalTerm::app(CanonicalTerm::Global(mul_id), CanonicalTerm::Bound(0)),
                app2(
                    funs_id,
                    app2(
                        times_id,
                        CanonicalTerm::app(
                            CanonicalTerm::Global(carrier_id),
                            CanonicalTerm::Bound(0),
                        ),
                        CanonicalTerm::app(
                            CanonicalTerm::Global(carrier_id),
                            CanonicalTerm::Bound(0),
                        ),
                    ),
                    CanonicalTerm::app(CanonicalTerm::Global(carrier_id), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    let magma_mul = check_scoped_canonical_core(&gt, &CoreContext::empty(), &magma_mul_term)
        .unwrap()
        .close()
        .unwrap();

    let times_intro_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        mem(CanonicalTerm::Bound(3), CanonicalTerm::Bound(1)),
                        CanonicalTerm::imp(
                            mem(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                            mem(
                                pair(CanonicalTerm::Bound(3), CanonicalTerm::Bound(2)),
                                app2(times_id, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let times_intro = check_scoped_canonical_core(&gt, &CoreContext::empty(), &times_intro_term)
        .unwrap()
        .close()
        .unwrap();

    let funs_apply_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        mem(
                            CanonicalTerm::Bound(3),
                            app2(funs_id, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        ),
                        CanonicalTerm::imp(
                            mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                            mem(
                                app2(apply_id, CanonicalTerm::Bound(3), CanonicalTerm::Bound(0)),
                                CanonicalTerm::Bound(1),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let funs_apply = check_scoped_canonical_core(&gt, &CoreContext::empty(), &funs_apply_term)
        .unwrap()
        .close()
        .unwrap();

    let mut registry = NotionRegistry::new();
    registry.classify_and_register("magma_mul", magma_mul.clone());
    registry.classify_and_register("times_tuple_intro", times_intro.clone());
    registry.classify_and_register("funs_type_apply", funs_apply.clone());

    let goal_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::app(CanonicalTerm::Global(magma_id), CanonicalTerm::Bound(2)),
                    CanonicalTerm::imp(
                        mem(
                            CanonicalTerm::Bound(1),
                            CanonicalTerm::app(
                                CanonicalTerm::Global(carrier_id),
                                CanonicalTerm::Bound(2),
                            ),
                        ),
                        CanonicalTerm::imp(
                            mem(
                                CanonicalTerm::Bound(0),
                                CanonicalTerm::app(
                                    CanonicalTerm::Global(carrier_id),
                                    CanonicalTerm::Bound(2),
                                ),
                            ),
                            mem(
                                app2(
                                    apply_id,
                                    CanonicalTerm::app(
                                        CanonicalTerm::Global(mul_id),
                                        CanonicalTerm::Bound(2),
                                    ),
                                    pair(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                ),
                                CanonicalTerm::app(
                                    CanonicalTerm::Global(carrier_id),
                                    CanonicalTerm::Bound(2),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let pctx = ProofContext::root(foundation.clone(), gt.clone());
    let imports = vec![magma_mul, times_intro, funs_apply];
    let built = prove_by_notion(&gt, &registry, &pctx, &imports, &goal_scoped, 6)
        .expect("prove_by_notion must discharge magma_welldef via forward view + funs_type_apply");
    let replayed =
        replay_closed_derivation(&foundation, &gt, &imports, built.derivation(), &goal_closed)
            .expect("kernel replay must succeed");
    assert_eq!(replayed, goal_closed);
}

#[test]
fn notion_projects_conjunctive_conclusion_rule_for_restrl_of_function_with_kernel_replay() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let ru_id = make_pred(&mut closure, "rightunique", 1);
    let rel_id = make_pred(&mut closure, "relation", 1);
    let restrl_id = closure.register(
        "restrl",
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let gt = closure.global_typing();

    let ru = |x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(ru_id), x);
    let rel = |x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(rel_id), x);
    let restrl = |f: CanonicalTerm<GlobalId>, a: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(restrl_id), f), a)
    };

    let rule_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::and(ru(CanonicalTerm::Bound(1)), rel(CanonicalTerm::Bound(1))),
                CanonicalTerm::and(
                    ru(restrl(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                    rel(restrl(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        ),
    );
    let rule_fact = check_scoped_canonical_core(&gt, &CoreContext::empty(), &rule_term)
        .unwrap()
        .close()
        .unwrap();

    let mut registry = NotionRegistry::new();
    registry.classify_and_register("restrl_of_function_is_function", rule_fact);
    assert_eq!(registry.rules_for(&NotionHeadKey(rel_id)).len(), 1);
    assert_eq!(registry.rules_for(&NotionHeadKey(ru_id)).len(), 1);

    let goal_term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                ru(CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    rel(CanonicalTerm::Bound(1)),
                    rel(restrl(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
            ),
        ),
    );
    let goal_scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term).unwrap();
    let goal_closed = goal_scoped.close().unwrap();

    let pctx = ProofContext::root(foundation.clone(), gt.clone());
    let mut auto_imports = Vec::new();
    let built =
        prove_by_notion_auto_import(&gt, &registry, &pctx, &mut auto_imports, &goal_scoped, 6)
            .expect("prove_by_notion_auto_import must project conjunctive conclusion rule");
    let replayed = replay_closed_derivation(
        &foundation,
        &gt,
        &auto_imports,
        built.derivation(),
        &goal_closed,
    )
    .expect("independent kernel replay must succeed");
    assert_eq!(replayed, goal_closed);
    assert_eq!(auto_imports.len(), 1);
    assert_eq!(registry.total_rules(), 1);
}

#[test]
fn notion_enforces_whole_authority_boundaries_and_undetermined_validation() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let marked = make_pred(&mut closure, "whole_marked", 1);
    let weq = make_pred(&mut closure, "whole_equal", 2);
    let wfam = make_pred(&mut closure, "whole_family", 2);
    let base = make_pred(&mut closure, "base", 1);
    let prov = closure.register("prov", CoreType::arrow(CoreType::Set, CoreType::Set), None);
    let gt = closure.global_typing();

    let mem = |x: CanonicalTerm<GlobalId>, s: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
            s,
        )
    };
    let app1 =
        |g: GlobalId, x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(g), x);
    let app2 = |g: GlobalId, x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(g), x), y)
    };

    // 1. Classification validation: `∅ = ∅` accepted, `∀X,Y. base(prov(X)) ∧ base(prov(Y))` rejected!
    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    assert!(validate_classification_rule(&CanonicalTerm::eq_term(
        CoreType::Set,
        empty.clone(),
        empty
    ))
    .is_ok());
    let undet = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::and(
                app1(base, app1(prov, CanonicalTerm::Bound(1))),
                app1(base, app1(prov, CanonicalTerm::Bound(0))),
            ),
        ),
    );
    assert_eq!(
        validate_classification_rule(&undet),
        Err(ClassificationValidationError::UndeterminedAtomicVariable(1))
    );

    // 2. Register definition forward views: `whole_equal(x,y) -> x = y` and `whole_family(X,A) -> ∀y. y∈X -> y∈A`.
    let weq_view_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app2(weq, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
            ),
        ),
    );
    let wfam_view_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app2(wfam, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    let weq_view = check_scoped_canonical_core(&gt, &CoreContext::empty(), &weq_view_t)
        .unwrap()
        .close()
        .unwrap();
    let wfam_view = check_scoped_canonical_core(&gt, &CoreContext::empty(), &wfam_view_t)
        .unwrap()
        .close()
        .unwrap();
    let mut reg = NotionRegistry::new();
    reg.classify_and_register_definition("weq_view", weq_view);
    reg.classify_and_register_definition("wfam_view", wfam_view);
    assert!(!reg.has_cyclic_definition_dependency());

    let root = ProofContext::root(foundation.clone(), gt.clone());

    // Derived universal CAN be used (`notion-whole-derived-universal.tex`):
    // ∀X,A,x. whole_family(X,A) -> x∈X -> (∀y. y∈X -> y∈A) ∧ x∈A
    let u_goal_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    app2(wfam, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                    CanonicalTerm::imp(
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                        CanonicalTerm::and(
                            CanonicalTerm::forall(
                                CoreType::Set,
                                CanonicalTerm::imp(
                                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(3)),
                                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                                ),
                            ),
                            mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let u_goal = check_scoped_canonical_core(&gt, &CoreContext::empty(), &u_goal_t).unwrap();
    let mut imps = Vec::new();
    let u_pf = prove_by_notion_auto_import(&gt, &reg, &root, &mut imps, &u_goal, 6)
        .expect("derived universal from definition projection must discharge");
    replay_closed_derivation(
        &foundation,
        &gt,
        &imps,
        u_pf.derivation(),
        &u_goal.close().unwrap(),
    )
    .expect("replay");

    // Derived equality MUST NOT feed `EqualityIndex` (`notion-whole-derived-equality.tex`):
    let deq_goal_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app1(marked, CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    app2(weq, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(
                        CanonicalTerm::eq_term(
                            CoreType::Set,
                            CanonicalTerm::Bound(1),
                            CanonicalTerm::Bound(0),
                        ),
                        app1(marked, CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let deq_goal = check_scoped_canonical_core(&gt, &CoreContext::empty(), &deq_goal_t).unwrap();
    let mut imps2 = Vec::new();
    assert!(
        prove_by_notion_auto_import(&gt, &reg, &root, &mut imps2, &deq_goal, 6).is_none(),
        "derived whole equality must NOT transport atomic facts"
    );

    // Supplied equality MUST transport atomic facts, but MUST NOT transport `∃u. u ∈ A`!
    let seq_ok_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app1(marked, CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ),
                    app1(marked, CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    let seq_ok = check_scoped_canonical_core(&gt, &CoreContext::empty(), &seq_ok_t).unwrap();
    let mut imps3 = Vec::new();
    let s_pf = prove_by_notion_auto_import(&gt, &reg, &root, &mut imps3, &seq_ok, 4)
        .expect("supplied equality must transport atomic predicate");
    replay_closed_derivation(
        &foundation,
        &gt,
        &imps3,
        s_pf.derivation(),
        &seq_ok.close().unwrap(),
    )
    .expect("replay");

    let ex_bad_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::exists(
                    CoreType::Set,
                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                ),
                CanonicalTerm::imp(
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::exists(
                        CoreType::Set,
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    let ex_bad = check_scoped_canonical_core(&gt, &CoreContext::empty(), &ex_bad_t).unwrap();
    let mut imps4 = Vec::new();
    assert!(
        prove_by_notion_auto_import(&gt, &reg, &root, &mut imps4, &ex_bad, 4).is_none(),
        "supplied equality must NOT transport whole existential formulas"
    );

    // Classical excluded middle `P(x) ∨ ¬P(x)` MUST NOT be proved by `by notion`!
    let lem_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::or(
            app1(marked, CanonicalTerm::Bound(0)),
            CanonicalTerm::not(app1(marked, CanonicalTerm::Bound(0))),
        ),
    );
    let lem = check_scoped_canonical_core(&gt, &CoreContext::empty(), &lem_t).unwrap();
    assert!(prove_by_notion_auto_import(&gt, &reg, &root, &mut imps4, &lem, 4).is_none());
}

#[test]
fn notion_r14_g3_f11_f12_f13_f14_and_g6_p2_5_p2_10_regressions() {
    let foundation = checked_foundation().unwrap();
    let mut closure = ObjectClosure::new();
    let carrier = closure.register(
        "carrier",
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let good = make_pred(&mut closure, "Good", 1);
    let step_preds: Vec<GlobalId> = (0..16)
        .map(|i| make_pred(&mut closure, &format!("Step{i}"), 1))
        .collect();
    let cyc_a = make_pred(&mut closure, "CycA", 1);
    let cyc_b = make_pred(&mut closure, "CycB", 1);
    let cyc_c = make_pred(&mut closure, "CycC", 1);
    let base_ok = make_pred(&mut closure, "BaseOk", 1);
    let gt = closure.global_typing();
    let root = ProofContext::root(foundation.clone(), gt.clone());

    let app1 =
        |g: GlobalId, x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(g), x);
    let mem = |x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
            y,
        )
    };
    let pair_set = |x: CanonicalTerm<GlobalId>, y: CanonicalTerm<GlobalId>| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), x),
            y,
        )
    };

    // 1. G6-P2-5: `EqualityGoal` `{a} = {b}` from `a = b` MUST be rejected (zero congruence),
    //    whereas atomic membership `x ∈ carrier[A]` from `x ∈ carrier[B], A = B` (`transportAnswer`)
    //    MUST succeed and replay cleanly in `felix-kernel`!
    let reg_empty = NotionRegistry::new();
    let eq_cong_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    pair_set(CanonicalTerm::Bound(1), CanonicalTerm::Bound(1)),
                    pair_set(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    );
    let eq_cong = check_scoped_canonical_core(&gt, &CoreContext::empty(), &eq_cong_t).unwrap();
    let mut imps = Vec::new();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &eq_cong, 8).is_none(),
        "R14-G6-P2-5: EqualityGoal {{a}} = {{b}} must NOT use congruence"
    );

    let transport_t = CanonicalTerm::forall(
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
                        mem(
                            CanonicalTerm::Bound(0),
                            app1(carrier, CanonicalTerm::Bound(2)),
                        ),
                        mem(
                            CanonicalTerm::Bound(0),
                            app1(carrier, CanonicalTerm::Bound(1)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let transport_sc =
        check_scoped_canonical_core(&gt, &CoreContext::empty(), &transport_t).unwrap();
    let mut imps_t = Vec::new();
    // `R20-G6-P2-3`: `Suppose A = B` (non-`Let` implication) must NOT perform subterm
    // congruence (`EqCongrApp`) inside `carrier[A] -> carrier[B]` in `by notion`
    // (matching Haskell `EqualityIndex.hs:18-80`).
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps_t, &transport_sc, 8).is_none(),
        "R20-G6-P2-3: Suppose equality A = B must NOT trigger EqCongrApp on carrier[A] -> carrier[B]"
    );
    // Conversely, a `Let A = B` local definition alias (`local_def_outer_positions: &[0]`)
    // MUST transport inside BOTH `carrier[A]` AND `OrderedPair(A, x)`.
    let ctx_abc = root
        .extend_binder(CoreType::Set) // A = Bound(2)
        .extend_binder(CoreType::Set) // B = Bound(1)
        .extend_binder(CoreType::Set); // x = Bound(0)
    let eq_ab = ctx_abc
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(2),
            CanonicalTerm::Bound(1),
        ))
        .unwrap();
    let hyp_car_a = ctx_abc
        .scoped_term(&mem(
            CanonicalTerm::Bound(0),
            app1(carrier, CanonicalTerm::Bound(2)),
        ))
        .unwrap();
    let goal_car_b = ctx_abc
        .scoped_term(&mem(
            CanonicalTerm::Bound(0),
            app1(carrier, CanonicalTerm::Bound(1)),
        ))
        .unwrap();
    let ctx_let_car = ctx_abc
        .extend_hypothesis(eq_ab.clone())
        .extend_hypothesis(hyp_car_a);
    let mut imps_let = Vec::new();
    let pf_let = prove_by_notion_auto_import_with_local_defs(
        &gt,
        &reg_empty,
        &ctx_let_car,
        &mut imps_let,
        &goal_car_b,
        8,
        FormationSearchLimits::default(),
        &[0],
    )
    .expect("Let alias A = B must transport carrier[A] -> carrier[B]");
    assert_eq!(pf_let.statement(), &goal_car_b);
    let pair_a = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair),
            CanonicalTerm::Bound(2),
        ),
        CanonicalTerm::Bound(0),
    );
    let pair_b = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair),
            CanonicalTerm::Bound(1),
        ),
        CanonicalTerm::Bound(0),
    );
    let hyp_pair_a = ctx_abc
        .scoped_term(&mem(pair_a, CanonicalTerm::Bound(0)))
        .unwrap();
    let goal_pair_b = ctx_abc
        .scoped_term(&mem(pair_b, CanonicalTerm::Bound(0)))
        .unwrap();
    let ctx_let_pair = ctx_abc
        .extend_hypothesis(eq_ab)
        .extend_hypothesis(hyp_pair_a);
    let mut imps_pair = Vec::new();
    let pf_pair = prove_by_notion_auto_import_with_local_defs(
        &gt,
        &reg_empty,
        &ctx_let_pair,
        &mut imps_pair,
        &goal_pair_b,
        8,
        FormationSearchLimits::default(),
        &[0],
    )
    .expect("R20-G6-P2-3: Let alias A = B must transport inside OrderedPair(A, x)");
    assert_eq!(pf_pair.statement(), &goal_pair_b);

    // 2. G6-P2-5: non-`Set` universal `∀P:Prop. P → P` must NOT be discharged by `by notion`.
    let ho_fa_t = CanonicalTerm::forall(
        CoreType::Prop,
        CanonicalTerm::imp(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
    );
    let ho_fa = check_scoped_canonical_core(&gt, &CoreContext::empty(), &ho_fa_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &ho_fa, 8).is_none(),
        "R14-G6-P2-5: non-Set Forall must be rejected by Notion"
    );

    // 3. G3-F12 / G6-P2-5 (`Notion/Goal.hs:81-91`): non-positive existentials (`ImplicationGoal`,
    //    `UniversalGoal`, `ExactGoal` like `¬(x = x)`) and `Prop`-typed existentials must be
    //    rejected, while signed atomic `AtomicGoal` (`¬Good(x)`) IS positive as in Haskell.
    let imp_ex_t = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
        ),
    );
    let imp_ex = check_scoped_canonical_core(&gt, &CoreContext::empty(), &imp_ex_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &imp_ex, 8).is_none(),
        "R14-G6-P2-5: ImplicationGoal existential ∃x. (x = x → x = x) must be rejected by Notion"
    );
    let fa_ex_t = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
        ),
    );
    let fa_ex = check_scoped_canonical_core(&gt, &CoreContext::empty(), &fa_ex_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &fa_ex, 8).is_none(),
        "R14-G6-P2-5: UniversalGoal existential ∃x. ∀y. y = y must be rejected by Notion"
    );
    let exact_ex_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::not(CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            )),
            CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::not(CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                )),
            ),
        ),
    );
    let exact_ex = check_scoped_canonical_core(&gt, &CoreContext::empty(), &exact_ex_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &exact_ex, 8).is_none(),
        "R14-G6-P2-5: ExactGoal existential ∃x. ¬(x = x) must be rejected by Notion"
    );
    let neg_atom_ex_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::not(app1(good, CanonicalTerm::Bound(0))),
            CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::not(app1(good, CanonicalTerm::Bound(0))),
            ),
        ),
    );
    let neg_atom_ex =
        check_scoped_canonical_core(&gt, &CoreContext::empty(), &neg_atom_ex_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &neg_atom_ex, 8).is_some(),
        "Haskell Notion/Goal.hs:82 treats signed atomic notion ¬Good(x) as positive AtomicGoal"
    );
    let prop_ex_t = CanonicalTerm::exists(CoreType::Prop, CanonicalTerm::Truth);
    let prop_ex = check_scoped_canonical_core(&gt, &CoreContext::empty(), &prop_ex_t).unwrap();
    assert!(
        prove_by_notion_auto_import(&gt, &reg_empty, &root, &mut imps, &prop_ex, 8).is_none(),
        "R14-G3-F12: Prop-typed existential must not pick Set witness"
    );

    // 4. G3-F14: cycle-induced failure on `CycA(x) -> CycB(x) -> CycA(x)` must NOT poison
    //    `CycB(x)` when `CycB(x)` is separately provable via `CycC(x) <- BaseOk(x)`!
    let mut reg_cyc = NotionRegistry::new();
    for (name, from, to) in [
        ("ab", cyc_b, cyc_a),
        ("ba", cyc_a, cyc_b),
        ("bc", cyc_c, cyc_b),
        ("cb", base_ok, cyc_c),
    ] {
        let rt = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app1(from, CanonicalTerm::Bound(0)),
                app1(to, CanonicalTerm::Bound(0)),
            ),
        );
        let rf = check_scoped_canonical_core(&gt, &CoreContext::empty(), &rt)
            .unwrap()
            .close()
            .unwrap();
        reg_cyc.classify_and_register(name, rf);
    }
    let cyc_goal_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            app1(base_ok, CanonicalTerm::Bound(0)),
            CanonicalTerm::and(
                app1(cyc_a, CanonicalTerm::Bound(0)),
                app1(cyc_b, CanonicalTerm::Bound(0)),
            ),
        ),
    );
    let cyc_goal = check_scoped_canonical_core(&gt, &CoreContext::empty(), &cyc_goal_t).unwrap();
    let mut imps_c = Vec::new();
    let pf_c = prove_by_notion_auto_import(&gt, &reg_cyc, &root, &mut imps_c, &cyc_goal, 12)
        .expect("R14-G3-F14: cycle must not poison independently provable CycB/CycA");
    replay_closed_derivation(
        &foundation,
        &gt,
        &imps_c,
        pf_c.derivation(),
        &cyc_goal.close().unwrap(),
    )
    .expect("cycle replay");

    // 5. G6-P2-10: 15-step classification chain succeeds under `max_depth = 1024`.
    let mut reg_chain = NotionRegistry::new();
    for i in 0..15 {
        let rt = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                app1(step_preds[i], CanonicalTerm::Bound(0)),
                app1(step_preds[i + 1], CanonicalTerm::Bound(0)),
            ),
        );
        let rf = check_scoped_canonical_core(&gt, &CoreContext::empty(), &rt)
            .unwrap()
            .close()
            .unwrap();
        reg_chain.classify_and_register(format!("chain_{i}"), rf);
    }
    let chain_goal_t = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            app1(step_preds[0], CanonicalTerm::Bound(0)),
            app1(step_preds[15], CanonicalTerm::Bound(0)),
        ),
    );
    let chain_goal =
        check_scoped_canonical_core(&gt, &CoreContext::empty(), &chain_goal_t).unwrap();
    let mut imps_ch = Vec::new();
    let pf_ch = prove_by_notion_auto_import_with_limits(
        &gt,
        &reg_chain,
        &root,
        &mut imps_ch,
        &chain_goal,
        1024,
        FormationSearchLimits::default(),
    )
    .expect("R14-G6-P2-10: 15-step classification chain must succeed at max_depth=1024");
    replay_closed_derivation(
        &foundation,
        &gt,
        &imps_ch,
        pf_ch.derivation(),
        &chain_goal.close().unwrap(),
    )
    .expect("15-step chain replay");
}

#[test]
fn exact_forward_hit_keeps_the_first_allowed_recipe_and_skips_the_tail() {
    use CanonicalTerm as T;

    let mut closure = ObjectClosure::new();
    let p = make_pred(&mut closure, "P", 1);
    let q = make_pred(&mut closure, "Q", 1);
    let others: Vec<_> = (0..256)
        .map(|i| make_pred(&mut closure, &format!("R{i}"), 1))
        .collect();
    let gt = closure.global_typing();
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    let app = |id, arg| T::app(T::Global(id), arg);
    let rule = |rhs| {
        ctx.scoped_term(&T::forall(CoreType::Set, T::imp(app(p, T::Bound(0)), rhs)))
            .unwrap()
            .close()
            .unwrap()
    };
    let mut registry = NotionRegistry::new();
    let hidden = rule(app(q, T::Bound(0)));
    registry.classify_and_register("not_imported", hidden);
    let winner = rule(T::and(app(q, T::Bound(0)), app(others[0], T::Bound(0))));
    registry.classify_and_register("first_allowed", winner.clone());
    let mut allowed = HashSet::from([winner.term().clone()]);
    for (i, &id) in others.iter().enumerate() {
        let view = rule(app(id, T::Bound(0)));
        allowed.insert(view.term().clone());
        registry.classify_and_register(format!("tail{i}"), view);
    }

    let empty = T::Intrinsic(CoreIntrinsicTag::Empty);
    let scope = ctx.extend_hypothesis(ctx.scoped_term(&app(p, empty.clone())).unwrap());
    let goal = scope.scoped_term(&app(q, empty)).unwrap();
    let limits = FormationSearchLimits::default();
    let mut pool = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
    let mut budget = evaluation::SearchBudget {
        limits,
        inspections: limits.max_inference_inspections,
        views_used: 0,
        ground_atoms_used: 0,
        pool: &mut pool,
        fixed_imports: Some(&allowed),
        local_def_outer_positions: None,
    };
    let recipe =
        evaluation::search_notion_recipe(&gt, &registry, &scope, goal.term(), 4, 0, &mut budget)
            .unwrap();
    assert_eq!(recipe.imports, std::slice::from_ref(&winner));
    assert_eq!(budget.views_used, 1);
    assert_eq!(budget.ground_atoms_used, 2);
    // Enqueue and dequeue P, inspect P, apply the first authorized rule.
    assert_eq!(limits.max_inference_inspections - budget.inspections, 4);
    let proof = prove_by_notion(&gt, &registry, &scope, &[winner], &goal, 4).unwrap();
    assert_eq!(proof.statement(), &goal);
    assert!(prove_by_notion(&gt, &registry, &scope, &[], &goal, 4).is_none());
}

#[test]
fn lambda_fact_index_preserves_order_and_full_conversion_cost() {
    use felix_kernel::{convertible_checked, PRODUCTION_CONVERSION_OPERATION_LIMIT};

    let mut closure = ObjectClosure::new();
    let p = make_pred(&mut closure, "P", 0);
    let q = make_pred(&mut closure, "Q", 0);
    let gt = closure.global_typing();
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    let goal = ctx.scoped_term(&CanonicalTerm::Global(p)).unwrap();
    let redex = |g| {
        ctx.scoped_term(&CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            CanonicalTerm::Global(g),
        ))
        .unwrap()
    };
    let (miss, hit) = (redex(q), redex(p));
    let plain = ctx.scoped_term(&CanonicalTerm::Global(q)).unwrap();
    let scope = ctx
        .extend_hypothesis(hit.clone())
        .extend_hypothesis(plain)
        .extend_hypothesis(miss.clone());
    assert_eq!(&scope.hypotheses()[0], &miss);
    let registry = NotionRegistry::new();
    let limits = FormationSearchLimits::default();
    // Three hypotheses, each enqueued and dequeued once. Only the two
    // lambda facts may then consume inspections, newest first.
    let mut expected = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
    for (i, fact) in [miss, hit].iter().enumerate() {
        let report = convertible_checked(&gt, PRODUCTION_CONVERSION_OPERATION_LIMIT, fact, &goal);
        expected = expected.debit(report.cost()).unwrap();
        let mut pool = DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
        let mut budget = evaluation::SearchBudget {
            limits,
            inspections: 7 + i,
            views_used: 0,
            ground_atoms_used: 0,
            pool: &mut pool,
            fixed_imports: None,
            local_def_outer_positions: None,
        };
        let recipe = evaluation::search_notion_recipe(
            &gt,
            &registry,
            &scope,
            goal.term(),
            4,
            0,
            &mut budget,
        );
        assert_eq!(recipe.is_some(), i == 1);
        assert_eq!(budget.inspections, 0);
        assert_eq!(budget.pool.amount(), expected.amount());
    }
    let proof = prove_by_notion(&gt, &registry, &scope, &[], &goal, 4).unwrap();
    assert_eq!(proof.statement(), &goal);
}
