use crate::engines::superposition::search::{residence::Queue, saturation::fixture::fixture};

#[test]
fn slot_retirement_releases_once_and_compaction_preserves_proof_parents() {
    for deaths in [63, 64, 65] {
        fixture(false, 256, |pass| {
            for i in 1..=deaths + 1 {
                let id = pass.unit(i as u32);
                pass.seed_for_test(id);
            }
            let first = pass.live.active[0].cid;
            let mut forgotten = vec![];
            for i in 0..deaths {
                pass.live
                    .deactivate(i, &pass.arena, |cid, _| forgotten.push(cid));
                pass.live
                    .deactivate(i, &pass.arena, |_, _| panic!("slot already dead"));
            }
            assert_eq!(forgotten.len(), deaths);
            assert_eq!(pass.live.residence.retained(), 1);
            assert!(!pass.live.subsumed(
                &pass.arena.get(first).lits,
                &pass.arena,
                None,
                &[],
                &mut 0,
                |_| true
            ));
            pass.seed_for_test(first);
            pass.live.deactivate(0, &pass.arena, |_, _| {
                panic!("old slot cannot retire its successor")
            });
            assert_eq!(pass.live.residence.retained(), 2);
            assert_eq!(pass.live.dead, if deaths < 64 { deaths } else { 0 });
            pass.live.compact();
            assert_eq!(pass.live.lit_heads.values().map(Vec::len).sum::<usize>(), 2);
            assert!(pass.live.subsumed(
                &pass.arena.get(first).lits,
                &pass.arena,
                None,
                &[],
                &mut 0,
                |_| true
            ));
            assert_eq!(pass.arena.len(), deaths + 1);
        });
    }
}

#[test]
fn a_rewritten_given_transfers_its_slot_to_the_simplified_id() {
    fixture(false, 2, |pass| {
        let raw = pass.unit(1);
        let fresh = pass.unit(2);
        pass.enqueue(raw, false).unwrap();
        assert_eq!(pass.live.residence.select(Queue::Goal), Some(raw));
        assert_eq!(pass.live.residence.retained(), 1);
        pass.seed_for_test(fresh);
        assert!(!pass.live.residence.contains(raw));
        assert_eq!(pass.live.residence.retained(), 1);
        pass.enqueue(raw, false).unwrap();
        assert_eq!(pass.live.residence.retained(), 2);
        let other = pass.unit(3);
        assert!(pass.enqueue(other, false).is_err());
        assert_eq!(pass.live.residence.retained(), 2);
    });
}

#[test]
fn subsumes_lits_metered_counts_inner_literal_attempts_and_respects_matches() {
    use crate::engines::superposition::calculus::subsumes_lits_metered;
    use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm, SymId, VarId};

    let p = |pos: bool, sym: u32, a: FoTerm, b: FoTerm| FoLit {
        positive: pos,
        atom: FoAtom::pred(SymId(sym), vec![a, b]),
    };
    let v = |i: u32| FoTerm::Var(VarId(i));
    let c = |i: u32| FoTerm::constant(SymId(i));

    // Subsumer: P(X0, X1) | P(X1, X2) | P(X2, X0) (a 3-cycle)
    let subsumer = vec![
        p(true, 1, v(0), v(1)),
        p(true, 1, v(1), v(2)),
        p(true, 1, v(2), v(0)),
    ];
    // Target with many non-matching edges P(c_i, c_{i+1}) (no 3-cycle) forces inner-loop attempts.
    let target: Vec<FoLit> = (0..10u32)
        .map(|i| p(true, 1, c(10 + i), c(11 + i)))
        .collect();
    let mut steps = 0usize;
    assert!(!subsumes_lits_metered(&subsumer, &target, &[], &mut steps));
    assert!(
        steps >= 10,
        "subsumes_lits_metered must charge inner literal comparison attempts, got steps={steps}"
    );

    // Adding the closing edge P(c_12, c_10) makes it a genuine 3-cycle -> subsumed cleanly.
    let mut target_ok = target;
    target_ok.push(p(true, 1, c(12), c(10)));
    let mut steps_ok = 0usize;
    assert!(subsumes_lits_metered(&subsumer, &target_ok, &[], &mut steps_ok));
    assert!(steps_ok >= 3);
}

#[test]
fn dtree_backward_subsumption_and_tier2_unit_bsr_handle_preds_symmetric_eqs_and_compaction() {
    use crate::engines::superposition::calculus::StepOrigin;
    use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm, SymId, VarId};

    let f = |x: FoTerm| FoTerm::app(SymId(10), vec![x]);
    let g = |x: FoTerm| FoTerm::app(SymId(11), vec![x]);
    let a = FoTerm::constant(SymId(20));
    let b = FoTerm::constant(SymId(21));
    let c = FoTerm::constant(SymId(22));
    let x = FoTerm::Var(VarId(0));

    let pred = |positive: bool, sym: u32, args: Vec<FoTerm>| FoLit {
        positive,
        atom: FoAtom::pred(SymId(sym), args),
    };
    let eq = |positive: bool, l: FoTerm, r: FoTerm| FoLit {
        positive,
        atom: FoAtom::Eq(l, r),
    };

    fixture(false, 256, |pass| {
        assert!(pass.is_tier2_non_deep());

        let c_pred_sub = pass.arena.alloc(
            vec![
                pred(true, 30, vec![f(a.clone()), b.clone()]),
                pred(true, 31, vec![a.clone()]),
            ],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let c_pred_bsr = pass.arena.alloc(
            vec![
                pred(false, 30, vec![f(c.clone()), b.clone()]),
                pred(true, 32, vec![c.clone()]),
            ],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        // Symmetric equalities (`a = f(b)` and `a != f(c)`) against later unit `f(X) = a`.
        let c_eq_sub = pass.arena.alloc(
            vec![
                eq(true, a.clone(), f(b.clone())),
                pred(true, 31, vec![a.clone()]),
            ],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let c_eq_bsr = pass.arena.alloc(
            vec![
                eq(false, a.clone(), f(c.clone())),
                pred(true, 32, vec![c.clone()]),
            ],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let c_unrelated = pass.arena.alloc(
            vec![
                pred(true, 30, vec![g(a.clone()), b.clone()]),
                pred(true, 33, vec![a.clone()]),
            ],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );

        for cid in [c_pred_sub, c_pred_bsr, c_eq_sub, c_eq_bsr, c_unrelated] {
            pass.seed_for_test(cid);
        }

        // 1. Activate predicate unit `P(f(X), b)` -> DTree backward subsumption + Tier-2 Unit BSR.
        let u_pred = pass.arena.alloc(
            vec![pred(true, 30, vec![f(x.clone()), b.clone()])],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let derived_pred = pass.advance_plain_for_test(u_pred, 1);
        assert!(!pass.live.alive[0], "P(f(X), b) must backward-subsume P(f(a), b) | Q(a)");
        assert!(!pass.live.alive[1], "P(f(X), b) must retire ¬P(f(c), b) | R(c) via Tier-2 Unit BSR");
        assert!(pass.live.alive[4], "unrelated clause must survive");
        assert!(
            derived_pred.simplified.iter().any(|&cid| {
                let cl = pass.arena.get(cid);
                matches!(cl.origin, StepOrigin::UnitCut { .. })
                    && cl.lits == vec![pred(true, 32, vec![c.clone()])]
            }),
            "Tier-2 predicate Unit BSR must emit shortened [R(c)]"
        );

        // 2. Compact dead slots/DTrees and activate equality unit `f(X) = a`.
        pass.live.compact();
        let u_eq = pass.arena.alloc(
            vec![eq(true, f(x), a.clone())],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let derived_eq = pass.advance_plain_for_test(u_eq, 2);
        let slot_alive = |target_cid| {
            pass.live
                .active
                .iter()
                .enumerate()
                .any(|(i, e)| pass.live.alive[i] && e.cid == target_cid)
        };
        assert!(!slot_alive(c_eq_sub), "f(X)=a must symmetrically subsume a=f(b) | Q(a)");
        assert!(!slot_alive(c_eq_bsr), "f(X)=a must symmetrically BSR-cut a!=f(c) | R(c) on Tier-2");
        assert!(slot_alive(c_unrelated), "unrelated clause must survive equality pass");
        assert!(
            derived_eq.simplified.iter().any(|&cid| {
                let cl = pass.arena.get(cid);
                matches!(cl.origin, StepOrigin::UnitCut { .. })
                    && cl.lits == vec![pred(true, 32, vec![c.clone()])]
            }),
            "Tier-2 symmetric equality Unit BSR must emit shortened [R(c)]"
        );
    });
}

#[test]
fn guarded_cong_bloom_skip_whole_tuple_flip_and_bw_overflow_lazy_compaction() {
    use crate::engines::superposition::calculus::{
        clause_feature_mask, ClauseArena, StepOrigin,
    };
    use crate::engines::superposition::cnf::InputSource;
    use crate::engines::superposition::ho_infer::GuardedCongTable;
    use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm, SymId, VarId};

    let c = |n: u32| FoTerm::constant(SymId(n));
    let v = |n: u32| FoTerm::Var(VarId(n));
    let pred = |positive: bool, sym: u32, args: Vec<FoTerm>| FoLit {
        positive,
        atom: FoAtom::pred(SymId(sym), args),
    };
    let eq = |positive: bool, l: FoTerm, r: FoTerm| FoLit {
        positive,
        atom: FoAtom::Eq(l, r),
    };

    // 1. `GuardedCongTable` whole-tuple lexicographic orientation for >= 2 simultaneous
    //    `diff_positions`: `(a, b)/(b, a)` and `(a, a)/(b, b)` MUST produce two distinct
    //    instantiations (never collide in `seen_insts`)!
    let mut arena = ClauseArena::new();
    let h_sym = SymId(40);
    let g_sym = SymId(41);
    let cong_ax = arena.alloc(
        vec![
            pred(false, g_sym.0, vec![v(0), v(1)]),
            eq(
                true,
                FoTerm::app(h_sym, vec![v(0), v(1)]),
                FoTerm::app(h_sym, vec![v(2), v(3)]),
            ),
        ],
        StepOrigin::GroundEufLemma,
        0,
        1,
    );
    let mut cong_tbl = GuardedCongTable::default();
    assert!(cong_tbl.register_clause(
        InputSource::Premise(0),
        InputSource::Premise(0),
        cong_ax,
        arena.get(cong_ax),
        None,
    ));
    let pair1 = arena.alloc(
        vec![eq(
            false,
            FoTerm::app(h_sym, vec![c(1), c(2)]),
            FoTerm::app(h_sym, vec![c(2), c(1)]),
        )],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let pair2 = arena.alloc(
        vec![eq(
            false,
            FoTerm::app(h_sym, vec![c(1), c(1)]),
            FoTerm::app(h_sym, vec![c(2), c(2)]),
        )],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let mut out1 = Vec::new();
    cong_tbl.derive_for_given(
        pair1,
        clause_feature_mask(&arena.get(pair1).lits).2,
        None,
        &[],
        1,
        1024,
        &mut arena,
        &mut out1,
    );
    assert_eq!(out1.len(), 1, "first 2-diff pair (a,b)/(b,a) must instantiate");
    let mut out2 = Vec::new();
    cong_tbl.derive_for_given(
        pair2,
        clause_feature_mask(&arena.get(pair2).lits).2,
        None,
        &[],
        2,
        1024,
        &mut arena,
        &mut out2,
    );
    let expected_eq2 = eq(
        true,
        FoTerm::app(h_sym, vec![c(1), c(1)]),
        FoTerm::app(h_sym, vec![c(2), c(2)]),
    );
    assert!(
        out2.iter().any(|&cid| arena.get(cid).lits.contains(&expected_eq2)),
        "second 2-diff pair (a,a)/(b,b) must NOT collide with (a,b)/(b,a) in seen_insts"
    );
    // Re-triggering the exact reversed pair `(b,b)/(a,a)` MUST deduplicate via whole-tuple flip.
    let pair2_rev = arena.alloc(
        vec![eq(
            false,
            FoTerm::app(h_sym, vec![c(2), c(2)]),
            FoTerm::app(h_sym, vec![c(1), c(1)]),
        )],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let mut out2_dup = Vec::new();
    cong_tbl.derive_for_given(
        pair2_rev,
        clause_feature_mask(&arena.get(pair2_rev).lits).2,
        None,
        &[],
        3,
        1024,
        &mut arena,
        &mut out2_dup,
    );
    assert!(
        out2_dup.is_empty(),
        "reversed pair (b,b)/(a,a) must deduplicate against (a,a)/(b,b)"
    );

    // 2. Predicate-only `GuardedCongTable` bloom fast-skip on unrelated clause + high `deriv_dist`.
    let p_cong = arena.alloc(
        vec![
            pred(false, 50, vec![v(0)]),
            pred(true, 50, vec![v(1)]),
            pred(false, 51, vec![v(0), v(1)]),
        ],
        StepOrigin::GroundEufLemma,
        0,
        1,
    );
    let mut ptbl = GuardedCongTable::default();
    assert!(ptbl.register_clause(
        InputSource::Premise(1),
        InputSource::Premise(1),
        p_cong,
        arena.get(p_cong),
        None,
    ));
    let unrelated = arena.alloc(
        vec![pred(true, 99, vec![c(1)])],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let mut out_skip = Vec::new();
    ptbl.derive_for_given(
        unrelated,
        clause_feature_mask(&arena.get(unrelated).lits).2,
        None,
        &[],
        1,
        1024,
        &mut arena,
        &mut out_skip,
    );
    assert!(out_skip.is_empty());

    // 3. Long clause (`lits.len() > 10`) goes to `bw_overflow` instead of `bw_*` DTrees,
    //    still gets backward-subsumed by a matching equality unit via zero-clone `insert_pair`,
    //    and `bw_dead` delays `bw_*` compaction until >= max(256, active/3).
    fixture(false, 512, |pass| {
        let f = |t: FoTerm| FoTerm::app(SymId(10), vec![t]);
        let mut long_lits: Vec<FoLit> = (0..11u32)
            .map(|k| pred(true, 60 + k, vec![c(100 + k)]))
            .collect();
        long_lits.push(eq(true, c(20), f(c(21))));
        let long_cid = pass.arena.alloc(long_lits, StepOrigin::GroundEufLemma, 0, 0);
        pass.seed_for_test(long_cid);
        assert_eq!(pass.live.bw_overflow.len(), 1);

        let u_eq = pass.arena.alloc(
            vec![eq(true, f(v(0)), c(20))],
            StepOrigin::GroundEufLemma,
            0,
            0,
        );
        let _ = pass.advance_plain_for_test(u_eq, 1);
        assert!(
            !pass.live.alive[0],
            "long clause in bw_overflow must still be backward-subsumed by f(X) = c20"
        );
        assert!(pass.live.bw_dead >= 1);
    });
}
