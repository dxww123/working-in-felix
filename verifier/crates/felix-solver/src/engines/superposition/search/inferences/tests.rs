//! Regressions for shared given-clause inference.
use super::*;
use crate::engines::superposition::{
    calculus::{detect_injectivity_rule, StepOrigin},
    ordering::SymPrecedenceKind,
    term::{SymTable, VarId},
};
use felix_core::CanonicalTerm;

fn precedence() -> SymPrecedence {
    let mut table = SymTable::<u32>::new();
    for (id, arity) in [(1, 0), (2, 0), (3, 1), (4, 1)] {
        assert_eq!(table.intern(CanonicalTerm::Global(id), arity), SymId(id));
    }
    SymPrecedence::by_kind(
        SymPrecedenceKind::InvFreq,
        &table.snapshot_meta(),
        &[0; 5],
        &[false, false, false, false, true],
        &[],
        false,
        false,
        false,
    )
}

fn c(id: u32) -> FoTerm {
    FoTerm::constant(SymId(id))
}
fn ctor(t: FoTerm) -> FoTerm {
    FoTerm::app(SymId(3), [t])
}
fn pred(positive: bool, t: FoTerm) -> FoLit {
    FoLit {
        positive,
        atom: FoAtom::pred(SymId(4), [t]),
    }
}
fn eq(positive: bool, l: FoTerm, r: FoTerm) -> FoLit {
    FoLit {
        positive,
        atom: FoAtom::Eq(l, r),
    }
}

fn active(arena: &mut ClauseArena, lits: Vec<FoLit>) -> ActiveEntry {
    let cid = arena.alloc(lits, StepOrigin::AvatarAssume, 0, 1);
    let clause = arena.get(cid);
    let n = clause.lits.len();
    ActiveEntry {
        cid,
        selected: (0..n).collect(),
        max_var: clause.max_var(),
        pos_cnt: 0,
        neg_cnt: 0,
        sym_mask: 0,
        lit_len: n as u16,
        max_lit_weight: 0,
    }
}

fn round<'a>(
    active: &'a [ActiveEntry],
    alive: &'a [bool],
    prec: &'a SymPrecedence,
    mode: Mode,
) -> Round<'a> {
    static EMPTY_HO: std::sync::OnceLock<HoMeta> = std::sync::OnceLock::new();
    Round {
        given_slot: active.len() - 1,
        active,
        alive,
        ordering: OrderingKind::Kbo,
        prec,
        sym_sorts: &[],
        fool: None,
        arg_cong: &[],
        ho: EMPTY_HO.get_or_init(HoMeta::default),
        gen_age: 42,
        max_arena: 4096,
        has_eq: true,
        eq_proxy: EqProxyMode::Off,
        deep: false,
        mode,
    }
}

#[test]
fn seed_and_given_share_indices_and_remove_dead_slots_from_every_bucket() {
    let p = precedence();
    let mut idx = InferenceIndex::default();
    let lits = [
        pred(true, ctor(c(1))),
        eq(true, ctor(c(1)), c(1)),
        eq(false, c(1), c(2)),
    ];
    idx.index_seed(
        0,
        &lits,
        &[0, 1, 2],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::Off,
    );
    idx.index_seed(
        1,
        &lits,
        &[0, 1, 2],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::Off,
    );
    assert!(idx.partners.is_empty());
    // DTree discriminates c(2) vs c(1): 0 partners for mismatched constant, 2 for matching.
    assert_eq!(idx.count_partners(&pred(false, ctor(c(2)))), 0);
    // DTree equality resolution also rejects un-unifiable `c(1) != c(2)` against `ctor(c(1)) = c(1)`.
    assert_eq!(idx.count_partners(&lits[2]), 0);
    for query in [
        pred(false, ctor(c(1))),
        lits[1].clone(),
        eq(false, ctor(c(1)), c(1)),
    ] {
        assert_eq!(idx.count_partners(&query), 2);
    }
    idx.compact(&[false, true]);
    assert_eq!(idx.count_partners(&pred(false, ctor(c(1)))), 1);
    assert_eq!(idx.count_partners(&lits[1]), 1);
    assert_eq!(idx.count_partners(&eq(false, ctor(c(1)), c(1))), 1);
    idx.index(
        2,
        &lits,
        &[1, 2],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::Off,
        true,
    );
    assert_eq!(
        idx.partners,
        [1, 2],
        "complementary self partner must occur once"
    );
    for direction in [Direction::FromGiven, Direction::IntoGiven] {
        idx.collect_slots(
            direction,
            &lits,
            &[1, 2],
            OrderingKind::Kbo,
            &p,
            true,
            EqProxyMode::Off,
        );
        assert_eq!(idx.candidates, [1, 2]);
    }
}

#[test]
fn an_empty_resolvent_short_circuits_only_the_ordinary_round() {
    let p = precedence();
    let mut arena = ClauseArena::new();
    let a = ctor(c(1));
    let active = [
        active(&mut arena, vec![eq(false, a.clone(), c(2))]),
        active(&mut arena, vec![eq(true, a, c(2))]),
    ];
    for mode in [
        Mode::Plain { cost_normalize: false },
        Mode::Avatar {
            cost_normalize: false,
        },
    ] {
        let mut idx = InferenceIndex::default();
        idx.index_seed(
            0,
            &arena.get(active[0].cid).lits,
            &[0],
            OrderingKind::Kbo,
            &p,
            true,
            EqProxyMode::Off,
        );
        let mut paid = 0;
        let result = idx
            .generate(
                round(&active, &[true, true], &p, mode),
                &mut arena,
                Vec::new(),
                Vec::new(),
                |n| {
                    paid += n;
                    true
                },
            )
            .unwrap();
        let empty = result
            .clauses
            .iter()
            .find(|&&id| arena.get(id).is_empty())
            .copied()
            .unwrap();
        match mode {
            Mode::Plain { .. } => {
                assert_eq!(result.empty, Some(empty));
                assert_eq!(paid, 1);
            }
            Mode::Avatar { .. } => {
                assert_eq!(result.empty, None);
                assert!(
                    paid > 1,
                    "superposition still runs after conditional conflict"
                );
            }
        }
    }
}

#[test]
fn binary_resolution_checks_arena_before_work_and_charges_only_live_partners() {
    let p = precedence();
    let mut arena = ClauseArena::new();
    let active = [
        active(&mut arena, vec![pred(false, c(1))]),
        active(&mut arena, vec![pred(true, c(1))]),
    ];
    let make = || {
        let mut idx = InferenceIndex::default();
        idx.index_seed(
            0,
            &[pred(false, c(1))],
            &[0],
            OrderingKind::Kbo,
            &p,
            true,
            EqProxyMode::Off,
        );
        idx
    };
    let mut both = round(&active, &[true, true], &p, Mode::Plain { cost_normalize: false });
    both.max_arena = arena.len();
    assert_eq!(
        make()
            .generate(both, &mut arena, vec![], vec![], |_| panic!(
                "charged before arena check"
            ))
            .unwrap_err(),
        Stop::Arena
    );
    let all = round(&active, &[true, true], &p, Mode::Plain { cost_normalize: false });
    assert_eq!(
        make()
            .generate(all, &mut arena, vec![], vec![], |_| false)
            .unwrap_err(),
        Stop::Work
    );
    let only_self = round(&active, &[false, true], &p, Mode::Plain { cost_normalize: false });
    let result = make()
        .generate(only_self, &mut arena, vec![], vec![], |_| false)
        .unwrap();
    assert!(result.empty.is_none() && result.clauses.is_empty());
}

#[test]
fn only_the_eighth_fast_rejection_is_charged_and_the_remainder_is_local() {
    let p = precedence();
    let mut arena = ClauseArena::new();
    let mut entries: Vec<_> = (0..8)
        .map(|_| active(&mut arena, vec![pred(false, ctor(c(2)))]))
        .collect();
    entries.push(active(&mut arena, vec![pred(true, ctor(c(1)))]));
    let mut batch = Batch {
        arena: &mut arena,
        clauses: vec![],
    };
    let round = round(&entries, &[true; 9], &p, Mode::Plain { cost_normalize: false });
    let mut charged = 0;
    for n in [7, 7, 8] {
        round
            .resolve(
                &(0..n).collect::<Vec<_>>(),
                &mut batch,
                &mut |units| {
                    charged += units;
                    true
                },
                &mut false,
            )
            .unwrap();
        assert_eq!(charged, usize::from(n == 8));
    }
}

#[test]
fn normalization_accumulates_across_directions_without_budget_overflow() {
    let mut cost = Cost::default();
    assert_eq!(cost.units(7), 0);
    assert_eq!(cost.units(usize::MAX), usize::MAX / 8 + 1);
    assert_eq!(cost.units(2), 1);
    assert_eq!(cost.units(0), 0);
    let p = precedence();
    let mut arena = ClauseArena::new();
    let active = [
        active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
        active(&mut arena, vec![pred(true, ctor(c(1)))]),
    ];
    let mut batch = Batch {
        arena: &mut arena,
        clauses: vec![],
    };
    let mut normalized = Cost::default();
    for mode in [
        Mode::Plain { cost_normalize: false },
        Mode::Avatar {
            cost_normalize: false,
        },
        Mode::Avatar {
            cost_normalize: true,
        },
    ] {
        let r = round(&active, &[true, true], &p, mode);
        let mut paid = 0;
        for _ in 0..8 {
            r.superpose(
                Direction::IntoGiven,
                &[0],
                &mut normalized,
                &mut batch,
                &mut |n| {
                    paid += n;
                    true
                },
                &mut false,
            )
            .unwrap();
        }
        if matches!(
            mode,
            Mode::Avatar {
                cost_normalize: true
            }
        ) {
            assert!(paid > 8);
        } else {
            assert_eq!(paid, 8);
        }
    }
    assert!(batch
        .clauses
        .iter()
        .all(|&id| arena.get(id).lits == [pred(true, c(2))]));
}

#[test]
fn shared_rhs_injectivity_requires_a_live_and_model_valid_partner() {
    let mut arena = ClauseArena::new();
    let (x, y) = (FoTerm::Var(VarId(0)), FoTerm::Var(VarId(1)));
    let ax = active(
        &mut arena,
        vec![eq(false, ctor(x.clone()), ctor(y.clone())), eq(true, x, y)],
    )
    .cid;
    let rule = detect_injectivity_rule(ax, arena.get(ax)).unwrap();
    let injectivity = HashMap::from([(SymId(3), vec![rule])]);
    let first = active(&mut arena, vec![eq(true, ctor(c(1)), c(0))]).cid;
    let second = active(&mut arena, vec![eq(true, c(0), ctor(c(2)))]).cid;
    for (live, valid) in [(false, true), (true, false), (true, true)] {
        let mut by_rhs = HashMap::new();
        let mut out = vec![];
        let mut units = UnitRules {
            ac: &mut AcTracker::default(),
            projectors: &HashMap::new(),
            injectivity: &injectivity,
            by_rhs: &mut by_rhs,
            alive: &[live, true],
            sym_sorts: &[],
        };
        units.derive(
            first,
            0,
            &ctor(c(1)),
            &c(0),
            1,
            &mut arena,
            &mut out,
            |_| true,
        );
        assert!(out.is_empty());
        units.derive(
            second,
            1,
            &c(0),
            &ctor(c(2)),
            2,
            &mut arena,
            &mut out,
            |id| {
                assert_eq!(id, first);
                valid
            },
        );
        assert_eq!(out.len(), usize::from(live && valid));
        if let Some(&derived) = out.first() {
            assert_eq!(arena.get(derived).lits, [eq(true, c(2), c(1))]);
        }
    }
}

#[test]
fn a_full_rhs_bucket_reuses_retired_slots_before_the_next_global_compaction() {
    let mut arena = ClauseArena::new();
    let (x, y) = (FoTerm::Var(VarId(0)), FoTerm::Var(VarId(1)));
    let ax = active(
        &mut arena,
        vec![eq(false, ctor(x.clone()), ctor(y.clone())), eq(true, x, y)],
    )
    .cid;
    let rule = detect_injectivity_rule(ax, arena.get(ax)).unwrap();
    let injectivity = HashMap::from([(SymId(3), vec![rule])]);
    let first = active(&mut arena, vec![eq(true, ctor(c(1)), c(0))]).cid;
    let second = active(&mut arena, vec![eq(true, c(0), ctor(c(2)))]).cid;
    let key = (SymId(3), c(0));
    let mut by_rhs = HashMap::from([(
        key.clone(),
        (0..8).map(|slot| (first, slot, true)).collect(),
    )]);
    let mut alive = [false; 9];
    alive[7] = true;
    alive[8] = true;
    let mut out = vec![];
    UnitRules {
        ac: &mut AcTracker::default(),
        projectors: &HashMap::new(),
        injectivity: &injectivity,
        by_rhs: &mut by_rhs,
        alive: &alive,
        sym_sorts: &[],
    }
    .derive(
        second,
        8,
        &c(0),
        &ctor(c(2)),
        2,
        &mut arena,
        &mut out,
        |_| false,
    );
    assert!(out.is_empty());
    assert_eq!(by_rhs[&key], [(first, 7, true), (second, 8, false)]);
}

#[test]
fn constructor_and_projector_orientations_are_preserved_in_the_proof_origin() {
    let project = |t| FoTerm::app(SymId(4), [t]);
    let x = FoTerm::Var(VarId(0));
    for ctor_left in [true, false] {
        for proj_left in [true, false] {
            let mut arena = ClauseArena::new();
            let (left, right) = if ctor_left {
                (ctor(c(1)), c(2))
            } else {
                (c(2), ctor(c(1)))
            };
            let projector = project(ctor(x.clone()));
            let proj = if proj_left {
                eq(true, projector, x.clone())
            } else {
                eq(true, x.clone(), projector)
            };
            let given = active(&mut arena, vec![eq(true, left.clone(), right.clone())]).cid;
            let target = active(&mut arena, vec![proj]).cid;
            let mut out = vec![];
            UnitRules {
                ac: &mut AcTracker::default(),
                projectors: &HashMap::from([(SymId(3), vec![(target, proj_left)])]),
                injectivity: &HashMap::new(),
                by_rhs: &mut HashMap::new(),
                alive: &[true, true],
                sym_sorts: &[],
            }
            .derive(given, 0, &left, &right, 0, &mut arena, &mut out, |_| true);
            assert_eq!(out.len(), 1);
            let result = arena.get(out[0]);
            let StepOrigin::Superposition {
                eq_c,
                target_c,
                lhs_to_rhs,
                arg_index,
                path,
                ..
            } = &result.origin
            else {
                panic!("projector must rewrite the constructor");
            };
            assert_eq!(
                (*eq_c, *target_c, *lhs_to_rhs, *arg_index),
                (given, target, ctor_left, usize::from(!proj_left))
            );
            assert_eq!(path, &[0]);
            let expected = if proj_left {
                eq(true, project(c(2)), c(1))
            } else {
                eq(true, c(1), project(c(2)))
            };
            assert_eq!(result.lits, [expected]);
        }
    }
}

#[test]
fn superposition_pays_before_arena_check_and_excludes_a_second_self_attempt() {
    let p = precedence();
    let mut arena = ClauseArena::new();
    let active = [active(&mut arena, vec![eq(true, ctor(c(1)), c(2))])];
    let mut r = round(&active, &[true], &p, Mode::Plain { cost_normalize: false });
    r.max_arena = arena.len();
    let mut batch = Batch {
        arena: &mut arena,
        clauses: vec![],
    };
    let mut cost = Cost::default();
    r.superpose(
        Direction::IntoGiven,
        &[0],
        &mut cost,
        &mut batch,
        &mut |_| panic!("self"),
        &mut false,
    )
    .unwrap();
    for pay in [false, true] {
        let mut charges = 0;
        let result = r.superpose(
            Direction::FromGiven,
            &[0],
            &mut cost,
            &mut batch,
            &mut |n| {
                charges += n;
                pay
            },
            &mut false,
        );
        assert_eq!(charges, 1);
        assert_eq!(result, Err(if pay { Stop::Arena } else { Stop::Work }));
    }
}

#[test]
fn eq_proxy_suppresses_superposition_but_preserves_eq_resolution() {
    let p = precedence();
    let mut arena = ClauseArena::new();
    // Active[0]: ctor(c1) = c2. Active[1]: P(ctor(c1)) (needs superposition) vs ctor(c1) != c2 (needs resolution).
    let active_sup = [
        active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
        active(&mut arena, vec![pred(true, ctor(c(1)))]),
    ];
    let mut idx = InferenceIndex::default();
    idx.index_seed(
        0,
        &arena.get(active_sup[0].cid).lits,
        &[0],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::R,
    );
    let mut r = round(
        &active_sup,
        &[true, true],
        &p,
        Mode::Plain { cost_normalize: false },
    );
    r.eq_proxy = EqProxyMode::R;
    let res = idx
        .generate(r, &mut arena, vec![], vec![], |_| true)
        .unwrap();
    assert!(
        res.clauses.is_empty(),
        "eq_proxy=R must suppress superposition into P(ctor(c1))"
    );

    // But `+Eq × -Eq` resolution MUST still derive `□`!
    let active_res = [
        active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
        active(&mut arena, vec![eq(false, c(2), ctor(c(1)))]),
    ];
    let mut idx2 = InferenceIndex::default();
    idx2.index_seed(
        0,
        &arena.get(active_res[0].cid).lits,
        &[0],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::R,
    );
    let mut r2 = round(
        &active_res,
        &[true, true],
        &p,
        Mode::Plain { cost_normalize: false },
    );
    r2.eq_proxy = EqProxyMode::R;
    let res2 = idx2
        .generate(r2, &mut arena, vec![], vec![], |_| true)
        .unwrap();
    assert!(
        res2.empty.is_some(),
        "eq_proxy must preserve symmetric +Eq × -Eq binary resolution"
    );
}

#[test]
fn eq_proxy_rst_allows_top_level_neg_eq_superposition_and_blocks_subterm_and_pred() {
    let p = precedence();
    let mut arena = ClauseArena::new();

    // 1. Subterm in predicate `P(ctor(c1))` + `ctor(c1) = c2`: MUST emit 0 clauses under `Rst`.
    let active_pred = [
        active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
        active(&mut arena, vec![pred(true, ctor(c(1)))]),
    ];
    let mut idx_p = InferenceIndex::default();
    idx_p.index_seed(
        0,
        &arena.get(active_pred[0].cid).lits,
        &[0],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::Rst,
    );
    let mut r_p = round(
        &active_pred,
        &[true, true],
        &p,
        Mode::Plain { cost_normalize: false },
    );
    r_p.eq_proxy = EqProxyMode::Rst;
    let res_p = idx_p
        .generate(r_p, &mut arena, vec![], vec![], |_| true)
        .unwrap();
    assert!(
        res_p.clauses.is_empty(),
        "ep=RST must block predicate superposition into P(ctor(c1))"
    );

    // 2. Proper subterm in negative equality `ctor(ctor(c1)) != c0` + `ctor(c1) = c2`:
    //    MUST emit 0 clauses under `Rst` (top-level `path = []` only!).
    let active_sub = [
        active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
        active(&mut arena, vec![eq(false, ctor(ctor(c(1))), c(0))]),
    ];
    let mut idx_s = InferenceIndex::default();
    idx_s.index_seed(
        0,
        &arena.get(active_sub[0].cid).lits,
        &[0],
        OrderingKind::Kbo,
        &p,
        true,
        EqProxyMode::Rst,
    );
    let mut r_s = round(
        &active_sub,
        &[true, true],
        &p,
        Mode::Plain { cost_normalize: false },
    );
    r_s.eq_proxy = EqProxyMode::Rst;
    let res_s = idx_s
        .generate(r_s, &mut arena, vec![], vec![], |_| true)
        .unwrap();
    assert!(
        res_s.clauses.is_empty(),
        "ep=RST must block subterm superposition inside ctor(ctor(c1)) != c2"
    );

    // 3. Top-level negative equality `ctor(c1) != ctor(c2)` + `ctor(c1) = c2`:
    //    MUST derive `c2 != ctor(c2)` in BOTH `IntoGiven` and `FromGiven` arrival orders!
    for rev_order in [false, true] {
        let active_top = if !rev_order {
            [
                active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
                active(&mut arena, vec![eq(false, ctor(c(1)), ctor(c(2)))]),
            ]
        } else {
            [
                active(&mut arena, vec![eq(false, ctor(c(1)), ctor(c(2)))]),
                active(&mut arena, vec![eq(true, ctor(c(1)), c(2))]),
            ]
        };
        let mut idx_t = InferenceIndex::default();
        idx_t.index_seed(
            0,
            &arena.get(active_top[0].cid).lits,
            &[0],
            OrderingKind::Kbo,
            &p,
            true,
            EqProxyMode::Rst,
        );
        let mut r_t = round(
            &active_top,
            &[true, true],
            &p,
            Mode::Plain { cost_normalize: false },
        );
        r_t.eq_proxy = EqProxyMode::Rst;
        let res_t = idx_t
            .generate(r_t, &mut arena, vec![], vec![], |_| true)
            .unwrap();
        assert!(
            res_t.clauses.iter().any(|&cid| {
                let cl = arena.get(cid);
                matches!(cl.origin, StepOrigin::Superposition { ref path, .. } if path.is_empty())
                    && cl.lits == [eq(false, c(2), ctor(c(2)))]
            }),
            "ep=RST (rev_order={rev_order}) must derive top-level c2 != ctor(c2) via path=[] Superposition"
        );
    }

    // 4. The smaller side of a strictly oriented rule is itself compound.
    // RST may expand the whole side, never its occurrence below another ctor.
    for rev_order in [false, true] {
        let rule = active(&mut arena, vec![eq(true, ctor(ctor(c(1))), ctor(c(2)))]);
        let target = active(&mut arena, vec![eq(false, ctor(c(2)), ctor(ctor(c(2))))]);
        let active_rhs = if rev_order { [target, rule] } else { [rule, target] };
        let mut idx_r = InferenceIndex::default();
        idx_r.index_seed(
            0,
            &arena.get(active_rhs[0].cid).lits,
            &[0],
            OrderingKind::Kbo,
            &p,
            true,
            EqProxyMode::Rst,
        );
        let mut r_r = round(
            &active_rhs,
            &[true, true],
            &p,
            Mode::Plain { cost_normalize: false },
        );
        r_r.eq_proxy = EqProxyMode::Rst;
        let res_r = idx_r
            .generate(r_r, &mut arena, vec![], vec![], |_| true)
            .unwrap();
        assert!(
            res_r.clauses.iter().any(|&cid| {
                let cl = arena.get(cid);
                matches!(
                    cl.origin,
                    StepOrigin::Superposition {
                        lhs_to_rhs: false,
                        ref path,
                        ..
                    } if path.is_empty()
                ) && cl.lits == [eq(false, ctor(ctor(c(1))), ctor(ctor(c(2))))]
            }),
            "ep=RST (rev_order={rev_order}) must allow unoriented RHS->LHS top-level rewrite into negative equality"
        );
    }
}

#[test]
fn extensionality_detector_recognizes_ext_axioms_and_rejects_transitivity() {
    let x = FoTerm::Var(VarId::new(0, 0));
    let y = FoTerm::Var(VarId::new(1, 0));
    let z = FoTerm::Var(VarId::new(2, 0));
    // Set extensionality: X = Y ∨ ¬P(X) ∨ ¬P(Y) -> recognized at index 0.
    let ext = vec![
        eq(true, x.clone(), y.clone()),
        pred(false, x.clone()),
        pred(false, y.clone()),
    ];
    assert_eq!(detect_extensionality_lit(&ext), Some((0, 0)));
    // Transitivity: X = Y ∨ X != Z ∨ Y != Z -> rejected!
    let trans = vec![
        eq(true, x.clone(), y.clone()),
        eq(false, x.clone(), z.clone()),
        eq(false, y.clone(), z),
    ];
    assert_eq!(detect_extensionality_lit(&trans), None);
    // Reflexive / single var: X = X ∨ P(X) -> rejected!
    assert_eq!(
        detect_extensionality_lit(&[eq(true, x.clone(), x.clone()), pred(true, x)]),
        None
    );
}

#[test]
fn urr_inloop_collapses_multi_guard_horn_clause_and_respects_avatar_validity() {
    let mut arena = ClauseArena::new();
    let x = FoTerm::Var(VarId(0));
    let p_lit = |pos: bool, sym: u32, arg: FoTerm| FoLit {
        positive: pos,
        atom: FoAtom::pred(SymId(sym), [arg]),
    };
    // Units: T1(c1), T2(c1). Rule: ¬T1(X) ∨ ¬T2(X) ∨ Q(X).
    let u1 = active(&mut arena, vec![p_lit(true, 10, c(1))]);
    let u2 = active(&mut arena, vec![p_lit(true, 11, c(1))]);
    let rule = active(
        &mut arena,
        vec![
            p_lit(false, 10, x.clone()),
            p_lit(false, 11, x.clone()),
            p_lit(true, 12, x),
        ],
    );
    let mut urr = UrrIndex::default();
    urr.insert_clause(u1.cid, 0, &arena.get(u1.cid).lits, u1.max_var);
    urr.insert_clause(u2.cid, 1, &arena.get(u2.cid).lits, u2.max_var);
    urr.insert_clause(rule.cid, 2, &arena.get(rule.cid).lits, rule.max_var);

    // When u2 is invalid in AVATAR branch, URR must NOT derive Q(c1).
    let mut out_blocked = vec![];
    urr.derive_for_given(
        rule.cid,
        &rule.selected,
        rule.max_var,
        &[true, true, true],
        &[],
        1,
        4096,
        &mut arena,
        &|cid| cid != u2.cid,
        &mut |_| true,
        &mut out_blocked,
    )
    .unwrap();
    assert!(
        out_blocked.is_empty(),
        "URR must never use branch-invalid unit partners"
    );

    // When both units are valid, URR collapses ¬T1(X) ∨ ¬T2(X) ∨ Q(X) -> Q(c1) in 1 step!
    let mut out = vec![];
    urr.derive_for_given(
        rule.cid,
        &rule.selected,
        rule.max_var,
        &[true, true, true],
        &[],
        1,
        4096,
        &mut arena,
        &|_| true,
        &mut |_| true,
        &mut out,
    )
    .unwrap();
    assert!(
        out.iter()
            .any(|&cid| arena.get(cid).lits == [p_lit(true, 12, c(1))]),
        "URR must derive unit Q(c1) in one step"
    );

    // Backward URR: inserting ¬Q(c1) resolves against Q(X) and both guards -> derives `□`!
    let neg_q = active(&mut arena, vec![p_lit(false, 12, c(1))]);
    urr.insert_clause(neg_q.cid, 3, &arena.get(neg_q.cid).lits, neg_q.max_var);
    let mut out_empty = vec![];
    urr.derive_for_given(
        neg_q.cid,
        &neg_q.selected,
        neg_q.max_var,
        &[true, true, true, true],
        &[],
        2,
        4096,
        &mut arena,
        &|_| true,
        &mut |_| true,
        &mut out_empty,
    )
    .unwrap();
    assert!(
        out_empty.iter().any(|&cid| arena.get(cid).is_empty()),
        "backward URR must collapse rule + units + negated goal directly to □"
    );

    // newest-first traversal finds a unit added after 80 LIVE older units
    // (before `compact()`), AND still finds it after killing >50% and calling `compact()`.
    let mut urr_many = UrrIndex::default();
    let mut alive_many = Vec::new();
    let mut arena2 = ClauseArena::new();
    for i in 0..80u32 {
        let u = active(&mut arena2, vec![p_lit(true, 10, c(100 + i))]);
        urr_many.insert_clause(u.cid, i as usize, &arena2.get(u.cid).lits, u.max_var);
        alive_many.push(true);
    }
    let fresh_u = active(&mut arena2, vec![p_lit(true, 10, c(1))]);
    urr_many.insert_clause(fresh_u.cid, 80, &arena2.get(fresh_u.cid).lits, fresh_u.max_var);
    alive_many.push(true);
    let u2_b = active(&mut arena2, vec![p_lit(true, 11, c(1))]);
    urr_many.insert_clause(u2_b.cid, 81, &arena2.get(u2_b.cid).lits, u2_b.max_var);
    alive_many.push(true);
    let rule2 = active(
        &mut arena2,
        vec![
            p_lit(false, 10, FoTerm::Var(VarId(0))),
            p_lit(false, 11, FoTerm::Var(VarId(0))),
            p_lit(true, 12, FoTerm::Var(VarId(0))),
        ],
    );
    alive_many.push(true);
    let mut out_before_compact = vec![];
    urr_many
        .derive_for_given(
            rule2.cid,
            &rule2.selected,
            rule2.max_var,
            &alive_many,
            &[],
            1,
            4096,
            &mut arena2,
            &|_| true,
            &mut |_| true,
            &mut out_before_compact,
        )
        .unwrap();
    assert!(
        out_before_compact
            .iter()
            .any(|&cid| arena2.get(cid).lits == [p_lit(true, 12, c(1))]),
        "newest-first URR must find a newly derived unit past 80 live older units before compact"
    );
    for slot in alive_many.iter_mut().take(60) {
        *slot = false; // > 1/2 dead to exercise repacking compact!
    }
    urr_many.compact(&alive_many);
    let mut out_fresh = vec![];
    urr_many
        .derive_for_given(
            rule2.cid,
            &rule2.selected,
            rule2.max_var,
            &alive_many,
            &[],
            1,
            4096,
            &mut arena2,
            &|_| true,
            &mut |_| true,
            &mut out_fresh,
        )
        .unwrap();
    assert!(
        out_fresh
            .iter()
            .any(|&cid| arena2.get(cid).lits == [p_lit(true, 12, c(1))]),
        "repacking compact must preserve newest-first URR visibility"
    );
}

#[test]
fn occurrence_precedence_ranks_later_definitions_above_earlier_primitives() {
    use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource, RawInputClause};
    use std::sync::Arc;
    let mut table = SymTable::<u32>::new();
    let prim = table.intern(CanonicalTerm::Global(10), 1);
    let defn = table.intern(CanonicalTerm::Global(11), 1);
    let meta = table.snapshot_meta();
    let mk = |lits: Vec<FoLit>, is_conjecture: bool| RawInputClause {
        lits,
        meta: InputClauseMeta {
            source: InputSource::Premise(0),
            root_source: InputSource::Premise(0),
            step: Arc::new(CnfStep::Leaf),
            is_conjecture,
        },
    };
    let x = FoTerm::Var(VarId(0));
    let inputs = vec![
        mk(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(prim, [x.clone()]),
                    FoTerm::app(prim, [x.clone()]),
                ),
            }],
            false,
        ),
        mk(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::app(defn, [x.clone()]), FoTerm::app(prim, [x])),
            }],
            false,
        ),
    ];
    let prec = SymPrecedence::by_kind(
        SymPrecedenceKind::Occurrence,
        &meta,
        &[1; 3],
        &[false; 3],
        &inputs,
        false,
        false,
        false,
    );
    assert_eq!(
        orient_eq(
            OrderingKind::Kbo,
            &FoTerm::app(defn, [FoTerm::Var(VarId(0))]),
            &FoTerm::app(prim, [FoTerm::Var(VarId(0))]),
            &prec,
        ),
        Some(true),
        "later-occurring definition symbol must outrank earlier primitive symbol"
    );
}

#[test]
fn fsd_and_bsd_enforce_weight_and_check_caps_on_oversized_clauses() {
    use crate::engines::superposition::calculus::{
        backward_subsumption_demodulate_single_rule, forward_subsumption_demodulate,
        CondRewriteIndex, UnitLitIndex,
    };

    let mut table = SymTable::<u32>::new();
    let s_c1 = table.intern(CanonicalTerm::Global(1), 0);
    let s_c2 = table.intern(CanonicalTerm::Global(2), 0);
    let s_ctor = table.intern(CanonicalTerm::Global(3), 1);
    let s_pred = table.intern(CanonicalTerm::Global(4), 1);
    let s_bin = table.intern(CanonicalTerm::Global(5), 2);
    let sym_sorts = vec![0u16; table.len()];
    let is_skolem = vec![false; table.len()];
    let prec = SymPrecedence::by_kind(
        SymPrecedenceKind::InvFreq,
        &table.snapshot_meta(),
        &vec![1; table.len()],
        &vec![false; table.len()],
        &[],
        false,
        false,
        false,
    );

    let x = FoTerm::Var(VarId(0));
    let y = FoTerm::Var(VarId(1));
    let mut arena = ClauseArena::new();
    let mut conds = CondRewriteIndex::default();
    let units = UnitLitIndex::default();

    // 1. Unoriented conditional commutativity rule `¬P(X) ∨ bin(X, Y) = bin(Y, X)`
    let unoriented_lits = vec![
        FoLit {
            positive: false,
            atom: FoAtom::pred(s_pred, [x.clone()]),
        },
        FoLit {
            positive: true,
            atom: FoAtom::Eq(
                FoTerm::app(s_bin, [x.clone(), y.clone()]),
                FoTerm::app(s_bin, [y.clone(), x.clone()]),
            ),
        },
    ];
    let unoriented_cid = arena.alloc(unoriented_lits.clone(), StepOrigin::AvatarAssume, 0, 1);
    let unoriented_rules = conds.insert_clause(
        unoriented_cid,
        0,
        &unoriented_lits,
        1,
        1,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &is_skolem,
    );
    assert!(!unoriented_rules.is_empty());

    // 2. Oriented conditional rule `¬P(X) ∨ ctor(X) = c1`
    let oriented_lits = vec![
        FoLit {
            positive: false,
            atom: FoAtom::pred(s_pred, [x.clone()]),
        },
        FoLit {
            positive: true,
            atom: FoAtom::Eq(FoTerm::app(s_ctor, [x]), FoTerm::constant(s_c1)),
        },
    ];
    let oriented_cid = arena.alloc(oriented_lits.clone(), StepOrigin::AvatarAssume, 0, 1);
    let oriented_rules = conds.insert_clause(
        oriented_cid,
        1,
        &oriented_lits,
        0,
        1,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &is_skolem,
    );
    assert_eq!(oriented_rules.len(), 1);
    let alive = vec![true, true];

    // Helper: nested unary term `ctor^depth(base)` with exact weight `depth + 1`.
    let nest = |depth: usize, base: FoTerm| {
        let mut t = base;
        for _ in 0..depth {
            t = FoTerm::app(s_ctor, [t]);
        }
        t
    };

    // (a) Oversized clause (`weight > MAX_FSD_CLAUSE_WEIGHT = 256`) exits immediately with 0 checks.
    let huge_term = nest(260, FoTerm::constant(s_c1));
    let huge_cid = arena.alloc(
        vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(s_pred, [FoTerm::constant(s_c1)]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::Eq(huge_term, FoTerm::constant(s_c2)),
            },
        ],
        StepOrigin::AvatarAssume,
        0,
        1,
    );
    assert!(arena.get(huge_cid).weight > 256);
    let (fsd_cid, fsd_checks) = forward_subsumption_demodulate(
        huge_cid,
        &conds,
        &units,
        &alive,
        &is_skolem,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &|_| true,
        &mut arena,
    );
    assert_eq!(fsd_cid, huge_cid);
    assert_eq!(fsd_checks, 0);
    let (bsd_res, bsd_checks) = backward_subsumption_demodulate_single_rule(
        huge_cid,
        &oriented_rules[0],
        &units,
        &alive,
        &is_skolem,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &|_| true,
        &mut arena,
    );
    assert!(bsd_res.is_none());
    assert_eq!(bsd_checks, 0);

    // (b) Unoriented rule against a large subterm (`weight > MAX_FSD_UNORIENTED_SUB_WEIGHT = 96`)
    // inside a clause with total weight <= 256 is skipped without KBO orientation blowup.
    let big_bin = FoTerm::app(
        s_bin,
        [
            nest(55, FoTerm::constant(s_c2)),
            nest(55, FoTerm::constant(s_c1)),
        ],
    );
    assert!(big_bin.weight() > 96);
    let big_bin_cid = arena.alloc(
        vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(s_pred, [nest(55, FoTerm::constant(s_c2))]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::Eq(big_bin, FoTerm::constant(s_c1)),
            },
        ],
        StepOrigin::AvatarAssume,
        0,
        1,
    );
    assert!(arena.get(big_bin_cid).weight <= 256);
    let (unor_res, unor_checks) = backward_subsumption_demodulate_single_rule(
        big_bin_cid,
        &unoriented_rules[0],
        &units,
        &alive,
        &is_skolem,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &|_| true,
        &mut arena,
    );
    assert!(
        unor_res.is_none(),
        "unoriented rule must skip subterm above weight 96"
    );
    assert_eq!(
        unor_checks, 1,
        "oversized unoriented subterm bills 1 structural check and bails before KBO orientation"
    );

    // (c) Deep matching spine (`100` nested `ctor` subterms, non-matching guard `P(c2)`) must hit
    // per-clause FSD/BSD check caps cleanly instead of scanning unboundedly.
    let deep_cid = arena.alloc(
        vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(s_pred, [FoTerm::constant(s_c2)]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::Eq(nest(100, FoTerm::constant(s_c1)), FoTerm::constant(s_c2)),
            },
        ],
        StepOrigin::AvatarAssume,
        0,
        1,
    );
    assert!(arena.get(deep_cid).weight <= 256);
    let (_, deep_fsd_checks) = forward_subsumption_demodulate(
        deep_cid,
        &conds,
        &units,
        &alive,
        &is_skolem,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &|_| true,
        &mut arena,
    );
    assert!(
        deep_fsd_checks >= 64 && deep_fsd_checks <= 72,
        "FSD checks must stop promptly at MAX_FSD_CHECKS_PER_CLAUSE (got {deep_fsd_checks})"
    );
    let (_, deep_bsd_checks) = backward_subsumption_demodulate_single_rule(
        deep_cid,
        &oriented_rules[0],
        &units,
        &alive,
        &is_skolem,
        OrderingKind::Kbo,
        &prec,
        &sym_sorts,
        &|_| true,
        &mut arena,
    );
    assert!(
        deep_bsd_checks >= 32 && deep_bsd_checks <= 40,
        "BSD checks must stop promptly at MAX_BSD_CHECKS_PER_CLAUSE (got {deep_bsd_checks})"
    );
}
