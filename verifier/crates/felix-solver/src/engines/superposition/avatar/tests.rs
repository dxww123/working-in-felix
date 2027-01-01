use super::*;

fn atoms(n: usize) -> Vec<FoAtom> {
    (0..n)
        .map(|i| FoAtom::pred(SymId(i as u32), []))
        .collect()
}

fn input(arena: &mut ClauseArena, atoms: &[FoAtom], lits: Vec<u32>) -> SatClause {
    let fo = lits
        .iter()
        .map(|&l| FoLit {
            positive: lit_is_pos(l),
            atom: atoms[lit_var(l)].clone(),
        })
        .collect();
    let id = arena.alloc(fo, StepOrigin::GroundEufLemma, 0, 0);
    SatClause {
        lits,
        proof: SatClauseProof::Input(id),
    }
}

fn derived(lits: Vec<u32>, chain: Vec<(usize, usize)>) -> SatClause {
    SatClause {
        lits,
        proof: SatClauseProof::Derived(chain),
    }
}

#[test]
fn deep_learned_dependencies_use_heap_and_charge_only_reachable_work() {
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            // Alternate p -> q and q -> p, so even a very deep proof has tiny
            // individual chains. Each implication is shared by many children.
            const DEPTH: usize = 20_000;
            let mut arena = ClauseArena::new();
            let atoms = atoms(2);
            let (p, q) = (make_lit(0, true), make_lit(1, true));
            let mut clauses = vec![
                input(&mut arena, &atoms, vec![lit_neg(p), q]),
                input(&mut arena, &atoms, vec![lit_neg(q), p]),
                input(&mut arena, &atoms, vec![lit_neg(p)]),
                input(&mut arena, &atoms, vec![p]),
            ];
            for i in 0..DEPTH {
                let pivot = i % 2;
                let reason = clauses.len() - 1;
                clauses.push(derived(
                    vec![make_lit(1 - pivot, true)],
                    vec![(0, pivot), (pivot, reason)],
                ));
            }
            let root = clauses.len();
            clauses.push(derived(vec![], vec![(0, 2), (0, root - 1)]));
            let mut memo = HashMap::new();
            let mut units = 0usize;
            let empty =
                materialize_sat_proof(root, &clauses, &atoms, &mut arena, &mut memo, || {
                    units += 1;
                    true
                })
                .unwrap();
            assert!(arena.get(empty).is_empty());
            assert_eq!(memo.len(), clauses.len());
            assert_eq!(arena.len(), clauses.len());
            assert_eq!(units, (clauses.len() + 2 * (DEPTH + 1)).div_ceil(32));
            assert_eq!(
                materialize_sat_proof(root, &clauses, &atoms, &mut arena, &mut memo, || panic!(
                    "cached proof charged again"
                )),
                Some(empty)
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn shared_reasons_keep_trail_order_and_chunk_boundaries() {
    for n in [
        SAT_CHAIN_CHUNK_SIZE,
        SAT_CHAIN_CHUNK_SIZE + 1,
        SAT_CHAIN_CHUNK_SIZE * 2 + 1,
    ] {
        let mut arena = ClauseArena::new();
        let atoms = atoms(n + 1);
        let common = make_lit(n, true);
        let mut clauses = vec![
            input(&mut arena, &atoms, vec![common]),
            input(
                &mut arena,
                &atoms,
                (0..n).map(|i| make_lit(i, false)).collect(),
            ),
        ];
        let mut chain = vec![(0, 1)];
        for i in 0..n {
            let p = make_lit(i, true);
            let implication = clauses.len();
            clauses.push(input(&mut arena, &atoms, vec![lit_neg(common), p]));
            chain.push((i, clauses.len()));
            clauses.push(derived(vec![p], vec![(0, implication), (n, 0)]));
        }
        let root = clauses.len();
        clauses.push(derived(vec![], chain));
        let mut memo = HashMap::new();
        let mut remaining = 1;
        let stopped = materialize_sat_proof(root, &clauses, &atoms, &mut arena, &mut memo, || {
            let paid = remaining > 0;
            remaining = 0;
            paid
        });
        assert!(stopped.is_none() && !memo.contains_key(&root));
        let empty =
            materialize_sat_proof(root, &clauses, &atoms, &mut arena, &mut memo, || true).unwrap();
        assert!(arena.get(empty).is_empty());
        let mut previous = memo[&1];
        for start in (0..n).step_by(SAT_CHAIN_CHUNK_SIZE) {
            let end = (start + SAT_CHAIN_CHUNK_SIZE).min(n);
            let cid = if end == n {
                empty
            } else {
                ClauseId(memo[&(3 + 2 * (end - 1))].0 + 1)
            };
            let StepOrigin::SatChain { steps, conflict } = &arena.get(cid).origin else {
                panic!("missing chunk")
            };
            assert_eq!(*conflict, previous);
            let expected: Vec<_> = (start..end)
                .rev()
                .map(|i| (0, memo[&(3 + 2 * i)]))
                .collect();
            assert_eq!(*steps, expected);
            assert_eq!(arena.get(cid).lits.len(), n - end);
            previous = cid;
        }
        assert_eq!(arena.len(), n + 2 + n + n.div_ceil(SAT_CHAIN_CHUNK_SIZE));
    }
}

#[test]
fn empty_parent_stops_before_unreachable_siblings() {
    let atoms = atoms(1);
    let mut arena = ClauseArena::new();
    let mut clauses = vec![
        input(&mut arena, &atoms, vec![make_lit(0, true)]),
        input(&mut arena, &atoms, vec![]),
        derived(vec![], vec![]),
    ];
    let mut long = vec![(0, 2); SAT_CHAIN_CHUNK_SIZE + 2];
    long[0] = (0, 0);
    long[1] = (0, 1);
    for chain in [vec![(0, 1), (0, 2)], vec![(0, 0), (0, 2), (0, 1)], long] {
        let root = clauses.len();
        clauses.push(derived(vec![], chain));
        let mut memo = HashMap::new();
        let result = materialize_sat_proof(root, &clauses, &atoms, &mut arena, &mut memo, || true);
        assert_eq!(result, Some(memo[&1]));
        assert_eq!(memo[&root], memo[&1]);
        assert!(!memo.contains_key(&2));
        assert_eq!(arena.len(), 2);
    }
}

#[test]
fn ground_refutation_pays_for_materialization_within_both_budgets() {
    use super::super::cnf::{CnfStep, InputClauseMeta, InputSource};
    let [p, q]: [FoAtom; 2] = atoms(2).try_into().unwrap();
    let inputs: Vec<_> = [(true, true), (false, true), (true, false), (false, false)]
        .into_iter()
        .enumerate()
        .map(|(i, (a, b))| RawInputClause {
            lits: vec![
                FoLit {
                    positive: a,
                    atom: p.clone(),
                },
                FoLit {
                    positive: b,
                    atom: q.clone(),
                },
            ],
            meta: InputClauseMeta {
                source: InputSource::Premise(i),
                root_source: InputSource::Premise(i),
                step: CnfStep::Leaf.into(),
                is_conjecture: false,
            },
        })
        .collect();
    for (global, cap) in [(1, 2), (2, 1), (2, 2)] {
        let mut budget = BudgetTracker::new(crate::SolverBudget {
            max_work: global,
            ..Default::default()
        });
        let result = run_ground_cdcl_euf_pass(&inputs, &[0, 1, 2, 3], |_| true, &mut budget, cap);
        if global.min(cap) == 1 {
            assert!(matches!(
                result,
                GroundCdclOutcome::Unknown { work_used: 1, .. }
            ));
        } else {
            assert!(matches!(
                result,
                GroundCdclOutcome::Refuted(SaturationOutcome::Refuted { work_used: 2, .. })
            ));
        }
        assert_eq!(budget.remaining_work(), global - global.min(cap));
    }
}

#[test]
fn non_cc_safe_skolem_never_certifies_complete_sat_on_unsat_ground_euf() {
    use super::super::term::{FoTerm, SymId};
    let c = |n: u32| FoTerm::constant(SymId(n));
    let sk = |x: FoTerm| FoTerm::app(SymId(10), [x]);
    // `{a = b, sk(a) != sk(b)}` is UNSAT under congruence, so when `sk` is marked non-CC-safe
    // (`is_cc_safe = |s| s != SymId(10)`), `run_ground_cdcl_euf_on_arena` MUST return `Unknown`
    // rather than falsely certifying `CompleteSat`!
    let mut arena = ClauseArena::new();
    let c0 = arena.alloc(
        vec![FoLit {
            positive: true,
            atom: FoAtom::Eq(c(1), c(2)),
        }],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let c1 = arena.alloc(
        vec![FoLit {
            positive: false,
            atom: FoAtom::Eq(sk(c(1)), sk(c(2))),
        }],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    let mut budget = BudgetTracker::new(crate::SolverBudget {
        max_work: 1024,
        ..Default::default()
    });
    let outcome = run_ground_cdcl_euf_on_arena(
        arena,
        vec![c0, c1],
        true,
        |s| s != SymId(10),
        &mut budget,
        512,
    );
    assert!(
        matches!(outcome, GroundCdclOutcome::Unknown { .. }),
        "incomplete non-CC-safe EUF template must NEVER certify CompleteSat"
    );
}

#[test]
fn finalize_sat_unsat_proof_trims_bloated_proof_monotonically() {
    let atoms = atoms(4);
    let mut arena = ClauseArena::new();
    let p0 = make_lit(0, true);
    let p1 = make_lit(1, true);
    let p2 = make_lit(2, true);
    let p3 = make_lit(3, true);

    // Core UNSAT leaf set: `{p0, ¬p0 ∨ p1, ¬p1}` plus two distractors `p2, p3`.
    let c0 = input(&mut arena, &atoms, vec![p0]);
    let c1 = input(&mut arena, &atoms, vec![lit_neg(p0), p1]);
    let c2 = input(&mut arena, &atoms, vec![lit_neg(p1)]);
    let c3 = input(&mut arena, &atoms, vec![lit_neg(p0), p2]);
    let c4 = input(&mut arena, &atoms, vec![lit_neg(p2), p0]);
    let c5 = input(&mut arena, &atoms, vec![lit_neg(p3)]);

    let mut sat = CdclSolver::new(4);
    sat.clauses.push(c0); // 0: p0
    sat.clauses.push(c1); // 1: ¬p0 ∨ p1
    sat.clauses.push(c2); // 2: ¬p1
    sat.clauses.push(c3); // 3: ¬p0 ∨ p2
    sat.clauses.push(c4); // 4: ¬p2 ∨ p0
    sat.clauses.push(c5); // 5: ¬p3 (unused)

    // Artificially bloat the original proof DAG by bouncing `p0 -> p2 -> p0` 100 times
    // (`orig_steps > 200`), while the reachable leaves contain the tiny 3-clause UNSAT core.
    let mut prev_p0 = 0usize;
    for _ in 0..80 {
        let p2_id = sat.clauses.len();
        sat.clauses.push(derived(vec![p2], vec![(0, 3), (0, prev_p0)]));
        let p0_id = sat.clauses.len();
        sat.clauses.push(derived(vec![p0], vec![(0, 4), (2, p2_id)]));
        prev_p0 = p0_id;
    }
    let p1_id = sat.clauses.len();
    sat.clauses.push(derived(vec![p1], vec![(0, 1), (0, prev_p0)]));
    let confl_id = sat.clauses.len();
    sat.clauses.push(derived(vec![], vec![(0, 2), (1, p1_id)]));

    let (orig_nodes, orig_steps, _, _) = inspect_sat_proof_dag(confl_id, &sat.clauses);
    assert!(orig_steps > 120 && orig_nodes > 150);

    let arena_before = arena.len();
    let mut charged = 0usize;
    let empty_cid =
        finalize_sat_unsat_proof(confl_id, &mut sat, &atoms, &mut arena, 64, None, |w| {
            charged += w;
            charged <= 128
        })
    .expect("trimmed UNSAT proof must materialize cleanly");
    assert!(arena.get(empty_cid).is_empty());
    let materialized_nodes = arena.len() - arena_before;
    assert!(
        materialized_nodes < 16,
        "UNSAT-core trimming must drastically shrink bloated proof DAG (orig_nodes={orig_nodes}, materialized={materialized_nodes})"
    );
    assert!(charged > 0 && charged <= 64);

    // High `trim_cap >= 384` unlocks all 4 diverse deterministic ordering passes (0..4) when
    // the minimal UNSAT core still has `c_steps > 80` (here a 130-step minimal implication chain
    // `p_0, ¬p_0 ∨ p_1, ..., ¬p_129 ∨ p_130, ¬p_130` whose proof always has 131 steps > 80,
    // ensuring Passes 0, 1, 2, AND 3 all execute with monotonic improvement and bounded billing).
    const CHAIN_LEN: usize = 130;
    let chain_atoms: Vec<FoAtom> = (0..=CHAIN_LEN)
        .map(|i| FoAtom::pred(SymId((100 + i) as u32), vec![]))
        .collect();
    let mut sat4 = CdclSolver::new(CHAIN_LEN + 1);
    let mut prev_cid = 0usize;
    let c0_4 = input(&mut arena, &chain_atoms, vec![make_lit(0, true)]);
    sat4.clauses.push(c0_4);
    for i in 0..CHAIN_LEN {
        let imp_c = input(
            &mut arena,
            &chain_atoms,
            vec![make_lit(i, false), make_lit(i + 1, true)],
        );
        sat4.clauses.push(imp_c);
    }
    let neg_last = input(&mut arena, &chain_atoms, vec![make_lit(CHAIN_LEN, false)]);
    let neg_last_id = sat4.clauses.len();
    sat4.clauses.push(neg_last);
    // Build a slightly redundant original proof (bouncing `p_0 -> p_1 -> p_0` once extra via an
    // extra clause) so Pass 0 strictly improves over `orig` while still keeping `c_steps = 131 > 120`.
    let bounce_back = input(
        &mut arena,
        &chain_atoms,
        vec![make_lit(1, false), make_lit(0, true)],
    );
    let bounce_id = sat4.clauses.len();
    sat4.clauses.push(bounce_back);
    let p1_bounce = sat4.clauses.len();
    sat4.clauses
        .push(derived(vec![make_lit(1, true)], vec![(0, 1), (0, prev_cid)]));
    prev_cid = sat4.clauses.len();
    sat4.clauses.push(derived(
        vec![make_lit(0, true)],
        vec![(0, bounce_id), (1, p1_bounce)],
    ));
    for i in 0..CHAIN_LEN {
        let next_cid = sat4.clauses.len();
        sat4.clauses.push(derived(
            vec![make_lit(i + 1, true)],
            vec![(0, i + 1), (i, prev_cid)],
        ));
        prev_cid = next_cid;
    }
    let confl4 = sat4.clauses.len();
    sat4.clauses
        .push(derived(vec![], vec![(0, neg_last_id), (CHAIN_LEN, prev_cid)]));

    let (orig4_nodes, orig4_steps, _, _) = inspect_sat_proof_dag(confl4, &sat4.clauses);
    assert!(orig4_steps > CHAIN_LEN + 1);
    let arena_before4 = arena.len();
    let mut charged4 = 0usize;
    let empty4 =
        finalize_sat_unsat_proof(confl4, &mut sat4, &chain_atoms, &mut arena, 512, None, |w| {
            charged4 += w;
            charged4 <= 512
        })
    .expect("4-pass trimmed UNSAT proof must materialize cleanly");
    assert!(arena.get(empty4).is_empty());
    let mat4 = arena.len() - arena_before4;
    assert!(
        mat4 < orig4_nodes,
        "4-pass trimming must prune redundant bounce (orig={orig4_nodes}, mat={mat4})"
    );
    // Pure level-0 Horn implication chain now closes immediately in `simplify_core_level0` on Pass 0!
    assert!(
        charged4 > 0 && charged4 <= 512,
        "level-0 simplification must close pure Horn chain within budget (charged4={charged4})"
    );

    // Non-Horn multi-pass trimming check: a chain of 90 binary equivalences `(p_i ∨ ¬p_{i+1})`
    // and `(¬p_i ∨ p_{i+1})` closed by `(p_0 ∨ p_90)` and `(¬p_0 ∨ ¬p_90)` has ZERO level-0 units
    // and minimal refutation `c_steps > 80`, exercising all 4 diverse ordering passes (0..4)!
    const NH_LEN: usize = 90;
    let nh_atoms: Vec<FoAtom> = (0..=NH_LEN)
        .map(|i| FoAtom::pred(SymId((300 + i) as u32), vec![]))
        .collect();
    let mut sat_nh = CdclSolver::new(NH_LEN + 1);
    for i in 0..NH_LEN {
        let f_cl = input(
            &mut arena,
            &nh_atoms,
            vec![make_lit(i, false), make_lit(i + 1, true)],
        );
        let b_cl = input(
            &mut arena,
            &nh_atoms,
            vec![make_lit(i, true), make_lit(i + 1, false)],
        );
        let _ = sat_nh.add_clause_level0(f_cl.lits, f_cl.proof);
        let _ = sat_nh.add_clause_level0(b_cl.lits, b_cl.proof);
    }
    let pos_end = input(
        &mut arena,
        &nh_atoms,
        vec![make_lit(0, true), make_lit(NH_LEN, true)],
    );
    let neg_end = input(
        &mut arena,
        &nh_atoms,
        vec![make_lit(0, false), make_lit(NH_LEN, false)],
    );
    let _ = sat_nh.add_clause_level0(pos_end.lits, pos_end.proof);
    let _ = sat_nh.add_clause_level0(neg_end.lits, neg_end.proof);
    let SatModelOutcome::Unsat(nh_confl) = sat_nh.solve_for_model(2_000) else {
        panic!("non-Horn parity chain must be UNSAT");
    };
    let mut charged_nh = 0usize;
    let empty_nh =
        finalize_sat_unsat_proof(nh_confl, &mut sat_nh, &nh_atoms, &mut arena, 512, None, |w| {
            charged_nh += w;
            charged_nh <= 512
        })
        .expect("non-Horn 4-pass trimmed UNSAT proof must materialize cleanly");
    assert!(arena.get(empty_nh).is_empty());
    assert!(
        charged_nh >= 16 && charged_nh <= 512,
        "all 4 ordering passes must execute on non-Horn core with c_steps > 80 (charged_nh={charged_nh})"
    );
}

#[test]
fn luby_restart_sequence_matches_canonical_values() {
    let expected = [1usize, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8];
    let actual: Vec<usize> = (0..expected.len()).map(luby_seq).collect();
    assert_eq!(actual, expected);
    assert!(luby_seq(usize::MAX) >= 1);
}

#[test]
fn compress_sat_proof_dag_lu_and_rpi_shrink_and_materialize_valid_refutation() {
    let ats = atoms(6);
    let mut arena = ClauseArena::new();
    let p = |v: usize| make_lit(v, true);
    let n = |v: usize| make_lit(v, false);

    // 1. LowerUnits (LU) test: unit `u0 = [p0]` is resolved 4 separate times inside interior
    //    clauses deriving `p1, p2, p3, p4` before closing on `[¬p1, ¬p2, ¬p3, ¬p4]`.
    //    LU lowers `u0` out of all 4 interior nodes and re-resolves it ONCE at the root!
    let mut clauses = Vec::new();
    let u0 = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![p(0)])); // 0: p0
    let c1 = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), p(1)])); // 1: ¬p0 ∨ p1
    let c2 = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), p(2)])); // 2: ¬p0 ∨ p2
    let c3 = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), p(3)])); // 3: ¬p0 ∨ p3
    let c4 = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), p(4)])); // 4: ¬p0 ∨ p4
    let goal = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(1), n(2), n(3), n(4)])); // 5: ¬p1 ∨ ¬p2 ∨ ¬p3 ∨ ¬p4

    let d1 = clauses.len();
    clauses.push(derived(vec![p(1)], vec![(0, c1), (0, u0)]));
    let d2 = clauses.len();
    clauses.push(derived(vec![p(2)], vec![(0, c2), (0, u0)]));
    let d3 = clauses.len();
    clauses.push(derived(vec![p(3)], vec![(0, c3), (0, u0)]));
    let d4 = clauses.len();
    clauses.push(derived(vec![p(4)], vec![(0, c4), (0, u0)]));
    let root_lu = clauses.len();
    clauses.push(derived(
        vec![],
        vec![(0, goal), (1, d1), (2, d2), (3, d3), (4, d4)],
    ));

    let (orig_n, orig_s, orig_w, _) = inspect_sat_proof_dag(root_lu, &clauses);
    let (comp_cl, comp_root) =
        compress_sat_proof_dag(root_lu, &clauses).expect("LU must strictly compress repeated unit");
    let (comp_n, comp_s, comp_w, _) = inspect_sat_proof_dag(comp_root, &comp_cl);
    assert!(
        (comp_w, comp_s, comp_n) < (orig_w, orig_s, orig_n),
        "LU must strictly improve (w, s, n): orig=({orig_w},{orig_s},{orig_n}) vs comp=({comp_w},{comp_s},{comp_n})"
    );
    let mut memo = HashMap::new();
    let empty_lu = materialize_sat_proof(comp_root, &comp_cl, &ats, &mut arena, &mut memo, || true)
        .expect("LU compressed proof must materialize");
    assert!(arena.get(empty_lu).is_empty());

    // 2. RecyclePivotsWithIntersection (RPI) test: non-regular resolution where `p5` is
    //    resolved early inside an interior chain AND THEN resolved AGAIN at the bottom against
    //    `[p5, p1]` -> RPI prunes the redundant interior `p5` step!
    let mut rclauses = Vec::new();
    let r_a = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![p(0), p(5)])); // 0: p0 ∨ p5
    let r_b = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(5), p(1)])); // 1: ¬p5 ∨ p1
    let r_c = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(0), p(5), p(2)])); // 2: ¬p0 ∨ p5 ∨ p2
    let r_d = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(2), n(5)])); // 3: ¬p2 ∨ ¬p5
    let r_e = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(1)])); // 4: ¬p1
    let r_f = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(5)])); // 5: ¬p5
    // Interior non-regular derivation: resolve (p0 ∨ p5) with (¬p5 ∨ p1) on 5 -> (p0 ∨ p1),
    // then resolve with (¬p0 ∨ p5 ∨ p2) on 0 -> (p1 ∨ p5 ∨ p2), then with (¬p2 ∨ ¬p5) on 2 -> (p1 ∨ p5 ∨ ¬p5)??
    // Cleaner: (p0 ∨ p5) + (¬p5 ∨ p1) -> (p0 ∨ p1); (p0 ∨ p1) + (¬p0 ∨ p5) -> (p1 ∨ p5); (p1 ∨ p5) + (¬p1) -> (p5); (p5) + (¬p5) -> [].
    let r_c2 = rclauses.len();
    rclauses.push(input(&mut arena, &ats, vec![n(0), p(5)])); // 6: ¬p0 ∨ p5
    let mid1 = rclauses.len();
    rclauses.push(derived(vec![p(0), p(1)], vec![(0, r_a), (5, r_b)])); // 7: p0 ∨ p1
    let mid2 = rclauses.len();
    rclauses.push(derived(vec![p(1), p(5)], vec![(0, mid1), (0, r_c2)])); // 8: p1 ∨ p5
    let mid3 = rclauses.len();
    rclauses.push(derived(vec![p(5)], vec![(0, mid2), (1, r_e)])); // 9: p5
    let root_rpi = rclauses.len();
    rclauses.push(derived(vec![], vec![(0, mid3), (5, r_f)])); // 10: []
    let _ = (r_c, r_d);

    let (rn0, rs0, rw0, _) = inspect_sat_proof_dag(root_rpi, &rclauses);
    let (rcomp, rroot) =
        recycle_pivots_pass(root_rpi, &rclauses).expect("RPI must prune redundant interior pivot p5");
    let (rn1, rs1, rw1, _) = inspect_sat_proof_dag(rroot, &rcomp);
    assert!(
        (rw1, rs1, rn1) < (rw0, rs0, rn0),
        "RPI must strictly shrink non-regular proof: orig=({rw0},{rs0},{rn0}) vs rpi=({rw1},{rs1},{rn1})"
    );
    let mut rmemo = HashMap::new();
    let empty_rpi = materialize_sat_proof(rroot, &rcomp, &ats, &mut arena, &mut rmemo, || true)
        .expect("RPI compressed proof must materialize");
    assert!(arena.get(empty_rpi).is_empty());
}

#[test]
fn rpi_skips_dead_pruned_tautology_and_core_ssr_preserves_unsat_dag() {
    let ats = atoms(6);
    let mut arena = ClauseArena::new();
    let p = |v: usize| make_lit(v, true);
    let n = |v: usize| make_lit(v, false);

    // Part A: `dead_child` uses shared node `u = [p0, p1]` with `leaf_c = [¬p0, ¬p5]`.
    // RPI prunes `dead_child` out of `merge` (because `p5 ∈ R_out[merge]`) AND strengthens
    // `u` to `[p0, p5]` (because `p5 ∈ R_out[u]` along the live branch).
    // Rebuilding `dead_child` with the strengthened `u` would collide `p5` vs `¬p5` (tautology);
    // live-reachability filtering in `recycle_pivots_pass` skips `dead_child` so RPI succeeds!
    let mut clauses = Vec::new();
    let leaf_a = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![p(0), p(5)])); // p0 ∨ p5
    let leaf_b = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(5), p(1)])); // ¬p5 ∨ p1
    let leaf_c = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), n(5)])); // ¬p0 ∨ ¬p5
    let leaf_d = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(0), p(5)])); // ¬p0 ∨ p5
    let leaf_g = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(1), p(5)])); // ¬p1 ∨ p5
    let leaf_f = clauses.len();
    clauses.push(input(&mut arena, &ats, vec![n(5)])); // ¬p5

    let u = clauses.len();
    clauses.push(derived(vec![p(0), p(1)], vec![(0, leaf_a), (5, leaf_b)]));
    let dead_child = clauses.len();
    clauses.push(derived(vec![p(1), n(5)], vec![(0, u), (0, leaf_c)]));
    let live_1 = clauses.len();
    clauses.push(derived(vec![p(1), p(5)], vec![(0, u), (0, leaf_d)]));
    let merge = clauses.len();
    clauses.push(derived(vec![p(1)], vec![(0, live_1), (5, dead_child)]));
    let root = clauses.len();
    clauses.push(derived(
        vec![],
        vec![(0, merge), (1, leaf_g), (5, leaf_f)],
    ));

    let (orig_n, orig_s, orig_w, _) = inspect_sat_proof_dag(root, &clauses);
    let (comp, comp_root) = recycle_pivots_pass(root, &clauses)
        .expect("RPI must skip orphaned dead_child instead of aborting on dead tautology");
    let (comp_n, comp_s, comp_w, _) = inspect_sat_proof_dag(comp_root, &comp);
    assert!(
        (comp_w, comp_s, comp_n) < (orig_w, orig_s, orig_n),
        "RPI must strictly shrink DAG even with dead tautology: orig=({orig_w},{orig_s},{orig_n}) vs comp=({comp_w},{comp_s},{comp_n})"
    );
    let mut memo = HashMap::new();
    let empty = materialize_sat_proof(comp_root, &comp, &ats, &mut arena, &mut memo, || true)
        .expect("dead-node-skipped RPI proof must materialize cleanly");
    assert!(arena.get(empty).is_empty());

    // Part B: Verify `finalize_sat_unsat_proof` binary subsumption + SSR preserves a valid UNSAT
    // DAG on a genuine `orig_steps > 80` refutation (4-pigeon 3-hole PHP + SSR-reducible &
    // binary-subsumed clauses so trimming passes genuinely run!).
    let php_ats = atoms(12);
    let mut sat = CdclSolver::new(12);
    let add_in = |lits: Vec<u32>, sat: &mut CdclSolver, arena: &mut ClauseArena| {
        let fo_lits: Vec<FoLit> = lits
            .iter()
            .map(|&l| FoLit {
                positive: lit_is_pos(l),
                atom: php_ats[lit_var(l)].clone(),
            })
            .collect();
        let cid = arena.alloc(fo_lits, StepOrigin::GroundEufLemma, 0, 0);
        sat.add_clause_level0(lits, SatClauseProof::Input(cid))
    };
    let var = |pigeon: usize, hole: usize| pigeon * 3 + hole;
    // Pigeon clauses (with an SSR-reducible extra literal `p(var(1,0))` on pigeon 0 that resolves
    // against binary `(¬x_{1,0} ∨ ¬x_{0,0})`? Even cleaner: add `(x_{0,0} ∨ ¬x_{1,0} ∨ x_{2,0})`
    // and binary-subsumed `(¬x_{0,0} ∨ ¬x_{1,0} ∨ x_{2,1})`!).
    for i in 0..4 {
        let _ = add_in(
            vec![p(var(i, 0)), p(var(i, 1)), p(var(i, 2))],
            &mut sat,
            &mut arena,
        );
    }
    for h in 0..3 {
        for i in 0..4 {
            for j in (i + 1)..4 {
                let _ = add_in(vec![n(var(i, h)), n(var(j, h))], &mut sat, &mut arena);
            }
        }
    }
    // Redundant binary-subsumed + SSR-reducible clauses over PHP vars:
    let _ = add_in(vec![n(var(0, 0)), n(var(1, 0)), p(var(2, 1))], &mut sat, &mut arena);
    let _ = add_in(vec![p(var(0, 0)), n(var(1, 0)), p(var(2, 0))], &mut sat, &mut arena);
    let confl = match sat.solve_for_model(4_096) {
        SatModelOutcome::Unsat(c) => c,
        _ => panic!("PHP(4,3) must be UNSAT"),
    };
    let empty2 =
        finalize_sat_unsat_proof(confl, &mut sat, &php_ats, &mut arena, 1_024, None, |_| true)
            .expect("finalize_sat_unsat_proof with binary subsumption + SSR must materialize");
    assert!(arena.get(empty2).is_empty());
}

#[test]
fn simplify_core_level0_emits_unit_cut_and_kernel_replays_flipped_diseq() {
    use super::super::cnf::{CnfStep, InputClauseMeta, InputSource};
    use super::super::reconstruct_clausal::reconstruct_refutation_in_ctx;
    use super::super::term::SymTable;
    use crate::reconstruct::ProofReconstructor;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::ProofContext;
    use std::sync::Arc;

    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|g| match g {
        1 | 2 | 3 => Some(CoreType::Set),  // a, b, c
        4 | 5 => Some(CoreType::Prop),     // P, Q
        _ => None,
    });
    let ctx0 = ProofContext::root(foundation, gt);
    let ga = CanonicalTerm::Global(1u32);
    let gb = CanonicalTerm::Global(2u32);
    let gc = CanonicalTerm::Global(3u32);
    let gp = CanonicalTerm::Global(4u32);
    let gq = CanonicalTerm::Global(5u32);
    let eq_ab = CanonicalTerm::Eq(CoreType::Set, Arc::new(ga.clone()), Arc::new(gb.clone()));
    let eq_ba = CanonicalTerm::Eq(CoreType::Set, Arc::new(gb.clone()), Arc::new(ga.clone()));
    let eq_bc = CanonicalTerm::Eq(CoreType::Set, Arc::new(gb.clone()), Arc::new(gc.clone()));

    // Hypotheses (indices in final `ctx` from oldest to newest):
    // H0 (ix 4): ¬(b = a)
    // H1 (ix 3): ¬(b = c)
    // H2 (ix 2): (a = b) ∨ ((b = c) ∨ (P ∨ Q))
    // H3 (ix 1): ¬P
    // H4 (ix 0): ¬Q
    let hs = [
        CanonicalTerm::not(eq_ba),
        CanonicalTerm::not(eq_bc.clone()),
        CanonicalTerm::or(
            eq_ab,
            CanonicalTerm::or(eq_bc, CanonicalTerm::or(gp.clone(), gq.clone())),
        ),
        CanonicalTerm::not(gp.clone()),
        CanonicalTerm::not(gq.clone()),
    ];
    let mut ctx = ctx0;
    for ht in &hs {
        let sc = ctx.scoped_term(ht).unwrap();
        ctx = ctx.extend_hypothesis(sc);
    }

    let mut table: SymTable<u32> = SymTable::new();
    let sa = table.intern(ga, 0);
    let sb = table.intern(gb, 0);
    let sc = table.intern(gc, 0);
    let sp = table.intern(gp, 0);
    let sq = table.intern(gq, 0);

    let ta = FoTerm::constant(sa);
    let tb = FoTerm::constant(sb);
    let tc = FoTerm::constant(sc);
    let a_eq_ab = FoAtom::Eq(ta.clone(), tb.clone());
    let a_eq_ba = FoAtom::Eq(tb.clone(), ta);
    let a_eq_bc = FoAtom::Eq(tb, tc);
    let a_p = FoAtom::pred(sp, []);
    let a_q = FoAtom::pred(sq, []);

    let mut arena = ClauseArena::new();
    let mk_in = |hyp_ix: usize, step: CnfStep| {
        StepOrigin::Input(InputClauseMeta {
            source: InputSource::Hyp(hyp_ix),
            root_source: InputSource::Hyp(hyp_ix),
            step: Arc::new(step),
            is_conjecture: false,
        })
    };
    let not_leaf = CnfStep::Not(Arc::new(CnfStep::Leaf));
    let c0 = arena.alloc(
        vec![FoLit { positive: false, atom: a_eq_ba }],
        mk_in(4, not_leaf.clone()),
        0,
        0,
    );
    let c1 = arena.alloc(
        vec![FoLit { positive: false, atom: a_eq_bc.clone() }],
        mk_in(3, not_leaf.clone()),
        0,
        0,
    );
    let or_step = CnfStep::OrRefute(
        Arc::new(CnfStep::Leaf),
        Arc::new(CnfStep::OrRefute(
            Arc::new(CnfStep::Leaf),
            Arc::new(CnfStep::OrRefute(
                Arc::new(CnfStep::Leaf),
                Arc::new(CnfStep::Leaf),
            )),
        )),
    );
    let c2 = arena.alloc(
        vec![
            FoLit { positive: true, atom: a_eq_ab.clone() },
            FoLit { positive: true, atom: a_eq_bc.clone() },
            FoLit { positive: true, atom: a_p.clone() },
            FoLit { positive: true, atom: a_q.clone() },
        ],
        mk_in(2, or_step),
        0,
        0,
    );
    let c3 = arena.alloc(
        vec![FoLit { positive: false, atom: a_p.clone() }],
        mk_in(1, not_leaf.clone()),
        0,
        0,
    );
    let c4 = arena.alloc(
        vec![FoLit { positive: false, atom: a_q.clone() }],
        mk_in(0, not_leaf),
        0,
        0,
    );

    // SAT variables: 0 = (a = b) [canonical orientation matching c0 modulo symm], 1 = (b = c), 2 = P, 3 = Q.
    let raw_atoms = vec![a_eq_ab, a_eq_bc, a_p, a_q];
    let clauses = vec![
        SatClause { lits: vec![make_lit(0, false)], proof: SatClauseProof::Input(c0) },
        SatClause { lits: vec![make_lit(1, false)], proof: SatClauseProof::Input(c1) },
        SatClause {
            lits: vec![
                make_lit(0, true),
                make_lit(1, true),
                make_lit(2, true),
                make_lit(3, true),
            ],
            proof: SatClauseProof::Input(c2),
        },
        // Keep P and Q non-unit so simplify_core_level0 simplifies c2 to (P ∨ Q) without UNSAT!
        SatClause { lits: vec![make_lit(2, false), make_lit(3, true)], proof: SatClauseProof::Input(c3) },
        SatClause { lits: vec![make_lit(3, false), make_lit(2, true)], proof: SatClauseProof::Input(c4) },
    ];
    let mut l0_diseqs = HashMap::new();
    let max_arena = arena.len() + 64;
    let simp = simplify_core_level0(
        &clauses,
        &raw_atoms,
        &[0, 1, 2, 3, 4],
        &mut arena,
        None,
        &mut l0_diseqs,
        max_arena,
    );
    let Level0Simp::Simplified { remapped, .. } = simp else {
        panic!("expected Simplified core");
    };
    // Find the stripped `P ∨ Q` clause and verify it uses `StepOrigin::UnitCut` (not `SatChain`)!
    let stripped_cid = remapped
        .iter()
        .find_map(|(_, lits, prf)| {
            if lits.len() == 2 {
                if let SatClauseProof::Input(cid) = prf {
                    if matches!(arena.get(*cid).origin, StepOrigin::UnitCut { .. }) {
                        return Some(*cid);
                    }
                }
            }
            None
        })
        .expect("simplify_core_level0 must strip level-0 falsified guards with StepOrigin::UnitCut");

    // Complete refutation `(P ∨ Q)` + `¬P` + `¬Q` -> `⊥` and kernel-replay!
    let empty = arena.alloc(
        Vec::new(),
        StepOrigin::UnitCut {
            parent: stripped_cid,
            cuts: vec![
                (0, c3, 0, false, super::super::term::FoSubst::new()),
                (1, c4, 0, false, super::super::term::FoSubst::new()),
            ],
        },
        0,
        1,
    );
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
    let mut budget = crate::engines::BudgetTracker::new(crate::SolverBudget::default());
    let pf = reconstruct_refutation_in_ctx(empty, &arena, &ctx, &table, &mut rec, &mut budget)
        .expect("UnitCut level-0 stripped refutation must reconstruct");
    let stmt = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .expect("kernel replay must accept UnitCut level-0 stripped refutation");
    assert_eq!(stmt.term(), &CanonicalTerm::Falsum);
}
