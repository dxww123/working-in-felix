use super::*;
use felix_solver::{
    guidance::{ProblemFeatures, Strategy},
    SolverBudget,
};

// Two neurons per hidden layer. Constructed weights, no trained model or
// dependency on an adjacent checkout. Equality and forall flip the hidden state.
const MINI: &str = include_str!("../tests/fixtures/mini.json");
const OFFERS: [Strategy; 3] = [
    Strategy {
        name: "direct",
        cap: 4095,
    },
    Strategy {
        name: "prop_inst",
        cap: 2048,
    },
    Strategy {
        name: "superposition",
        cap: 4095,
    },
];

fn problem() -> ProblemFeatures {
    let mut goal = [0; 32];
    goal[..5].copy_from_slice(&[29, 21, 17, 16, 16]);
    ProblemFeatures {
        version: 1,
        mode: 0,
        binders: 4,
        hypotheses: 12,
        premises: 5,
        goal,
        truncated: false,
    }
}

fn request<'a>(problem: &'a ProblemFeatures, strategies: &'a [Strategy]) -> ScheduleRequest<'a> {
    ScheduleRequest {
        problem,
        premises: &[],
        strategies,
        budget: SolverBudget {
            max_work: 4095,
            max_clauses: 2048,
            max_proof_nodes: 8192,
        },
    }
}

#[test]
fn feature_columns_preserve_goal_and_budget_semantics() {
    let mut problem = problem();
    let b = request(&problem, &OFFERS).budget;
    let x = features::context(&problem, b).unwrap();
    assert_eq!(&x[89..], &[1.0; 3]);
    assert_eq!(x[37], 1.);
    assert_eq!(x[46], 1.);
    assert_eq!(x[73], 0.4);
    assert_eq!(x[22], 0.2);
    let c = features::candidate(2, 512, 2048, 4095, &x);
    assert_eq!(&c[..6], &[0., 0., 1., 0., 0., 0.]);
    assert_eq!(c[8], 1.);
    assert_eq!(c[10], 0.25);
    problem.goal[..3].copy_from_slice(&[30, 31, 29]);
    let x = features::context(&problem, b).unwrap();
    assert_eq!(x[12], 2. / 32.);
}

#[test]
fn factorized_model_aligns_subsets_and_reuses_the_problem_tower() {
    let model = Model::decode(MINI.as_bytes(), None).unwrap();
    let problem = problem();
    let req = request(&problem, &OFFERS);
    let predictions = model.scheduler.network.predict(&req).unwrap();
    assert!((predictions[0].full.probability - 0.9820131).abs() < 1e-5);
    assert!((predictions[1].full.cost - 19.0807).abs() < 0.002);
    let plan = model.scheduler.schedule(&req).unwrap();
    assert_eq!(plan[0].work, 4095);
    assert_eq!(plan[1].work, 0);
    assert_eq!(plan[2].work, 4095);
    let subset = [OFFERS[2], OFFERS[1]];
    let reordered = model
        .scheduler
        .schedule(&request(&problem, &subset))
        .unwrap();
    assert!(reordered[0].score > reordered[1].score);
    assert_eq!(reordered[1].work, 0);
    let mut changed = problem;
    changed.goal[0] = 30;
    let plan = model
        .scheduler
        .schedule(&request(&changed, &OFFERS))
        .unwrap();
    assert_eq!(plan[2].work, 0);
    assert_eq!(model.counts(), (3, 0));
}

#[test]
fn bad_requests_abstain_instead_of_proposing_work() {
    let model = Model::decode(MINI.as_bytes(), None).unwrap();
    let mut p = problem();
    let bad = Strategy {
        name: "unknown",
        cap: 1,
    };
    for offers in [
        &[][..],
        &[bad],
        &[OFFERS[0]; 2],
        &[Strategy {
            cap: 4096,
            ..OFFERS[0]
        }],
        &[Strategy {
            cap: 0,
            ..OFFERS[0]
        }],
    ] {
        assert!(model.scheduler.schedule(&request(&p, offers)).is_none());
    }
    p.version = 2;
    assert!(model.scheduler.schedule(&request(&p, &OFFERS)).is_none());
    p.version = 1;
    p.goal[1] = 32;
    assert!(model.scheduler.schedule(&request(&p, &OFFERS)).is_none());
    assert_eq!(model.counts(), (0, 7));
}

#[test]
fn reject_incompatible_or_damaged_bundles_before_inference() {
    for (from, to, reason) in [
        (TRAINING_RELEASE, "other", "incompatible training release"),
        ("root_tok_16", "root_tok_17", "feature columns"),
        ("\"features\":1", "\"features\":1.1", "integer for features"),
        ("\"direct\"", "\"bogus\"", "strategy vocabulary"),
        (
            "\"weights_sha256\":\"",
            "\"weights_sha256\":\"0",
            "SHA-256 mismatch",
        ),
        (
            "\"mode\":\"adaptive_budget\"",
            "\"mode\":\"typo\"",
            "unknown model policy",
        ),
        ("\"smearing\":1.0", "\"smearing\":1e400", "non-finite"),
        (
            "\"smearing\":1.0",
            "\"smearing\":0,\"smearing\":1",
            "duplicate key",
        ),
        ("\"eps\":1e-05", "\"eps\":0.001", "SHA-256 mismatch"),
    ] {
        let corrupt = MINI.replacen(from, to, 1);
        assert_ne!(corrupt, MINI);
        let error = Model::decode(corrupt.as_bytes(), None).unwrap_err();
        assert!(error.contains(reason), "{from}: {error}");
    }
    assert!(json::parse(&"[".repeat(256)).is_err());
    assert!(Model::decode(&vec![0; MAX_BYTES as usize + 1], None).is_err());
}

#[test]
fn validate_shapes_and_scales_even_with_a_matching_checksum() {
    for (from, to, reason) in [
        ("\"x_std\":[1,", "\"x_std\":[0,", "nonpositive input scale"),
        ("\"cand_mean\":[0,", "\"cand_mean\":[", "parameters, found"),
        (
            "\"eps\":1e-05",
            "\"eps\":-1.0",
            "nonpositive LayerNorm epsilon",
        ),
        ("\"bias\":[0,0]", "\"bias\":[0]", "parameters, found"),
        ("\"bias\":[0,0]", "\"bias\":[1e100,0]", "outside f32 range"),
    ] {
        let corrupt = MINI.replacen(from, to, 1);
        assert_ne!(corrupt, MINI);
        let v = json::parse(&corrupt).unwrap();
        let digest = v.get("weights").unwrap().digest().unwrap();
        let corrected = corrupt.replace(v.text("weights_sha256").unwrap(), &digest);
        let error = Model::decode(corrected.as_bytes(), None).unwrap_err();
        assert!(error.contains(reason), "{from}: {error}");
    }
}

#[test]
fn configuration_is_bound_to_identity_and_shared_counters() {
    let load = |mode| Model::decode(MINI.as_bytes(), mode).unwrap();
    let default = load(None);
    let timed = load(Some(Mode::WallTimeSmith));
    assert_eq!(default, load(Some(Mode::AdaptiveBudget)));
    assert_ne!(
        default.guidance().policy_bytes(),
        timed.guidance().policy_bytes()
    );
    let copy = timed.clone();
    copy.scheduler
        .schedule(&request(&problem(), &OFFERS))
        .unwrap();
    assert_eq!(timed.counts(), (1, 0));
    assert_eq!(default.counts(), (0, 0));
}

#[test]
fn adaptive_promotes_only_a_probe_that_will_run_at_its_short_cap() {
    let fixture = json::parse(MINI).unwrap();
    let mut policy = Policy::load(fixture.get("policy").unwrap(), None).unwrap();
    let row = |name, probability, cost, small_cost| Prediction {
        name,
        full: Estimate {
            probability,
            cost,
            cap: 4095,
        },
        small: Estimate {
            probability,
            cost: small_cost,
            cap: 512,
        },
    };
    let mut rows = [
        row("direct", 0.95, 150., 150.),
        row("superposition", 0.951, 10., 10.),
        row("ho_reduce", 0.95, 600., 30.),
    ];
    let plan = policy.plan(&rows[..2]).unwrap();
    assert!(plan[0].score > plan[1].score);
    assert_eq!(plan[1].work, 4095);
    let plan = policy.plan(&rows).unwrap();
    assert!(plan[2].score > plan[0].score);
    assert_eq!((plan[1].work, plan[2].work), (4095, 512));
    policy.keep_backup = false;
    let plan = policy.plan(&rows).unwrap();
    assert!(plan[1].score > plan[0].score);
    assert_eq!((plan[1].work, plan[2].work), (512, 4095));

    // A full offer of 512 cannot save any budget. Let the next probe win.
    rows[0].full.probability = 0.999;
    rows[1].full.cap = 512;
    let plan = policy.plan(&rows).unwrap();
    assert!(plan[2].score > plan[0].score);
    assert_eq!(plan[2].work, 512);
    rows[1].small.cap = 513;
    assert!(policy.plan(&rows).is_none());

    // Equal probe savings follow the original offer order.
    rows[1].full.cap = 4095;
    rows[1].small = rows[2].small;
    let plan = policy.plan(&rows).unwrap();
    assert_eq!((plan[1].work, plan[2].work), (512, 4095));
    rows.swap(1, 2);
    let plan = policy.plan(&rows).unwrap();
    assert_eq!((plan[1].work, plan[2].work), (512, 4095));
}

#[test]
fn smith_uses_time_and_caps_a_fast_probe_but_protects_the_backup() {
    let prediction = |name, probability, cost| Prediction {
        name,
        full: Estimate {
            probability,
            cost,
            cap: 2048,
        },
        small: Estimate {
            probability,
            cost: 12.,
            cap: 512,
        },
    };
    let model = Model::decode(MINI.as_bytes(), Some(Mode::WallTimeSmith)).unwrap();
    let policy = &model.scheduler.policy;
    let mut rows = [
        prediction("superposition", 0.95, 80.),
        prediction("direct", 0.90, 80.),
        prediction("prop_inst", 0.8, 1000.),
        prediction("congruence", 0.03, 1.),
    ];
    let plan = policy.plan(&rows).unwrap();
    assert!(plan[1].score > plan[0].score);
    assert_eq!(plan[2].work, 512);
    assert_eq!(plan[3].work, 0);
    rows[2].full.probability = 0.99;
    rows[2].small.probability = 0.99;
    let plan = policy.plan(&rows).unwrap();
    assert_eq!(plan[2].work, 2048);
    assert!(plan[1].score > plan[2].score);
}

#[test]
fn goal_ast_and_term_depths_reconstruct_preorder_structure() {
    // Eq(App(Global, Bound), Bound) -> tags [29, 21, 17, 16, 16]
    let p = problem();
    let (ast, depths, len) = features::goal_ast(&p.goal).unwrap();
    assert_eq!(len, 5);
    assert_eq!(&depths[..6], &[0, 1, 2, 2, 1, 0]);
    assert_eq!(ast[0], 2.0 / 16.0); // max_depth = 2
    assert_eq!(ast[2], 0.0); // complete tree -> open_frontier = 0
    assert_eq!(ast[3], 3.0 / 5.0); // 3 leaves (Global, Bound, Bound)
    assert_eq!(ast[5], 2.0 / 5.0); // 2 binary (Eq, App)
    assert_eq!(ast[10], 0.0); // first_eq_depth = 0
    assert_eq!(ast[18], 1.0 / 32.0); // pos_first_app = 1
    assert_eq!(ast[35], 1.0 / 4.0); // bg_eq_app = 1
    assert_eq!(ast[38], 1.0 / 8.0); // bg_app_global = 1
    assert_eq!(ast[39], 1.0 / 8.0); // bg_app_bound = 1
    assert_eq!(ast[41], 1.0 / 4.0); // bg_eq_bound = 1

    let (d2, l2) = features::term_ast_depths(&p.goal).unwrap();
    assert_eq!((d2, l2), (depths, len));

    // Reject malformed tags or non-zero after padding
    let mut bad = p.goal;
    bad[6] = 16;
    assert!(features::goal_ast(&bad).is_none());
    assert!(features::term_ast_depths(&bad).is_none());
    bad[6] = 0;
    bad[1] = 15;
    assert!(features::goal_ast(&bad).is_none());
}

#[test]
fn goal_seq_cnn_and_premise_scorer_load_infer_and_gate() {
    use felix_solver::guidance::PremiseFeatures;

    // Build a tiny deterministic GoalSeqCNN + PremiseDualSeqCNN bundle in memory
    let zeros = |n: usize| vec!["0"; n].join(",");
    let ones = |n: usize| vec!["1"; n].join(",");
    let mat = |r: usize, c: usize, val: &str| {
        let row = format!("[{}]", vec![val; c].join(","));
        format!("[{}]", vec![row; r].join(","))
    };
    let conv_w = |oc: usize, ic: usize, k: usize, val: &str| {
        let kv = format!("[{}]", vec![val; k].join(","));
        let icv = format!("[{}]", vec![kv; ic].join(","));
        format!("[{}]", vec![icv; oc].join(","))
    };

    // GoalSeqCNN dims: tok_emb[17][2], dep_emb[16][2], pos_emb[32][2] => c_in = 6
    // conv3 out=2, conv5 out=2 => seq_out = 2*(2+2) = 8 => p_fc1 in = 134 + 8 = 142, h1 = 2, h2 = 2
    // PremiseScorer dims: g/p tok_emb[17][2], dep_emb[16][2] => c_in = 4, conv3 out=2
    // g_fc in = 4 + 5 = 9 -> 2; p_fc in = 4 + 3 = 7 -> 2; s_fc1 in = 6 -> 2 -> 1
    // Make p_fc distinguish `foundation` (col index 4 in p_in) so foundation premises score higher!
    let p_fc_w = "[[0,0,0,0,2,0,0],[0,0,0,0,0,0,1]]";
    let s_fc1_w = "[[1,0,0,0,0,0],[0,1,0,0,0,0]]";
    let s_out_w = "[[3,-1]]";

    let weights_json = format!(
        concat!(
            "{{\"x_mean\":[{x_m}],\"x_std\":[{x_s}],\"cand_mean\":[{c_m}],\"cand_std\":[{c_s}],",
            "\"layers\":{{",
            "\"tok_emb\":{tok_e},\"dep_emb\":{dep_e},\"pos_emb\":{pos_e},",
            "\"conv3\":{{\"weight\":{c3w},\"bias\":[0,0]}},",
            "\"conv5\":{{\"weight\":{c5w},\"bias\":[0,0]}},",
            "\"p_fc1\":{{\"weight\":{pfc1},\"bias\":[0,0]}},",
            "\"p_ln1\":{{\"weight\":[1,1],\"bias\":[0,0],\"eps\":1e-05}},",
            "\"p_fc2\":{{\"weight\":[[1,0],[0,1]],\"bias\":[0,0]}},",
            "\"p_ln2\":{{\"weight\":[1,1],\"bias\":[0,0],\"eps\":1e-05}},",
            "\"c_fc1\":{{\"weight\":{cfc1},\"bias\":[0,0]}},",
            "\"c_ln1\":{{\"weight\":[1,1],\"bias\":[0,0],\"eps\":1e-05}},",
            "\"c_out\":{{\"weight\":[[2,-1],[1,1]],\"bias\":[0.5,1.0]}}",
            "}},",
            "\"premise_scorer\":{{",
            "\"kind\":\"dual_seq_cnn\",\"min_premises\":4,\"min_keep\":2,",
            "\"max_keep_ratio\":0.5,\"prob_threshold\":0.5,",
            "\"g_sc_mean\":[0,0,0,0,0],\"g_sc_std\":[1,1,1,1,1],",
            "\"layers\":{{",
            "\"g_tok_emb\":{tok_e},\"g_dep_emb\":{dep_e},",
            "\"g_conv3\":{{\"weight\":{gc3w},\"bias\":[0.1,0.1]}},",
            "\"g_fc\":{{\"weight\":{gfc},\"bias\":[0,0]}},",
            "\"g_ln\":{{\"weight\":[1,1],\"bias\":[0,0],\"eps\":1e-05}},",
            "\"p_tok_emb\":{tok_e},\"p_dep_emb\":{dep_e},",
            "\"p_conv3\":{{\"weight\":{gc3w},\"bias\":[0,0]}},",
            "\"p_fc\":{{\"weight\":{p_fc_w},\"bias\":[0,0]}},",
            "\"p_ln\":{{\"weight\":[1,1],\"bias\":[0,0],\"eps\":1e-05}},",
            "\"s_fc1\":{{\"weight\":{s_fc1_w},\"bias\":[0,0]}},",
            "\"s_out\":{{\"weight\":{s_out_w},\"bias\":[0]}}",
            "}}}}}}"
        ),
        x_m = zeros(134),
        x_s = ones(134),
        c_m = zeros(14),
        c_s = ones(14),
        tok_e = mat(17, 2, "0.25"),
        dep_e = mat(16, 2, "0.1"),
        pos_e = mat(32, 2, "0.05"),
        c3w = conv_w(2, 6, 3, "0.1"),
        c5w = conv_w(2, 6, 5, "0.05"),
        pfc1 = mat(2, 142, "0.01"),
        cfc1 = mat(2, 16, "0.1"),
        gc3w = conv_w(2, 4, 3, "0.1"),
        gfc = mat(2, 9, "0.1"),
        p_fc_w = p_fc_w,
        s_fc1_w = s_fc1_w,
        s_out_w = s_out_w,
    );
    let w_val = json::parse(&weights_json).unwrap();
    let digest = w_val.digest().unwrap();

    // Reuse MINI header template, swap model_type, solver_version, weights, and sha256
    let mini_val = json::parse(MINI).unwrap();
    let _ = mini_val;
    let bundle = format!(
        concat!(
            "{{\"format\":\"felix-advisor-weights/1\",\"model_type\":\"goal_seq_cnn\",",
            "\"model_name\":\"synthetic_seq\",\"param_count\":100,",
            "\"portable_format\":\"felix-portable/1\",",
            "\"versions\":{{\"deployment\":1,\"features\":1,\"strategies\":1}},",
            "\"solver_version\":\"{training_release}\",",
            "\"strategy_vocab\":[\"direct\",\"congruence\",\"prop_inst\",\"superposition\",\"ho_reduce\",\"goal_split\"],",
            "\"feature_schema\":{{\"problem_features\":[\"mode\",\"truncated\",\"log1p_binders\",\"log1p_hypotheses\",\"log1p_premises\",\"log1p_total_ctx\",\"hyp_per_binder\",\"prem_share\",\"has_premises\",\"large_premises\",\"goal_len_norm\",\"unique_tok_ratio\",\"prefix_quant_norm\",\"root_is_connective\",\"has_equality\",\"has_forall\",\"has_exists\",\"has_ho_ctor\",\"has_builtin_or_int\",\"ratio_quantifiers\",\"ratio_propositional\",\"ratio_equality\",\"ratio_ho_terms\",\"ratio_atoms\",\"root_tok_16\",\"root_tok_17\",\"root_tok_18\",\"root_tok_19\",\"root_tok_20\",\"root_tok_21\",\"root_tok_22\",\"root_tok_23\",\"root_tok_24\",\"root_tok_25\",\"root_tok_26\",\"root_tok_27\",\"root_tok_28\",\"root_tok_29\",\"root_tok_30\",\"root_tok_31\",\"second_tok_0\",\"second_tok_16\",\"second_tok_17\",\"second_tok_18\",\"second_tok_19\",\"second_tok_20\",\"second_tok_21\",\"second_tok_22\",\"second_tok_23\",\"second_tok_24\",\"second_tok_25\",\"second_tok_26\",\"second_tok_27\",\"second_tok_28\",\"second_tok_29\",\"second_tok_30\",\"second_tok_31\",\"tok_cnt_16\",\"tok_cnt_17\",\"tok_cnt_18\",\"tok_cnt_19\",\"tok_cnt_20\",\"tok_cnt_21\",\"tok_cnt_22\",\"tok_cnt_23\",\"tok_cnt_24\",\"tok_cnt_25\",\"tok_cnt_26\",\"tok_cnt_27\",\"tok_cnt_28\",\"tok_cnt_29\",\"tok_cnt_30\",\"tok_cnt_31\",\"tok_ratio_16\",\"tok_ratio_17\",\"tok_ratio_18\",\"tok_ratio_19\",\"tok_ratio_20\",\"tok_ratio_21\",\"tok_ratio_22\",\"tok_ratio_23\",\"tok_ratio_24\",\"tok_ratio_25\",\"tok_ratio_26\",\"tok_ratio_27\",\"tok_ratio_28\",\"tok_ratio_29\",\"tok_ratio_30\",\"tok_ratio_31\"],",
            "\"candidate_features\":[\"strat_is_direct\",\"strat_is_congruence\",\"strat_is_prop_inst\",\"strat_is_superposition\",\"strat_is_ho_reduce\",\"strat_is_goal_split\",\"cap_ratio\",\"log_cap_norm\",\"is_small_cap\",\"log_offered_cap_norm\",\"cap_vs_offered\",\"log_max_work_norm\",\"log_max_clauses_norm\",\"log_max_proof_nodes_norm\"]}},",
            "\"smearing\":1.0,",
            "\"policy\":{{\"mode\":\"expected_cost\",\"fail_penalty\":4500.0,\"cost_weight\":1.0,\"p_min_top1\":0.08,\"p_skip\":0.05,\"uncertain_sup_p_hi\":0.92,\"fast_probe_min_p512\":0.95,\"fast_probe_cost_ratio\":0.7,\"keep_best_full_backup\":true}},",
            "\"weights\":{weights_json},\"metadata\":{{}},\"weights_sha256\":\"{digest}\"}}"
        ),
        training_release = TRAINING_RELEASE,
        weights_json = weights_json,
        digest = digest,
    );

    let model = Model::decode(bundle.as_bytes(), None).unwrap();
    let p = problem();
    let plan = model.scheduler.schedule(&request(&p, &OFFERS)).unwrap();
    assert_eq!(plan.len(), OFFERS.len());

    // Premise scorer gating: < min_premises (4) abstains!
    let mut t_short = [0u8; 32];
    t_short[0] = 24;
    let mut t_long = [0u8; 32];
    t_long[..6].copy_from_slice(&[30, 29, 21, 17, 16, 16]);
    let cands_small = [
        PremiseFeatures { version: 1, foundation: true, term: t_short, truncated: false },
        PremiseFeatures { version: 1, foundation: false, term: t_long, truncated: false },
    ];
    assert!(model
        .scheduler
        .premises(&PremiseRequest { problem: &p, candidates: &cands_small })
        .is_none());

    // >= min_premises (4) returns Ranking with keep = 2 and foundation premises ranked above non-foundation!
    let cands_large = [
        PremiseFeatures { version: 1, foundation: false, term: t_long, truncated: false },
        PremiseFeatures { version: 1, foundation: true, term: t_short, truncated: false },
        PremiseFeatures { version: 1, foundation: false, term: t_long, truncated: false },
        PremiseFeatures { version: 1, foundation: true, term: t_short, truncated: false },
    ];
    let ranking = model
        .scheduler
        .premises(&PremiseRequest { problem: &p, candidates: &cands_large })
        .unwrap();
    assert_eq!(ranking.scores.len(), 4);
    assert_eq!(ranking.keep, 2);
    assert!(ranking.scores[1] > ranking.scores[0]);
    assert!(ranking.scores[3] > ranking.scores[2]);

    // Bad candidate version abstains cleanly
    let mut bad_cands = cands_large;
    bad_cands[0].version = 2;
    assert!(model
        .scheduler
        .premises(&PremiseRequest { problem: &p, candidates: &bad_cands })
        .is_none());
}

#[test]
fn policy_abstains_cleanly_when_no_pass_reaches_min_top() {
    let fixture = json::parse(MINI).unwrap();
    let policy = Policy::load(fixture.get("policy").unwrap(), Some(Mode::ExpectedCost)).unwrap();
    let low = [
        Prediction {
            name: "direct",
            full: Estimate { probability: 0.02, cost: 20., cap: 4095 },
            small: Estimate { probability: 0.02, cost: 20., cap: 512 },
        },
        Prediction {
            name: "superposition",
            full: Estimate { probability: 0.05, cost: 800., cap: 4095 },
            small: Estimate { probability: 0.03, cost: 400., cap: 512 },
        },
    ];
    assert!(policy.plan(&low).is_none());
}
