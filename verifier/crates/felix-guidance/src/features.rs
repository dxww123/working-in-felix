//! Version 1 model features. The model columns have a fixed meaning,
//! but the online offer order and the enabled subset are dynamic.
use crate::json::Value;
use felix_solver::{
    guidance::{PremiseFeatures, ProblemFeatures, FEATURE_VERSION},
    SolverBudget,
};

pub const STRATEGIES: [&str; 6] = [
    "direct",
    "congruence",
    "prop_inst",
    "superposition",
    "ho_reduce",
    "goal_split",
];
pub const PROBE: usize = 512;
pub const PROBLEM: usize = 89;
pub const CANDIDATE: usize = 14;
pub const CONTEXT: usize = PROBLEM + 3;
pub const AST_FEATURES: usize = 42;
pub const GOAL_SEQ_CONTEXT: usize = CONTEXT + AST_FEATURES;
pub const PREM_SUMMARY: usize = 44;
pub const FULL_PREM_CONTEXT: usize = GOAL_SEQ_CONTEXT + PREM_SUMMARY;
pub const TERM_WIDTH: usize = 32;

pub fn validate_schema(root: &Value) -> Result<(), String> {
    // sha256(json.dumps(feature_schema, sort_keys=True, separators=(",",":")))
    // binds the order and spelling of all 89 + 14 columns, not just their count.
    let vocab = root.get("strategy_vocab")?.array()?;
    if vocab.len() != STRATEGIES.len()
        || !vocab
            .iter()
            .zip(STRATEGIES)
            .all(|(v, name)| matches!(v,Value::String(s) if s==name))
        || root.get("feature_schema")?.digest()?
            != "da6e1a3f9f253e2e5cb173c71b020b943c174858d392f3ffb9f2dc335d6075d2"
    {
        return Err("incompatible strategy vocabulary or feature columns".into());
    }
    Ok(())
}

fn log(value: usize, scale: usize) -> f32 {
    ((value as f64).ln_1p() / (scale as f64).ln_1p()) as f32
}

pub fn context(p: &ProblemFeatures, b: SolverBudget) -> Option<[f32; CONTEXT]> {
    if p.version != FEATURE_VERSION || p.mode > 1 || b.max_work == 0 {
        return None;
    }
    let mut counts = [0u8; 16];
    for &t in &p.goal {
        match t {
            0 => (),
            16..=31 => counts[usize::from(t - 16)] += 1,
            _ => return None,
        }
    }
    let len = counts.iter().sum::<u8>();
    let denom = f32::from(len.max(1));
    let binders = f64::from(p.binders);
    let hyps = f64::from(p.hypotheses);
    let prems = f64::from(p.premises);
    let mut x = [0.; CONTEXT];
    x[..24].copy_from_slice(&[
        f32::from(p.mode),
        f32::from(p.truncated),
        binders.ln_1p() as f32,
        hyps.ln_1p() as f32,
        prems.ln_1p() as f32,
        (binders + hyps + prems).ln_1p() as f32,
        (hyps / (1. + binders)).ln_1p() as f32,
        (prems / (1. + hyps + prems)) as f32,
        f32::from(p.premises > 0),
        f32::from(p.premises > 1024),
        f32::from(len) / 32.,
        counts.iter().filter(|&&c| c > 0).count() as f32 / 16.,
        p.goal.iter().take_while(|&&t| t == 30 || t == 31).count() as f32 / 32.,
        f32::from(matches!(p.goal[0], 25..=28)),
        f32::from(counts[13] > 0),
        f32::from(counts[14] > 0),
        f32::from(counts[15] > 0),
        f32::from(counts[3] + counts[6] > 0),
        f32::from(counts[2] + counts[4] > 0),
        f32::from(counts[14] + counts[15]) / denom,
        f32::from(counts[7..13].iter().sum::<u8>()) / denom,
        f32::from(counts[13]) / denom,
        f32::from(counts[3] + counts[5] + counts[6]) / denom,
        f32::from(counts[0] + counts[1] + counts[2] + counts[4]) / denom,
    ]);
    if p.goal[0] != 0 {
        x[24 + usize::from(p.goal[0] - 16)] = 1.;
    }
    x[if p.goal[1] == 0 {
        40
    } else {
        41 + usize::from(p.goal[1] - 16)
    }] = 1.;
    for (i, count) in counts.into_iter().enumerate() {
        x[57 + i] = f32::from(count) / 32.;
        x[73 + i] = f32::from(count) / denom;
    }
    x[PROBLEM..].copy_from_slice(&[
        log(b.max_work, 4095),
        log(b.max_clauses, 2048),
        log(b.max_proof_nodes, 8192),
    ]);
    Some(x)
}

pub fn candidate(
    index: usize,
    cap: usize,
    offered: usize,
    max_work: usize,
    context: &[f32; CONTEXT],
) -> [f32; CANDIDATE] {
    let mut x = [0.; CANDIDATE];
    x[index] = 1.;
    x[6..11].copy_from_slice(&[
        (cap as f64 / max_work as f64) as f32,
        log(cap, 4095),
        f32::from(cap <= PROBE),
        log(offered, 4095),
        (cap as f64 / offered as f64) as f32,
    ]);
    x[11..].copy_from_slice(&context[PROBLEM..]);
    x
}

fn tag_arity(tag: u8) -> u8 {
    match tag {
        21 | 26 | 27 | 28 | 29 => 2,
        22 | 25 | 30 | 31 => 1,
        _ => 0,
    }
}

/// Exact preorder AST depths (`0..=15`) and token count for any 32-token term prefix.
/// Returns `None` if any tag is outside `{0} U 16..=31` or non-zero appears after padding.
pub fn term_ast_depths(term: &[u8; TERM_WIDTH]) -> Option<([u8; TERM_WIDTH], usize)> {
    let mut depths = [0u8; TERM_WIDTH];
    let mut stack = [0u8; TERM_WIDTH + 3];
    let mut sp = 1usize;
    let mut len = 0usize;
    let mut ended = false;
    for (pos, &tag) in term.iter().enumerate() {
        if tag == 0 {
            ended = true;
            continue;
        }
        if ended || !(16..=31).contains(&tag) {
            return None;
        }
        len += 1;
        let d = if sp > 0 {
            sp -= 1;
            stack[sp]
        } else {
            0
        };
        depths[pos] = d.min(15);
        let d1 = d.saturating_add(1);
        match tag_arity(tag) {
            1 => {
                stack[sp] = d1;
                sp += 1;
            }
            2 => {
                stack[sp] = d1;
                stack[sp + 1] = d1;
                sp += 2;
            }
            _ => (),
        }
    }
    Some((depths, len))
}

/// Exact 42-dim reconstructed Goal AST summary + per-position AST depths + token length.
/// The feature order is part of the v1 goal encoding.
pub fn goal_ast(goal: &[u8; TERM_WIDTH]) -> Option<([f32; AST_FEATURES], [u8; TERM_WIDTH], usize)> {
    let mut depths = [0u8; TERM_WIDTH];
    // Preorder stack entries: (depth, is_right_child, parent_tag, quant_depth)
    let mut stack = [(0u8, 0u8, 0u8, 0u8); TERM_WIDTH + 3];
    let mut sp = 1usize;

    let mut max_depth = 0u32;
    let mut depth_sum = 0u32;
    let mut n_tok = 0usize;
    let mut n_leaves = 0u32;
    let mut n_unary = 0u32;
    let mut n_binary = 0u32;
    let mut max_q_depth = 0u32;

    let mut first_eq_depth = 16u32;
    let mut first_imp_depth = 16u32;
    let mut first_and_depth = 16u32;
    let mut first_or_depth = 16u32;
    let mut first_not_depth = 16u32;
    let mut first_lam_depth = 16u32;
    let mut first_quant_depth = 16u32;
    let mut imp_chain_len = 0u32;
    let mut and_chain_len = 0u32;
    let mut forall_prefix = 0u32;
    let mut in_forall_prefix = true;
    let mut in_imp_spine = true;

    let mut bg_forall_imp = 0u32;
    let mut bg_forall_eq = 0u32;
    let mut bg_forall_and = 0u32;
    let mut bg_imp_eq = 0u32;
    let mut bg_imp_and = 0u32;
    let mut bg_imp_or = 0u32;
    let mut bg_imp_not = 0u32;
    let mut bg_and_eq = 0u32;
    let mut bg_not_eq = 0u32;
    let mut bg_eq_app = 0u32;
    let mut bg_app_app = 0u32;
    let mut bg_app_lam = 0u32;
    let mut bg_app_global = 0u32;
    let mut bg_app_bound = 0u32;
    let mut bg_exists_and = 0u32;
    let mut bg_eq_bound = 0u32;

    let mut root_left_tag = 0u8;
    let mut root_right_tag = 0u8;
    let mut pos_first_eq = 32usize;
    let mut pos_first_app = 32usize;
    let mut pos_first_lam = 32usize;
    let mut ended = false;

    for (pos, &tag) in goal.iter().enumerate() {
        if tag == 0 {
            ended = true;
            continue;
        }
        if ended || !(16..=31).contains(&tag) {
            return None;
        }
        n_tok += 1;
        let (d, is_r, ptag, mut qd) = if sp > 0 {
            sp -= 1;
            stack[sp]
        } else {
            (0, 0, 0, 0)
        };
        depths[pos] = d.min(15);
        let du = u32::from(d);
        if du > max_depth {
            max_depth = du;
        }
        depth_sum += du;

        if d == 1 {
            if is_r == 0 {
                root_left_tag = tag;
            } else {
                root_right_tag = tag;
            }
        }
        if tag == 30 || tag == 31 {
            qd = qd.saturating_add(1);
            if u32::from(qd) > max_q_depth {
                max_q_depth = u32::from(qd);
            }
            if du < first_quant_depth {
                first_quant_depth = du;
            }
        }
        if in_forall_prefix {
            if tag == 30 {
                forall_prefix += 1;
            } else {
                in_forall_prefix = false;
            }
        }
        if in_imp_spine {
            if tag == 28 || tag == 30 {
                if tag == 28 {
                    imp_chain_len += 1;
                }
            } else {
                in_imp_spine = false;
            }
        }
        if tag == 26 && d <= 3 {
            and_chain_len += 1;
        }
        if tag == 29 {
            if du < first_eq_depth {
                first_eq_depth = du;
            }
            if pos < pos_first_eq {
                pos_first_eq = pos;
            }
        }
        if tag == 28 && du < first_imp_depth {
            first_imp_depth = du;
        }
        if tag == 26 && du < first_and_depth {
            first_and_depth = du;
        }
        if tag == 27 && du < first_or_depth {
            first_or_depth = du;
        }
        if tag == 25 && du < first_not_depth {
            first_not_depth = du;
        }
        if tag == 22 {
            if du < first_lam_depth {
                first_lam_depth = du;
            }
            if pos < pos_first_lam {
                pos_first_lam = pos;
            }
        }
        if tag == 21 && pos < pos_first_app {
            pos_first_app = pos;
        }

        match (ptag, tag) {
            (30, 28) => bg_forall_imp += 1,
            (30, 29) => bg_forall_eq += 1,
            (30, 26) => bg_forall_and += 1,
            (28, 29) => bg_imp_eq += 1,
            (28, 26) => bg_imp_and += 1,
            (28, 27) => bg_imp_or += 1,
            (28, 25) => bg_imp_not += 1,
            (26, 29) => bg_and_eq += 1,
            (25, 29) => bg_not_eq += 1,
            (29, 21) => bg_eq_app += 1,
            (21, 21) => bg_app_app += 1,
            (21, 22) => bg_app_lam += 1,
            (21, 17) => bg_app_global += 1,
            (21, 16) => bg_app_bound += 1,
            (31, 26) => bg_exists_and += 1,
            (29, 16) => bg_eq_bound += 1,
            _ => (),
        }

        let d1 = d.saturating_add(1);
        match tag_arity(tag) {
            0 => n_leaves += 1,
            1 => {
                n_unary += 1;
                stack[sp] = (d1, 0, tag, qd);
                sp += 1;
            }
            _ => {
                n_binary += 1;
                stack[sp] = (d1, 1, tag, qd);
                stack[sp + 1] = (d1, 0, tag, qd);
                sp += 2;
            }
        }
    }

    let denom = (n_tok.max(1)) as f32;
    let f = [
        max_depth as f32 / 16.0,
        (depth_sum as f32 / denom) / 16.0,
        sp as f32 / 16.0,
        n_leaves as f32 / denom,
        n_unary as f32 / denom,
        n_binary as f32 / denom,
        max_q_depth as f32 / 8.0,
        forall_prefix as f32 / 8.0,
        imp_chain_len as f32 / 8.0,
        and_chain_len as f32 / 8.0,
        first_eq_depth as f32 / 16.0,
        first_imp_depth as f32 / 16.0,
        first_and_depth as f32 / 16.0,
        first_or_depth as f32 / 16.0,
        first_not_depth as f32 / 16.0,
        first_lam_depth as f32 / 16.0,
        first_quant_depth as f32 / 16.0,
        pos_first_eq as f32 / 32.0,
        pos_first_app as f32 / 32.0,
        pos_first_lam as f32 / 32.0,
        f32::from(root_left_tag == 29),
        f32::from(root_right_tag == 29),
        f32::from(root_left_tag == 26),
        f32::from(root_right_tag == 26),
        f32::from(root_right_tag == 28),
        f32::from(root_right_tag == 30),
        bg_forall_imp as f32 / 4.0,
        bg_forall_eq as f32 / 4.0,
        bg_forall_and as f32 / 4.0,
        bg_imp_eq as f32 / 4.0,
        bg_imp_and as f32 / 4.0,
        bg_imp_or as f32 / 4.0,
        bg_imp_not as f32 / 4.0,
        bg_and_eq as f32 / 4.0,
        bg_not_eq as f32 / 4.0,
        bg_eq_app as f32 / 4.0,
        bg_app_app as f32 / 8.0,
        bg_app_lam as f32 / 4.0,
        bg_app_global as f32 / 8.0,
        bg_app_bound as f32 / 8.0,
        bg_exists_and as f32 / 4.0,
        bg_eq_bound as f32 / 4.0,
    ];
    Some((f, depths, n_tok))
}

/// Compact 5-dim problem scalar for the dual-encoder premise scorer.
pub fn premise_goal_scalar(p: &ProblemFeatures) -> Option<[f32; 5]> {
    if p.version != FEATURE_VERSION || p.mode > 1 {
        return None;
    }
    Some([
        f32::from(p.mode),
        f32::from(p.truncated),
        f64::from(p.binders).ln_1p() as f32,
        f64::from(p.hypotheses).ln_1p() as f32,
        f64::from(p.premises).ln_1p() as f32,
    ])
}

/// Exact 44-dim Full-Set Premise Summary over all visible premises.
/// The feature order is part of the v1 premise encoding.
pub fn premise_summary(premises: &[PremiseFeatures]) -> Option<[f32; PREM_SUMMARY]> {
    let mut v = [0.0f32; PREM_SUMMARY];
    let n = premises.len();
    if n == 0 {
        return Some(v);
    }
    v[0] = 1.0;
    v[1] = ((n as f64).ln_1p() / 8.0) as f32;

    let mut found_cnt = 0u32;
    let mut trunc_cnt = 0u32;
    let mut len_sum = 0u32;
    let mut len_max = 0u32;
    let mut eq_prems = 0u32;
    let mut unit_eq_prems = 0u32;
    let mut quant_prems = 0u32;
    let mut imp_prems = 0u32;
    let mut ho_prems = 0u32;
    let mut neg_prems = 0u32;
    let mut root_hist = [0u32; 16];
    let mut tok_hist = [0u32; 16];
    let mut tok_total = 0u32;

    for pr in premises {
        if pr.version != FEATURE_VERSION {
            return None;
        }
        if pr.foundation {
            found_cnt += 1;
        }
        if pr.truncated {
            trunc_cnt += 1;
        }
        let r0 = pr.term[0];
        if (16..=31).contains(&r0) {
            root_hist[usize::from(r0 - 16)] += 1;
        }
        let mut tlen = 0u32;
        let mut has_eq = false;
        let mut has_q = false;
        let mut has_imp = false;
        let mut has_ho = false;
        let mut has_neg = false;
        for &t in &pr.term {
            if t == 0 {
                break;
            }
            if !(16..=31).contains(&t) {
                return None;
            }
            tlen += 1;
            tok_hist[usize::from(t - 16)] += 1;
            tok_total += 1;
            match t {
                29 => has_eq = true,
                30 | 31 => has_q = true,
                28 => has_imp = true,
                22 => has_ho = true,
                25 => has_neg = true,
                _ => (),
            }
        }
        len_sum += tlen;
        if tlen > len_max {
            len_max = tlen;
        }
        if has_eq {
            eq_prems += 1;
            if r0 == 29 || (r0 == 30 && !has_imp && !has_neg) {
                unit_eq_prems += 1;
            }
        }
        if has_q {
            quant_prems += 1;
        }
        if has_imp {
            imp_prems += 1;
        }
        if has_ho {
            ho_prems += 1;
        }
        if has_neg {
            neg_prems += 1;
        }
    }

    let inv_n = (n as f32).recip();
    v[2] = found_cnt as f32 * inv_n;
    v[3] = trunc_cnt as f32 * inv_n;
    v[4] = (len_sum as f32 * inv_n) / 32.0;
    v[5] = len_max as f32 / 32.0;
    v[6] = eq_prems as f32 * inv_n;
    v[7] = unit_eq_prems as f32 * inv_n;
    v[8] = quant_prems as f32 * inv_n;
    v[9] = imp_prems as f32 * inv_n;
    v[10] = ho_prems as f32 * inv_n;
    v[11] = neg_prems as f32 * inv_n;
    for i in 0..16 {
        v[12 + i] = root_hist[i] as f32 * inv_n;
        v[28 + i] = tok_hist[i] as f32 / (tok_total.max(1) as f32);
    }
    Some(v)
}
