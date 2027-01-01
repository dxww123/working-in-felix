//! Inference for the four exported model families. Only the factorized
//! model can share its problem tower across all passes and both budgets.
mod layers;
use crate::{
    features::{
        self, CANDIDATE, CONTEXT, FULL_PREM_CONTEXT, GOAL_SEQ_CONTEXT, PROBE, PROBLEM, STRATEGIES,
        TERM_WIDTH,
    },
    json::Value,
};
use felix_solver::guidance::{PremiseRequest, Ranking, ScheduleRequest, FEATURE_VERSION};
use layers::{Conv1d, Dense, Embedding, Hidden, LayerNorm, Linear, Normalizer, Tower};

const JOINT: usize = PROBLEM + CANDIDATE;
const RIDGE: usize = JOINT - STRATEGIES.len();

#[derive(Clone, Copy, Debug)]
pub struct Estimate {
    pub probability: f64,
    pub cost: f64,
    pub cap: usize,
}

#[derive(Debug)]
pub struct Prediction {
    pub name: &'static str,
    pub full: Estimate,
    pub small: Estimate,
}

fn sigmoid(logit: f64) -> Option<f64> {
    logit
        .is_finite()
        .then(|| (1. + (-logit.clamp(-40., 40.)).exp()).recip())
}

fn smearing(v: &Value) -> Result<f64, String> {
    let scale = v.get("smearing")?.number()?;
    (scale > 0.)
        .then_some(scale)
        .ok_or_else(|| "invalid smearing factor".into())
}

enum Classifier {
    Constant(f64),
    Linear(Linear),
}

struct Ridge {
    classifier: Classifier,
    regressor: Linear,
    scale: f64,
}

impl Ridge {
    fn load(v: &Value) -> Result<Self, String> {
        let clf = v.get("clf")?;
        let classifier = match clf.text("kind")? {
            "constant" => {
                let p = clf.get("prob")?.number()?;
                if !(0.0..=1.0).contains(&p) {
                    return Err("invalid probability".into());
                }
                Classifier::Constant(p)
            }
            "linear" => Classifier::Linear(Linear::load(clf, RIDGE)?),
            _ => return Err("unknown logistic classifier".into()),
        };
        Ok(Self {
            classifier,
            regressor: Linear::load(v.get("reg")?, RIDGE)?,
            scale: smearing(v)?,
        })
    }
}

struct Factorized {
    context: Normalizer,
    candidate: Normalizer,
    tower: Tower,
    hidden: Hidden,
    head: Dense,
    scale: f64,
}

struct Joint {
    input: Normalizer,
    tower: Tower,
    head: Dense,
    wide: Option<Dense>,
    scale: f64,
}

struct GoalSeqCnn {
    context: Normalizer,
    candidate: Normalizer,
    tok_emb: Embedding,
    dep_emb: Embedding,
    pos_emb: Embedding,
    conv3: Conv1d,
    conv5: Conv1d,
    tower: Tower,
    hidden: Hidden,
    head: Dense,
    scale: f64,
}

impl GoalSeqCnn {
    fn encode(&self, req: &ScheduleRequest<'_>, ctx92: &[f32; CONTEXT]) -> Option<Vec<f32>> {
        let (ast, depths, seq_len) = features::goal_ast(&req.problem.goal)?;
        let mut scalar = [0.0f32; GOAL_SEQ_CONTEXT];
        scalar[..CONTEXT].copy_from_slice(ctx92);
        scalar[CONTEXT..].copy_from_slice(&ast);
        self.context.apply(&mut scalar)?;

        let c_in = self.tok_emb.dim() + self.dep_emb.dim() + self.pos_emb.dim();
        let mut seq = Vec::with_capacity(seq_len * c_in);
        for pos in 0..seq_len {
            let tok_idx = usize::from(req.problem.goal[pos] - 15);
            seq.extend_from_slice(self.tok_emb.row(tok_idx)?);
            seq.extend_from_slice(self.dep_emb.row(usize::from(depths[pos]))?);
            seq.extend_from_slice(self.pos_emb.row(pos)?);
        }

        let ch3 = self.conv3.out_channels();
        let ch5 = self.conv5.out_channels();
        let mut avg3 = vec![0.0f32; ch3];
        let mut max3 = vec![0.0f32; ch3];
        let mut avg5 = vec![0.0f32; ch5];
        let mut max5 = vec![0.0f32; ch5];
        self.conv3
            .forward_relu_pool(&seq, seq_len, &mut avg3, &mut max3)?;
        self.conv5
            .forward_relu_pool(&seq, seq_len, &mut avg5, &mut max5)?;

        // Match PyTorch concat order: [scalar(134), avg3, avg5, max3, max5]
        let mut fused = Vec::with_capacity(GOAL_SEQ_CONTEXT + 2 * (ch3 + ch5));
        fused.extend_from_slice(&scalar);
        fused.extend_from_slice(&avg3);
        fused.extend_from_slice(&avg5);
        fused.extend_from_slice(&max3);
        fused.extend_from_slice(&max5);
        self.tower.apply(&fused)
    }
}

const K_MAX_PREMISES: usize = 32;

struct FullPremiseAttn {
    nhead: usize,
    d_model: usize,
    context: Normalizer,
    candidate: Normalizer,
    f_tok_emb: Embedding,
    f_dep_emb: Embedding,
    f_conv3: Conv1d,
    f_conv5: Conv1d,
    f_proj: Hidden,
    flag_fc: Dense,
    sc_to_q: Dense,
    q_proj: Dense,
    k_proj: Dense,
    v_proj: Dense,
    o_proj: Dense,
    cross_ln: LayerNorm,
    tower: Tower,
    hidden: Hidden,
    head: Dense,
    scale: f64,
}

impl FullPremiseAttn {
    fn encode_formula(&self, term: &[u8; TERM_WIDTH], depths: &[u8; TERM_WIDTH], len: usize) -> Option<Vec<f32>> {
        let c_in = self.f_tok_emb.dim() + self.f_dep_emb.dim();
        let mut seq = Vec::with_capacity(len * c_in);
        for pos in 0..len {
            let tok_idx = usize::from(term[pos] - 15);
            seq.extend_from_slice(self.f_tok_emb.row(tok_idx)?);
            seq.extend_from_slice(self.f_dep_emb.row(usize::from(depths[pos]))?);
        }
        let ch3 = self.f_conv3.out_channels();
        let ch5 = self.f_conv5.out_channels();
        let mut avg3 = vec![0.0f32; ch3];
        let mut max3 = vec![0.0f32; ch3];
        let mut avg5 = vec![0.0f32; ch5];
        let mut max5 = vec![0.0f32; ch5];
        self.f_conv3.forward_relu_pool(&seq, len, &mut avg3, &mut max3)?;
        self.f_conv5.forward_relu_pool(&seq, len, &mut avg5, &mut max5)?;
        let mut pool = Vec::with_capacity(2 * (ch3 + ch5));
        pool.extend_from_slice(&avg3);
        pool.extend_from_slice(&avg5);
        pool.extend_from_slice(&max3);
        pool.extend_from_slice(&max5);
        self.f_proj.apply(&pool)
    }

    fn encode(&self, req: &ScheduleRequest<'_>, ctx92: &[f32; CONTEXT]) -> Option<Vec<f32>> {
        let (ast, g_depths, g_len) = features::goal_ast(&req.problem.goal)?;
        let ps44 = features::premise_summary(req.premises)?;
        let mut scalar = [0.0f32; FULL_PREM_CONTEXT];
        scalar[..CONTEXT].copy_from_slice(ctx92);
        scalar[CONTEXT..GOAL_SEQ_CONTEXT].copy_from_slice(&ast);
        scalar[GOAL_SEQ_CONTEXT..].copy_from_slice(&ps44);
        self.context.apply(&mut scalar)?;

        let g_vec = self.encode_formula(&req.problem.goal, &g_depths, g_len)?;
        let sc_q = self.sc_to_q.forward_vec(&scalar)?;
        let d = self.d_model;
        let mut q_in = Vec::with_capacity(d);
        for (&g, &s) in g_vec.iter().zip(&sc_q) {
            q_in.push(g + s);
        }

        let n_prems = req.premises.len();
        let mut cross_out = vec![0.0f32; d];
        let mut p_mean = vec![0.0f32; d];
        let mut p_max = vec![0.0f32; d];

        if n_prems > 0 {
            let mut selected = Vec::with_capacity(n_prems.min(K_MAX_PREMISES));
            if n_prems <= K_MAX_PREMISES {
                selected.extend(0..n_prems);
            } else {
                let half = K_MAX_PREMISES / 2;
                selected.extend(0..half);
                selected.extend(n_prems - (K_MAX_PREMISES - half)..n_prems);
            }
            let k = selected.len();
            let mut p_vecs = Vec::with_capacity(k);
            p_max.fill(f32::NEG_INFINITY);
            for idx in selected {
                let pr = &req.premises[idx];
                if pr.version != FEATURE_VERSION {
                    return None;
                }
                let (p_depths, p_len) = features::term_ast_depths(&pr.term)?;
                let mut pv = self.encode_formula(&pr.term, &p_depths, p_len)?;
                let fv = self
                    .flag_fc
                    .forward_vec(&[f32::from(pr.foundation), f32::from(pr.truncated)])?;
                for j in 0..d {
                    let v = pv[j] + fv[j];
                    pv[j] = v;
                    p_mean[j] += v;
                    if v > p_max[j] {
                        p_max[j] = v;
                    }
                }
                p_vecs.push(pv);
            }
            let inv_k = (k as f32).recip();
            for v in &mut p_mean {
                *v *= inv_k;
            }

            // O(K) Multi-Head Goal-Query Cross-Attention over all selected premises
            let q = self.q_proj.forward_vec(&q_in)?;
            let mut ks = Vec::with_capacity(k);
            let mut vs = Vec::with_capacity(k);
            for pv in &p_vecs {
                ks.push(self.k_proj.forward_vec(pv)?);
                vs.push(self.v_proj.forward_vec(pv)?);
            }
            let head_dim = d / self.nhead;
            let inv_sqrt = (head_dim as f32).sqrt().recip();
            let mut ctx = vec![0.0f32; d];
            let mut scores = vec![0.0f32; k];
            for h in 0..self.nhead {
                let off = h * head_dim;
                let q_h = &q[off..off + head_dim];
                let mut max_s = f32::NEG_INFINITY;
                for m in 0..k {
                    let s = q_h
                        .iter()
                        .zip(&ks[m][off..off + head_dim])
                        .fold(0.0f32, |acc, (a, b)| acc + a * b)
                        * inv_sqrt;
                    if !s.is_finite() {
                        return None;
                    }
                    scores[m] = s;
                    if s > max_s {
                        max_s = s;
                    }
                }
                let mut sum_e = 0.0f32;
                for s in &mut scores {
                    *s = (*s - max_s).exp();
                    sum_e += *s;
                }
                if !(sum_e > 0.0 && sum_e.is_finite()) {
                    return None;
                }
                let inv_e = sum_e.recip();
                for m in 0..k {
                    let w = scores[m] * inv_e;
                    let v_h = &vs[m][off..off + head_dim];
                    for j in 0..head_dim {
                        ctx[off + j] += w * v_h[j];
                    }
                }
            }
            cross_out = self.o_proj.forward_vec(&ctx)?;
            for j in 0..d {
                cross_out[j] += q_in[j];
            }
            self.cross_ln.apply(&mut cross_out)?;
        }

        let mut fused = Vec::with_capacity(FULL_PREM_CONTEXT + 4 * d);
        fused.extend_from_slice(&scalar);
        fused.extend_from_slice(&g_vec);
        fused.extend_from_slice(&cross_out);
        fused.extend_from_slice(&p_mean);
        fused.extend_from_slice(&p_max);
        self.tower.apply(&fused)
    }
}

enum Weights {
    Factorized(Box<Factorized>),
    GoalSeqCnn(Box<GoalSeqCnn>),
    FullPremiseAttn(Box<FullPremiseAttn>),
    Joint(Box<Joint>),
    Logistic {
        input: Normalizer,
        heads: Vec<Ridge>,
    },
}

pub struct Network(Weights);
impl Network {
    pub fn load(root: &Value, w: &Value) -> Result<Self, String> {
        let kind = root.text("model_type")?;
        Ok(Self(match kind {
            "factorized_mlp" => {
                let layers = w.get("layers")?;
                let tower = Tower::load(layers, ["p_fc1", "p_ln1", "p_fc2", "p_ln2"], CONTEXT)?;
                let hidden = Hidden::load(layers, "c_fc1", "c_ln1", tower.width() + CANDIDATE)?;
                Weights::Factorized(Box::new(Factorized {
                    context: Normalizer::load(w, "x_mean", "x_std", CONTEXT)?,
                    candidate: Normalizer::load(w, "cand_mean", "cand_std", CANDIDATE)?,
                    tower,
                    head: Dense::head(layers.get("c_out")?, hidden.width())?,
                    hidden,
                    scale: smearing(root)?,
                }))
            }
            "goal_seq_cnn" => {
                let layers = w.get("layers")?;
                let tok_emb = Embedding::load(layers.get("tok_emb")?, 17)?;
                let dep_emb = Embedding::load(layers.get("dep_emb")?, 16)?;
                let pos_emb = Embedding::load(layers.get("pos_emb")?, TERM_WIDTH)?;
                let c_in = tok_emb.dim() + dep_emb.dim() + pos_emb.dim();
                let conv3 = Conv1d::load(layers.get("conv3")?, c_in, 3)?;
                let conv5 = Conv1d::load(layers.get("conv5")?, c_in, 5)?;
                let seq_out = 2 * (conv3.out_channels() + conv5.out_channels());
                let tower = Tower::load(
                    layers,
                    ["p_fc1", "p_ln1", "p_fc2", "p_ln2"],
                    GOAL_SEQ_CONTEXT + seq_out,
                )?;
                let hidden = Hidden::load(layers, "c_fc1", "c_ln1", tower.width() + CANDIDATE)?;
                Weights::GoalSeqCnn(Box::new(GoalSeqCnn {
                    context: Normalizer::load(w, "x_mean", "x_std", GOAL_SEQ_CONTEXT)?,
                    candidate: Normalizer::load(w, "cand_mean", "cand_std", CANDIDATE)?,
                    tok_emb,
                    dep_emb,
                    pos_emb,
                    conv3,
                    conv5,
                    tower,
                    head: Dense::head(layers.get("c_out")?, hidden.width())?,
                    hidden,
                    scale: smearing(root)?,
                }))
            }
            "full_premise_attn" => {
                let nhead = w.integer("nhead")?;
                let layers = w.get("layers")?;
                let f_tok_emb = Embedding::load(layers.get("f_tok_emb")?, 17)?;
                let f_dep_emb = Embedding::load(layers.get("f_dep_emb")?, 16)?;
                let c_in = f_tok_emb.dim() + f_dep_emb.dim();
                let f_conv3 = Conv1d::load(layers.get("f_conv3")?, c_in, 3)?;
                let f_conv5 = Conv1d::load(layers.get("f_conv5")?, c_in, 5)?;
                let f_pool = 2 * (f_conv3.out_channels() + f_conv5.out_channels());
                let f_proj = Hidden::load(layers, "f_fc", "f_ln", f_pool)?;
                let d_model = f_proj.width();
                if nhead == 0 || d_model % nhead != 0 {
                    return Err("invalid full_premise_attn attention head count".into());
                }
                let flag_fc = Dense::load(layers.get("flag_fc")?, 2)?;
                let sc_to_q = Dense::load(layers.get("sc_to_q")?, FULL_PREM_CONTEXT)?;
                let q_proj = Dense::load(layers.get("q_proj")?, d_model)?;
                let k_proj = Dense::load(layers.get("k_proj")?, d_model)?;
                let v_proj = Dense::load(layers.get("v_proj")?, d_model)?;
                let o_proj = Dense::load(layers.get("o_proj")?, d_model)?;
                if [
                    flag_fc.width(),
                    sc_to_q.width(),
                    q_proj.width(),
                    k_proj.width(),
                    v_proj.width(),
                    o_proj.width(),
                ]
                .iter()
                .any(|&width| width != d_model)
                {
                    return Err("full_premise_attn projection width mismatch".into());
                }
                let cross_ln = LayerNorm::load(layers.get("cross_ln")?, d_model)?;
                let tower = Tower::load(
                    layers,
                    ["p_fc1", "p_ln1", "p_fc2", "p_ln2"],
                    FULL_PREM_CONTEXT + 4 * d_model,
                )?;
                let hidden = Hidden::load(layers, "c_fc1", "c_ln1", tower.width() + CANDIDATE)?;
                Weights::FullPremiseAttn(Box::new(FullPremiseAttn {
                    nhead,
                    d_model,
                    context: Normalizer::load(w, "x_mean", "x_std", FULL_PREM_CONTEXT)?,
                    candidate: Normalizer::load(w, "cand_mean", "cand_std", CANDIDATE)?,
                    f_tok_emb,
                    f_dep_emb,
                    f_conv3,
                    f_conv5,
                    f_proj,
                    flag_fc,
                    sc_to_q,
                    q_proj,
                    k_proj,
                    v_proj,
                    o_proj,
                    cross_ln,
                    tower,
                    head: Dense::head(layers.get("c_out")?, hidden.width())?,
                    hidden,
                    scale: smearing(root)?,
                }))
            }
            "joint_mlp" | "wide_deep_mlp" => {
                let layers = w.get("layers")?;
                let tower = Tower::load(layers, ["fc1", "ln1", "fc2", "ln2"], JOINT)?;
                let (head, wide) = if kind == "wide_deep_mlp" {
                    ("deep_head", Some(Dense::head(layers.get("wide")?, JOINT)?))
                } else {
                    ("head", None)
                };
                Weights::Joint(Box::new(Joint {
                    input: Normalizer::load(w, "x_mean", "x_std", JOINT)?,
                    head: Dense::head(layers.get(head)?, tower.width())?,
                    tower,
                    wide,
                    scale: smearing(root)?,
                }))
            }
            "logistic_ridge" => {
                let by_name = w.get("per_strategy")?;
                Weights::Logistic {
                    input: Normalizer::load(w, "x_mean", "x_scale", RIDGE)?,
                    heads: STRATEGIES
                        .iter()
                        .map(|name| Ridge::load(by_name.get(name)?))
                        .collect::<Result<_, _>>()?,
                }
            }
            _ => return Err(format!("unsupported model type {kind}")),
        }))
    }

    pub fn predict(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Prediction>> {
        if !(1..=STRATEGIES.len()).contains(&req.strategies.len()) {
            return None;
        }
        let context = features::context(req.problem, req.budget)?;
        let mut shared = match &self.0 {
            Weights::Factorized(net) => {
                let mut x = context;
                net.context.apply(&mut x)?;
                net.tower.apply(&x)?
            }
            Weights::GoalSeqCnn(net) => net.encode(req, &context)?,
            Weights::FullPremiseAttn(net) => net.encode(req, &context)?,
            _ => context[..PROBLEM].to_vec(),
        };
        let prefix = shared.len();
        shared.reserve(CANDIDATE);
        let mut seen = [false; STRATEGIES.len()];
        let mut predictions = Vec::with_capacity(req.strategies.len());
        for offer in req.strategies {
            let idx = STRATEGIES.iter().position(|&name| name == offer.name)?;
            if seen[idx] || offer.cap == 0 || offer.cap > req.budget.max_work {
                return None;
            }
            seen[idx] = true;
            let mut predict = |cap| {
                let row = features::candidate(idx, cap, offer.cap, req.budget.max_work, &context);
                shared.truncate(prefix);
                self.estimate(&mut shared, row, idx, cap)
            };
            let full = predict(offer.cap)?;
            let small = if offer.cap > PROBE {
                predict(PROBE)?
            } else {
                full
            };
            predictions.push(Prediction {
                name: offer.name,
                full,
                small,
            });
        }
        Some(predictions)
    }

    fn estimate(
        &self,
        prefix: &mut Vec<f32>,
        mut row: [f32; CANDIDATE],
        idx: usize,
        cap: usize,
    ) -> Option<Estimate> {
        let (probability, log_work, scale) = match &self.0 {
            Weights::Factorized(net) => {
                net.candidate.apply(&mut row)?;
                prefix.extend_from_slice(&row);
                let [logit, lw] = net.head.predict(&net.hidden.apply(prefix)?)?;
                (sigmoid(logit.into())?, f64::from(lw), net.scale)
            }
            Weights::GoalSeqCnn(net) => {
                net.candidate.apply(&mut row)?;
                prefix.extend_from_slice(&row);
                let [logit, lw] = net.head.predict(&net.hidden.apply(prefix)?)?;
                (sigmoid(logit.into())?, f64::from(lw), net.scale)
            }
            Weights::FullPremiseAttn(net) => {
                net.candidate.apply(&mut row)?;
                prefix.extend_from_slice(&row);
                let [logit, lw] = net.head.predict(&net.hidden.apply(prefix)?)?;
                (sigmoid(logit.into())?, f64::from(lw), net.scale)
            }
            Weights::Joint(net) => {
                let mut x = [0.; JOINT];
                x[..PROBLEM].copy_from_slice(prefix);
                x[PROBLEM..].copy_from_slice(&row);
                net.input.apply(&mut x)?;
                let [logit, lw] = net.head.predict(&net.tower.apply(&x)?)?;
                let [a, b] = match &net.wide {
                    Some(w) => w.predict(&x)?,
                    None => [0., 0.],
                };
                (sigmoid((a + logit).into())?, f64::from(b + lw), net.scale)
            }
            Weights::Logistic { input, heads } => {
                let head = &heads[idx];
                let mut x = [0.; RIDGE];
                x[..PROBLEM].copy_from_slice(prefix);
                x[PROBLEM..].copy_from_slice(&row[STRATEGIES.len()..]);
                input.apply(&mut x)?;
                let prob = match &head.classifier {
                    Classifier::Constant(p) => *p,
                    Classifier::Linear(l) => sigmoid(l.apply(&x))?,
                };
                (prob, head.regressor.apply(&x), head.scale)
            }
        };
        let cost = log_work.clamp(0., 10.).exp_m1() * scale;
        (cost.is_finite() && log_work.is_finite()).then(|| Estimate {
            probability,
            cost: cost.clamp(1., cap as f64 + 1.),
            cap,
        })
    }
}

/// Optional dual-encoder 1D-CNN premise selector for `Advisor::premises`.
pub struct PremiseScorer {
    min_premises: usize,
    min_keep: usize,
    max_keep_ratio: f64,
    prob_threshold: f64,
    g_sc_norm: Normalizer,
    g_tok_emb: Embedding,
    g_dep_emb: Embedding,
    g_conv3: Conv1d,
    g_proj: Hidden,
    p_tok_emb: Embedding,
    p_dep_emb: Embedding,
    p_conv3: Conv1d,
    p_proj: Hidden,
    s_fc1: Dense,
    s_out: Dense,
}

impl PremiseScorer {
    pub fn load_optional(weights: &Value) -> Result<Option<Self>, String> {
        let Some(v) = weights.get_opt("premise_scorer") else {
            return Ok(None);
        };
        if v.text("kind")? != "dual_seq_cnn" {
            return Err("unsupported premise scorer kind".into());
        }
        let min_premises = v.integer("min_premises")?;
        let min_keep = v.integer("min_keep")?;
        let max_keep_ratio = v.get("max_keep_ratio")?.number()?;
        let prob_threshold = v.get("prob_threshold")?.number()?;
        if min_premises == 0
            || min_keep == 0
            || !(0.05..=0.99).contains(&max_keep_ratio)
            || !(0.0..=1.0).contains(&prob_threshold)
        {
            return Err("invalid premise scorer gating parameters".into());
        }
        let layers = v.get("layers")?;
        let g_tok_emb = Embedding::load(layers.get("g_tok_emb")?, 17)?;
        let g_dep_emb = Embedding::load(layers.get("g_dep_emb")?, 16)?;
        let g_cin = g_tok_emb.dim() + g_dep_emb.dim();
        let g_conv3 = Conv1d::load(layers.get("g_conv3")?, g_cin, 3)?;
        let g_proj = Hidden::load(layers, "g_fc", "g_ln", 2 * g_conv3.out_channels() + 5)?;

        let p_tok_emb = Embedding::load(layers.get("p_tok_emb")?, 17)?;
        let p_dep_emb = Embedding::load(layers.get("p_dep_emb")?, 16)?;
        let p_cin = p_tok_emb.dim() + p_dep_emb.dim();
        let p_conv3 = Conv1d::load(layers.get("p_conv3")?, p_cin, 3)?;
        let p_proj = Hidden::load(layers, "p_fc", "p_ln", 2 * p_conv3.out_channels() + 3)?;
        if g_proj.width() != p_proj.width() {
            return Err("premise scorer goal and premise projection widths differ".into());
        }
        let s_fc1 = Dense::load(layers.get("s_fc1")?, g_proj.width() * 3)?;
        let s_out = Dense::scalar_head(layers.get("s_out")?, s_fc1.width())?;

        Ok(Some(Self {
            min_premises,
            min_keep,
            max_keep_ratio,
            prob_threshold,
            g_sc_norm: Normalizer::load(v, "g_sc_mean", "g_sc_std", 5)?,
            g_tok_emb,
            g_dep_emb,
            g_conv3,
            g_proj,
            p_tok_emb,
            p_dep_emb,
            p_conv3,
            p_proj,
            s_fc1,
            s_out,
        }))
    }

    pub fn score_all(&self, req: &PremiseRequest<'_>) -> Option<Vec<f32>> {
        let mut g_sc = features::premise_goal_scalar(req.problem)?;
        self.g_sc_norm.apply(&mut g_sc)?;
        let (g_depths, g_len) = features::term_ast_depths(&req.problem.goal)?;
        let g_cin = self.g_tok_emb.dim() + self.g_dep_emb.dim();
        let mut g_seq = Vec::with_capacity(g_len * g_cin);
        for pos in 0..g_len {
            let tok_idx = usize::from(req.problem.goal[pos] - 15);
            g_seq.extend_from_slice(self.g_tok_emb.row(tok_idx)?);
            g_seq.extend_from_slice(self.g_dep_emb.row(usize::from(g_depths[pos]))?);
        }
        let g_ch = self.g_conv3.out_channels();
        let mut g_avg = vec![0.0f32; g_ch];
        let mut g_max = vec![0.0f32; g_ch];
        self.g_conv3
            .forward_relu_pool(&g_seq, g_len, &mut g_avg, &mut g_max)?;
        let mut g_in = Vec::with_capacity(2 * g_ch + 5);
        g_in.extend_from_slice(&g_avg);
        g_in.extend_from_slice(&g_max);
        g_in.extend_from_slice(&g_sc);
        let g_vec = self.g_proj.apply(&g_in)?;

        let p_cin = self.p_tok_emb.dim() + self.p_dep_emb.dim();
        let p_ch = self.p_conv3.out_channels();
        let dim = g_vec.len();
        let mut p_seq = Vec::with_capacity(TERM_WIDTH * p_cin);
        let mut p_avg = vec![0.0f32; p_ch];
        let mut p_max = vec![0.0f32; p_ch];
        let mut p_in = Vec::with_capacity(2 * p_ch + 3);
        let mut inter = Vec::with_capacity(dim * 3);
        let mut logits = Vec::with_capacity(req.candidates.len());

        for cand in req.candidates {
            if cand.version != FEATURE_VERSION {
                return None;
            }
            let (p_depths, p_len) = features::term_ast_depths(&cand.term)?;
            p_seq.clear();
            for pos in 0..p_len {
                let tok_idx = usize::from(cand.term[pos] - 15);
                p_seq.extend_from_slice(self.p_tok_emb.row(tok_idx)?);
                p_seq.extend_from_slice(self.p_dep_emb.row(usize::from(p_depths[pos]))?);
            }
            self.p_conv3
                .forward_relu_pool(&p_seq, p_len, &mut p_avg, &mut p_max)?;
            p_in.clear();
            p_in.extend_from_slice(&p_avg);
            p_in.extend_from_slice(&p_max);
            p_in.push(f32::from(cand.foundation));
            p_in.push(f32::from(cand.truncated));
            p_in.push(p_len as f32 / TERM_WIDTH as f32);
            let p_vec = self.p_proj.apply(&p_in)?;

            inter.clear();
            inter.extend_from_slice(&p_vec);
            for (&g, &p) in g_vec.iter().zip(&p_vec) {
                inter.push(g * p);
            }
            for (&g, &p) in g_vec.iter().zip(&p_vec) {
                inter.push((g - p).abs());
            }
            let h = self.s_fc1.forward_relu(&inter)?;
            let logit = self.s_out.predict_scalar(&h)?;
            if !logit.is_finite() {
                return None;
            }
            logits.push(logit);
        }
        Some(logits)
    }

    pub fn rank(&self, req: &PremiseRequest<'_>) -> Option<Ranking> {
        let n = req.candidates.len();
        if n < self.min_premises {
            return None;
        }
        let max_keep = ((n as f64) * self.max_keep_ratio).floor() as usize;
        if max_keep == 0 || max_keep >= n {
            return None;
        }
        let logits = self.score_all(req)?;
        let mut above = 0usize;
        let mut scores = Vec::with_capacity(n);
        for logit in logits {
            let p = sigmoid(f64::from(logit))?;
            if p >= self.prob_threshold {
                above += 1;
            }
            scores.push((f64::from(logit).clamp(-30., 30.) * 10_000.0).round() as i32);
        }
        let keep = above.clamp(self.min_keep.min(max_keep), max_keep);
        if keep == 0 || keep >= n {
            return None;
        }
        Some(Ranking { scores, keep })
    }
}
