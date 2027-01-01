//! Shape checks happen once, before the first call to the advisor.
use crate::json::Value;

fn scalar(v: &Value) -> Result<f32, String> {
    let x = v.number()? as f32;
    x.is_finite()
        .then_some(x)
        .ok_or_else(|| "value outside f32 range".into())
}

fn vector(v: &Value, n: usize) -> Result<Vec<f32>, String> {
    let values = v.array()?;
    if values.len() != n {
        return Err(format!("expected {n} parameters, found {}", values.len()));
    }
    values.iter().map(scalar).collect()
}

pub(super) struct Normalizer {
    mean: Vec<f32>,
    scale: Vec<f32>,
}

impl Normalizer {
    pub fn load(weights: &Value, mean: &str, scale: &str, n: usize) -> Result<Self, String> {
        let mean = vector(weights.get(mean)?, n)?;
        let scale = vector(weights.get(scale)?, n)?;
        if scale.iter().any(|&x| x <= 0.) {
            return Err("nonpositive input scale".into());
        }
        Ok(Self { mean, scale })
    }

    pub fn apply(&self, x: &mut [f32]) -> Option<()> {
        if x.len() != self.scale.len() {
            return None;
        }
        for ((v, mean), scale) in x.iter_mut().zip(&self.mean).zip(&self.scale) {
            *v = (*v - mean) / scale;
            if !v.is_finite() {
                return None;
            }
        }
        Some(())
    }
}

pub(super) struct Linear {
    weights: Vec<f32>,
    bias: f64,
}

impl Linear {
    pub fn load(v: &Value, n: usize) -> Result<Self, String> {
        Ok(Self {
            weights: vector(v.get("weight")?, n)?,
            bias: v.get("bias")?.number()?,
        })
    }

    pub fn apply(&self, x: &[f32]) -> f64 {
        self.weights
            .iter()
            .zip(x)
            .fold(self.bias, |acc, (a, b)| acc + f64::from(a * b))
    }
}

pub(super) struct Dense {
    weights: Vec<f32>,
    bias: Vec<f32>,
}

impl Dense {
    pub fn load(v: &Value, input: usize) -> Result<Self, String> {
        let rows = v.get("weight")?.array()?;
        if !(1..=512).contains(&rows.len()) {
            return Err("invalid layer width".into());
        }
        let bias = vector(v.get("bias")?, rows.len())?;
        let mut weights = Vec::new();
        for row in rows {
            weights.extend(vector(row, input)?);
        }
        Ok(Self { weights, bias })
    }

    pub fn width(&self) -> usize {
        self.bias.len()
    }

    pub fn head(v: &Value, input: usize) -> Result<Self, String> {
        let head = Self::load(v, input)?;
        if head.bias.len() != 2 {
            return Err("expected probability and log-work outputs".into());
        }
        Ok(head)
    }

    pub fn scalar_head(v: &Value, input: usize) -> Result<Self, String> {
        let head = Self::load(v, input)?;
        if head.bias.len() != 1 {
            return Err("expected single scalar output".into());
        }
        Ok(head)
    }

    fn forward(&self, x: &[f32], out: &mut [f32]) -> Option<()> {
        if self.weights.len() != x.len() * out.len() || out.len() != self.bias.len() {
            return None;
        }
        for ((row, bias), dst) in self.weights.chunks_exact(x.len()).zip(&self.bias).zip(out) {
            *dst = row.iter().zip(x).fold(*bias, |acc, (w, v)| acc + w * v);
            if !dst.is_finite() {
                return None;
            }
        }
        Some(())
    }

    pub fn predict(&self, x: &[f32]) -> Option<[f32; 2]> {
        let mut out = [0.; 2];
        self.forward(x, &mut out)?;
        Some(out)
    }

    pub fn predict_scalar(&self, x: &[f32]) -> Option<f32> {
        let mut out = [0.; 1];
        self.forward(x, &mut out)?;
        Some(out[0])
    }

    pub fn forward_vec(&self, x: &[f32]) -> Option<Vec<f32>> {
        let mut out = vec![0.; self.width()];
        self.forward(x, &mut out)?;
        Some(out)
    }

    pub fn forward_relu(&self, x: &[f32]) -> Option<Vec<f32>> {
        let mut out = self.forward_vec(x)?;
        for v in &mut out {
            *v = v.max(0.);
        }
        Some(out)
    }
}

/// Standalone LayerNorm (population variance), used for residual attention blocks.
pub(super) struct LayerNorm {
    scale: Vec<f32>,
    bias: Vec<f32>,
    eps: f32,
}

impl LayerNorm {
    pub fn load(v: &Value, width: usize) -> Result<Self, String> {
        let eps = scalar(v.get("eps")?)?;
        if eps <= 0. {
            return Err("nonpositive LayerNorm epsilon".into());
        }
        Ok(Self {
            scale: vector(v.get("weight")?, width)?,
            bias: vector(v.get("bias")?, width)?,
            eps,
        })
    }

    pub fn apply(&self, out: &mut [f32]) -> Option<()> {
        if out.len() != self.scale.len() || out.is_empty() {
            return None;
        }
        let n = out.len() as f32;
        let mean = out.iter().sum::<f32>() / n;
        let variance = out.iter().map(|v| (v - mean) * (v - mean)).sum::<f32>() / n;
        let denom = variance + self.eps;
        if !denom.is_finite() {
            return None;
        }
        let inv = denom.sqrt().recip();
        for ((v, scale), bias) in out.iter_mut().zip(&self.scale).zip(&self.bias) {
            let y = (*v - mean) * inv * scale + bias;
            if !y.is_finite() {
                return None;
            }
            *v = y;
        }
        Some(())
    }
}

/// Dense -> LayerNorm (population variance) -> ReLU.
pub(super) struct Hidden {
    layer: Dense,
    scale: Vec<f32>,
    bias: Vec<f32>,
    eps: f32,
}

impl Hidden {
    pub fn load(layers: &Value, fc: &str, ln: &str, input: usize) -> Result<Self, String> {
        let layer = Dense::load(layers.get(fc)?, input)?;
        let width = layer.bias.len();
        let norm = layers.get(ln)?;
        let eps = scalar(norm.get("eps")?)?;
        if eps <= 0. {
            return Err("nonpositive LayerNorm epsilon".into());
        }
        Ok(Self {
            layer,
            scale: vector(norm.get("weight")?, width)?,
            bias: vector(norm.get("bias")?, width)?,
            eps,
        })
    }

    pub fn width(&self) -> usize {
        self.bias.len()
    }

    pub fn apply(&self, x: &[f32]) -> Option<Vec<f32>> {
        let mut out = vec![0.; self.width()];
        self.layer.forward(x, &mut out)?;
        let n = out.len() as f32;
        let mean = out.iter().sum::<f32>() / n;
        let variance = out.iter().map(|v| (v - mean) * (v - mean)).sum::<f32>() / n;
        let denom = variance + self.eps;
        if !denom.is_finite() {
            return None;
        }
        let inv = denom.sqrt().recip();
        for ((v, scale), bias) in out.iter_mut().zip(&self.scale).zip(&self.bias) {
            let y = (*v - mean) * inv * scale + bias;
            if !y.is_finite() {
                return None;
            }
            *v = y.max(0.);
        }
        Some(out)
    }
}

pub(super) struct Tower(Hidden, Hidden);

impl Tower {
    pub fn load(layers: &Value, names: [&str; 4], input: usize) -> Result<Self, String> {
        let first = Hidden::load(layers, names[0], names[1], input)?;
        let second = Hidden::load(layers, names[2], names[3], first.width())?;
        Ok(Self(first, second))
    }
    pub fn width(&self) -> usize {
        self.1.width()
    }
    pub fn apply(&self, x: &[f32]) -> Option<Vec<f32>> {
        self.1.apply(&self.0.apply(x)?)
    }
}

/// 2D lookup table `[rows][dim]` for token, depth, or positional embeddings.
pub(super) struct Embedding {
    table: Vec<f32>,
    rows: usize,
    dim: usize,
}

impl Embedding {
    pub fn load(v: &Value, expected_rows: usize) -> Result<Self, String> {
        let items = v.array()?;
        if items.len() != expected_rows {
            return Err(format!(
                "expected {expected_rows} embedding rows, found {}",
                items.len()
            ));
        }
        let dim = items
            .first()
            .ok_or("empty embedding table")?
            .array()?
            .len();
        if !(1..=128).contains(&dim) {
            return Err("invalid embedding dimension".into());
        }
        let mut table = Vec::with_capacity(expected_rows * dim);
        for row in items {
            table.extend(vector(row, dim)?);
        }
        Ok(Self {
            table,
            rows: expected_rows,
            dim,
        })
    }

    pub fn dim(&self) -> usize {
        self.dim
    }

    pub fn row(&self, idx: usize) -> Option<&[f32]> {
        (idx < self.rows).then(|| &self.table[idx * self.dim..(idx + 1) * self.dim])
    }
}

/// Same-padded 1D convolution over `[seq_len][in_ch]` with fused ReLU + masked avg/max pool.
/// Weights are stored in PyTorch `[out_ch][in_ch][kernel]` order, transposed on load to
/// `[out_ch][kernel][in_ch]` for sequential cache-friendly dot products.
pub(super) struct Conv1d {
    weights: Vec<f32>,
    bias: Vec<f32>,
    out_ch: usize,
    in_ch: usize,
    kernel: usize,
}

impl Conv1d {
    pub fn load(v: &Value, expected_in_ch: usize, expected_kernel: usize) -> Result<Self, String> {
        if expected_kernel == 0 || expected_kernel % 2 == 0 {
            return Err("conv1d expects odd kernel size".into());
        }
        let oc_list = v.get("weight")?.array()?;
        let out_ch = oc_list.len();
        if !(1..=256).contains(&out_ch) {
            return Err("invalid conv1d output channels".into());
        }
        let bias = vector(v.get("bias")?, out_ch)?;
        let mut weights = vec![0.0f32; out_ch * expected_kernel * expected_in_ch];
        for (oc, ic_val) in oc_list.iter().enumerate() {
            let ic_list = ic_val.array()?;
            if ic_list.len() != expected_in_ch {
                return Err(format!(
                    "expected {expected_in_ch} conv1d input channels, found {}",
                    ic_list.len()
                ));
            }
            for (ic, k_val) in ic_list.iter().enumerate() {
                let k_vec = vector(k_val, expected_kernel)?;
                for (k, &w) in k_vec.iter().enumerate() {
                    weights[(oc * expected_kernel + k) * expected_in_ch + ic] = w;
                }
            }
        }
        Ok(Self {
            weights,
            bias,
            out_ch,
            in_ch: expected_in_ch,
            kernel: expected_kernel,
        })
    }

    pub fn out_channels(&self) -> usize {
        self.out_ch
    }

    /// Evaluates ReLU(Conv1d(x)) over `0..seq_len` (zero-masked outside `0..seq_len`)
    /// and writes exact global average-pool and max-pool outputs into `avg_out` and `max_out`.
    pub fn forward_relu_pool(
        &self,
        seq: &[f32],
        seq_len: usize,
        avg_out: &mut [f32],
        max_out: &mut [f32],
    ) -> Option<()> {
        if seq.len() < seq_len * self.in_ch
            || avg_out.len() != self.out_ch
            || max_out.len() != self.out_ch
        {
            return None;
        }
        if seq_len == 0 {
            avg_out.fill(0.0);
            max_out.fill(0.0);
            return Some(());
        }
        let pad = (self.kernel / 2) as isize;
        let inv_len = (seq_len as f32).recip();
        let stride_oc = self.kernel * self.in_ch;
        for oc in 0..self.out_ch {
            let w_oc = &self.weights[oc * stride_oc..(oc + 1) * stride_oc];
            let b = self.bias[oc];
            let mut sum = 0.0f32;
            let mut best = 0.0f32;
            for t in 0..seq_len {
                let mut acc = b;
                for k in 0..self.kernel {
                    let pos = t as isize + k as isize - pad;
                    if pos >= 0 && (pos as usize) < seq_len {
                        let p = pos as usize;
                        let x_slice = &seq[p * self.in_ch..(p + 1) * self.in_ch];
                        let w_slice = &w_oc[k * self.in_ch..(k + 1) * self.in_ch];
                        acc = w_slice
                            .iter()
                            .zip(x_slice)
                            .fold(acc, |a, (w, x)| a + w * x);
                    }
                }
                if !acc.is_finite() {
                    return None;
                }
                let y = acc.max(0.0);
                sum += y;
                if y > best {
                    best = y;
                }
            }
            avg_out[oc] = sum * inv_len;
            max_out[oc] = best;
        }
        Some(())
    }
}
